(* ========================================================================= *)
(* Set-of-support resolution.                                                *)
(* ========================================================================= *)

let NEGATE_LITERAL = Miz3_inline.prove
 (`!q. literal q ==> literal(~~q)`,
  ("@binding:Logic/support.ml:5:4:NEGATE_LITERAL:0", {miz|forall q. literal q ==> literal (~~ q)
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

let RESOLVE_CLAUSE = Miz3_inline.prove
 (`!c1 c2 p. clause c1 /\ clause c2 ==> clause(resolve p c1 c2)`,
  ("@binding:Logic/support.ml:10:4:RESOLVE_CLAUSE:0", {miz|!(c1:form->bool) (c2:form->bool) (p:form).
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
  ("@binding:Logic/support.ml:15:4:PRESPROOF_CLAUSE:0", {miz|forall hyps cl.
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
           ==> clause (resolve p cl1 cl2)) [sufficient3] by ASM_MESON_TAC [RESOLVE_CLAUSE], hyp;
    qed by MATCH_MP_TAC presproof_INDUCT, sufficient3;
  qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let RESOLVE_MONO = Miz3_inline.prove
 (`!c1 c2 c1' c2' p.
        c1 SUBSET c1' /\ c2 SUBSET c2'
        ==> (resolve p c1 c2) SUBSET (resolve p c1' c2')`,
  ("@binding:Logic/support.ml:21:4:RESOLVE_MONO:0", {miz|!(c1:form->bool) (c2:form->bool) (c1':form->bool) (c2':form->bool) (p:form).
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
(* Resolution where one argument is a tautology.                             *)
(* ------------------------------------------------------------------------- *)

let RESOLVE_SYM = Miz3_inline.prove
 (`!c1 c2 p. literal p ==> (resolve (~~p) c1 c2 = resolve p c2 c1)`,
  ("@binding:Logic/support.ml:31:4:RESOLVE_SYM:0", {miz|forall c1 c2 p. literal p ==> resolve (~~ p) c1 c2 = resolve p c2 c1 by SIMP_TAC [resolve; NEGATE_NEGATE; UNION_ACI];
|miz}));;

let RESOLVE_TAUT_L = Miz3_inline.prove
 (`!c1 c2 p. clause c1 /\ tautologous c1
             ==> tautologous(resolve p c1 c2) \/ c2 SUBSET (resolve p c1 c2)`,
  ("@binding:Logic/support.ml:35:4:RESOLVE_TAUT_L:0", {miz|!c1 c2 p.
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
  ("@binding:Logic/support.ml:45:4:RESOLVE_TAUT_R:0", {miz|!c1 c2 p.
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
  ("@binding:Logic/support.ml:56:4:SUBSET_TAUT:0", {miz|!(c1:form->bool) (c2:form->bool).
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
(* We need induction on size of proof; hence incorporate sizes.              *)
(* ------------------------------------------------------------------------- *)

let npresproof_RULES,npresproof_INDUCT,npresproof_CASES =
  new_inductive_definition
   `(!cl. cl IN hyps ==> npresproof hyps cl 1) /\
    (!p n1 n2 cl1 cl2.
                npresproof hyps cl1 n1 /\
                npresproof hyps cl2 n2 /\
                p IN cl1 /\
                ~~ p IN cl2
                ==> npresproof hyps (resolve p cl1 cl2) (n1 + n2 + 1))`;;

let NPRESPROOF = Miz3_inline.prove
 (`!hyps cl. presproof hyps cl <=> ?n. npresproof hyps cl n`,
  ("@binding:Logic/support.ml:74:4:NPRESPROOF:0", {miz|forall hyps cl. presproof hyps cl <=> (exists n. npresproof hyps cl n)
proof
  let hyps be (form->bool)->bool;
  (forall cl. presproof hyps cl ==> (exists n. npresproof hyps cl n)) /\
  (forall cl n. npresproof hyps cl n ==> presproof hyps cl) [sufficient2]
  proof
    thus forall cl. presproof hyps cl ==> (exists n. npresproof hyps cl n)
    proof
      (forall cl. cl IN hyps ==> (exists n. npresproof hyps cl n)) /\
      (forall p cl1 cl2.
           (exists n. npresproof hyps cl1 n) /\
           (exists n. npresproof hyps cl2 n) /\
           p IN cl1 /\
           ~~ p IN cl2
           ==> (exists n. npresproof hyps (resolve p cl1 cl2) n)) [sufficient4] by MESON_TAC [npresproof_RULES];
    qed by MATCH_MP_TAC presproof_INDUCT, sufficient4;
    thus forall cl n. npresproof hyps cl n ==> presproof hyps cl
    proof
      (forall cl. cl IN hyps ==> presproof hyps cl) /\
      (forall p (n1 :num) (n2 :num) cl1 cl2.
           presproof hyps cl1 /\
           presproof hyps cl2 /\
           p IN cl1 /\
           ~~ p IN cl2
           ==> presproof hyps (resolve p cl1 cl2)) [sufficient3] by MESON_TAC [presproof_RULES];
    qed by MATCH_MP_TAC npresproof_INDUCT, sufficient3;
  end;
  forall cl.
      (presproof hyps cl ==> (exists n. npresproof hyps cl n)) /\
      ((exists n. npresproof hyps cl n) ==> presproof hyps cl) [sufficient] by REWRITE_TAC [FORALL_AND_THM; LEFT_IMP_EXISTS_THM], sufficient2;
qed by REWRITE_TAC [TAUT `(a <=> b) <=> (a ==> b) /\ (b ==> a)`], sufficient;
|miz}));;

let NPRESPROOF_CLAUSE = Miz3_inline.prove
  (`!hyps cl n. (!c. c IN hyps ==> clause c) /\ npresproof hyps cl n
                ==> clause cl`,
   ("@binding:Logic/support.ml:81:4:NPRESPROOF_CLAUSE:0", {miz|forall hyps cl n.
    (forall c. c IN hyps ==> clause c) /\ npresproof hyps cl n
    ==> clause cl by MESON_TAC [NPRESPROOF; PRESPROOF_CLAUSE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proofs with a given set of support.                                       *)
(* ------------------------------------------------------------------------- *)

let psresproof_RULES,psresproof_INDUCT,psresproof_CASES =
  new_inductive_definition
   `(!c. c IN hyps /\ ~(tautologous c)
         ==> psresproof hyps sos (c IN sos) c) /\
    (!c1 c2 s1 s2 p.
        psresproof hyps sos s1 c1 /\
        psresproof hyps sos s2 c2 /\
        p IN c1 /\ ~~p IN c2 /\ (s1 \/ s2) /\ ~tautologous(resolve p c1 c2)
        ==> psresproof hyps sos T (resolve p c1 c2))`;;

(* ------------------------------------------------------------------------- *)
(* Transformation theorem.                                                   *)
(* ------------------------------------------------------------------------- *)

let PSRESPROOF_CLAUSE = Miz3_inline.prove
 (`!hyps sos. (!c. c IN hyps ==> clause(c))
              ==> !s cl. psresproof hyps sos s cl ==> clause cl`,
  ("@binding:Logic/support.ml:104:4:PSRESPROOF_CLAUSE:0", {miz|forall hyps sos.
    (forall c. c IN hyps ==> clause c)
    ==> (forall s cl. psresproof hyps sos s cl ==> clause cl)
proof
  let hyps sos be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c [hyp];
  (forall c. c IN hyps /\ ~tautologous c ==> clause c) /\
  (forall c1 c2 s1 s2 p.
       clause c1 /\
       clause c2 /\
       p IN c1 /\
       ~~ p IN c2 /\
       (s1 \/ s2) /\
       ~tautologous (resolve p c1 c2)
       ==> clause (resolve p c1 c2)) [sufficient] by ASM_SIMP_TAC [RESOLVE_CLAUSE], hyp;
qed by MATCH_MP_TAC psresproof_INDUCT, sufficient;
|miz}));;

let SUPPORT_ASYMMETRIC = Miz3_inline.prove
 (`!hyps sos A B C p q nb nc.
      (!c. c IN hyps ==> clause c /\ ~tautologous c) /\
      ~tautologous(resolve p A (resolve q B C)) /\
      psresproof hyps sos T A /\
      npresproof (hyps DIFF sos) B nb /\
      npresproof (hyps DIFF sos) C nc /\
      p IN A /\ ~~p IN (resolve q B C) /\ q IN B /\ ~~ q IN C /\
      ~~p IN B /\ ~(q = ~~p) /\
      (!m. m < nb + nc + 1
              ==> (!c1 c2 p.
                       psresproof hyps sos T c1 /\
                       npresproof (hyps DIFF sos) c2 m /\
                       p IN c1 /\
                       ~~ p IN c2 /\
                       ~tautologous (resolve p c1 c2)
                       ==> (?cl'. cl' SUBSET resolve p c1 c2 /\
                                  (psresproof hyps sos T cl' \/
                                   (?m'. m' < m /\
                                         npresproof (hyps DIFF sos) cl' m')))))
      ==> ?cl'. cl' SUBSET resolve p A (resolve q B C) /\
                (psresproof hyps sos T cl' \/
                 ?m. m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m)`,
  ("@binding:Logic/support.ml:110:4:SUPPORT_ASYMMETRIC:0", {miz|!hyps sos A B C p q nb nc.
    (!c. c IN hyps ==> clause c /\ ~tautologous c) /\
    ~tautologous (resolve p A (resolve q B C)) /\
    psresproof hyps sos T A /\
    npresproof (hyps DIFF sos) B nb /\
    npresproof (hyps DIFF sos) C nc /\
    p IN A /\
    ~~ p IN resolve q B C /\
    q IN B /\
    ~~ q IN C /\
    ~~ p IN B /\
    ~(q = ~~ p) /\
    (!m.
         m < nb + nc + 1
         ==> (!c1 c2 p.
                  psresproof hyps sos T c1 /\
                  npresproof (hyps DIFF sos) c2 m /\
                  p IN c1 /\
                  ~~ p IN c2 /\
                  ~tautologous (resolve p c1 c2)
                  ==> (?cl'.
                           cl' SUBSET resolve p c1 c2 /\
                           (psresproof hyps sos T cl' \/
                            (?m'.
                                 m' < m /\
                                 npresproof (hyps DIFF sos) cl' m')))))
    ==> (?cl'.
             cl' SUBSET resolve p A (resolve q B C) /\
             (psresproof hyps sos T cl' \/
              (?m. m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [1]
proof
  !p q A B C nb nc hyps sos.
      (!m.
           m < nb + nc + 1
           ==> (!c1 c2 p.
                    psresproof hyps sos T c1 /\
                    npresproof (hyps DIFF sos) c2 m /\
                    p IN c1 /\
                    ~~ p IN c2 /\
                    ~tautologous (resolve p c1 c2)
                    ==> (?cl'.
                             cl' SUBSET resolve p c1 c2 /\
                             (psresproof hyps sos T cl' \/
                              (?m'.
                                   m' < m /\
                                   npresproof (hyps DIFF sos) cl' m')))))
      ==> ~(q = ~~ p)
      ==> ~~ p IN B
      ==> ~~ q IN C
      ==> q IN B
      ==> ~~ p IN resolve q B C
      ==> p IN A
      ==> npresproof (hyps DIFF sos) C nc
      ==> npresproof (hyps DIFF sos) B nb
      ==> psresproof hyps sos T A
      ==> ~tautologous (resolve p A (resolve q B C))
      ==> (!c. c IN hyps ==> clause c /\ ~tautologous c)
      ==> (?cl'.
               cl' SUBSET resolve p A (resolve q B C) /\
               (psresproof hyps sos T cl' \/
                (?m.
                     m < nb + nc + 1 /\
                     npresproof (hyps DIFF sos) cl' m))) [2]
  proof
    let p q be form;
    let A B C be form->bool;
    let nb nc be num;
    let hyps sos be (form->bool)->bool;
    assume !m.
               m < nb + nc + 1
               ==> (!c1 c2 p.
                        psresproof hyps sos T c1 /\
                        npresproof (hyps DIFF sos) c2 m /\
                        p IN c1 /\
                        ~~ p IN c2 /\
                        ~tautologous (resolve p c1 c2)
                        ==> (?cl'.
                                 cl' SUBSET resolve p c1 c2 /\
                                 (psresproof hyps sos T cl' \/
                                  (?m'.
                                       m' < m /\
                                       npresproof (hyps DIFF sos) cl'
                                       m')))) [3];
    assume ~(q = ~~ p) [4];
    assume ~~ p IN B [5];
    assume ~~ q IN C [6];
    assume q IN B [7];
    assume ~~ p IN resolve q B C [8];
    assume p IN A [9];
    assume npresproof (hyps DIFF sos) C nc [10];
    assume npresproof (hyps DIFF sos) B nb [11];
    assume psresproof hyps sos T A [12];
    assume ~tautologous (resolve p A (resolve q B C)) [13];
    assume !c. c IN hyps ==> clause c /\ ~tautologous c [14];
    clause A /\ clause B /\ clause C [15]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PSRESPROOF_CLAUSE; NPRESPROOF_CLAUSE; IN_DIFF]),14,13,12,11,10,9,8,7,6,5,4,3;
    clause C
    ==> clause B
    ==> clause A
    ==> (?cl'.
    cl' SUBSET resolve p A (resolve q B C) /\
    (psresproof hyps sos T cl' \/
    (?m. m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [16]
    proof
      assume clause C [17];
      assume clause B [18];
      assume clause A [19];
      literal p /\ literal q [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17;
      literal q
      ==> literal p
      ==> (?cl'.
               cl' SUBSET resolve p A (resolve q B C) /\
               (psresproof hyps sos T cl' \/
                (?m.
                     m < nb + nc + 1 /\
                     npresproof (hyps DIFF sos) cl' m))) [21]
      proof
        assume literal q [22];
        assume literal p [23];
        tautologous (resolve q B C)
        ==> (?cl'.
                 cl' SUBSET resolve p A (resolve q B C) /\
                 (psresproof hyps sos T cl' \/
                  (?m.
                       m < nb + nc + 1 /\
                       npresproof (hyps DIFF sos) cl' m))) [24]
        proof
          assume tautologous (resolve q B C) [25];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_TAUT_R; RESOLVE_CLAUSE; clause]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,25;
        ~tautologous (resolve q B C)
        ==> (?cl'.
                 cl' SUBSET resolve p A (resolve q B C) /\
                 (psresproof hyps sos T cl' \/
                  (?m.
                       m < nb + nc + 1 /\
                       npresproof (hyps DIFF sos) cl' m))) [26]
        proof
          assume ~tautologous (resolve q B C) [27];
          p = q
          ==> (?cl'.
                   cl' SUBSET resolve p A (resolve q B C) /\
                   (psresproof hyps sos T cl' \/
                    (?m.
                         m < nb + nc + 1 /\
                         npresproof (hyps DIFF sos) cl' m))) [28]
          proof
            assume p = q [29];
            ~tautologous (resolve q B C)
            ==> literal q
            ==> literal q
            ==> clause C
            ==> clause B
            ==> clause A
            ==> (!m.
                     m < nb + nc + 1
                     ==> (!c1 c2 p.
                              psresproof hyps sos T c1 /\
                              npresproof (hyps DIFF sos) c2 m /\
                              p IN c1 /\
                              ~~ p IN c2 /\
                              ~tautologous (resolve p c1 c2)
                              ==> (?cl'.
                                       cl' SUBSET resolve p c1 c2 /\
                                       (psresproof hyps sos T cl' \/
                                        (?m'.
                                             m' < m /\
                                             npresproof (hyps DIFF sos)
                                             cl'
                                             m')))))
            ==> ~(q = ~~ q)
            ==> ~~ q IN B
            ==> ~~ q IN C
            ==> q IN B
            ==> ~~ q IN resolve q B C
            ==> q IN A
            ==> npresproof (hyps DIFF sos) C nc
            ==> npresproof (hyps DIFF sos) B nb
            ==> psresproof hyps sos T A
            ==> ~tautologous (resolve q A (resolve q B C))
            ==> (?cl'.
                     cl' SUBSET resolve q A (resolve q B C) /\
                     (psresproof hyps sos T cl' \/
                      (?m.
                           m < nb + nc + 1 /\
                           npresproof (hyps DIFF sos) cl' m))) [30]
            proof
              assume ~tautologous (resolve q B C) [31];
              assume literal q [32];
              assume literal q [33];
              assume clause C [34];
              assume clause B [35];
              assume clause A [36];
              assume !m.
                         m < nb + nc + 1
                         ==> (!c1 c2 p.
                                  psresproof hyps sos T c1 /\
                                  npresproof (hyps DIFF sos) c2 m /\
                                  p IN c1 /\
                                  ~~ p IN c2 /\
                                  ~tautologous (resolve p c1 c2)
                                  ==> (?cl'.
                                           cl' SUBSET resolve p c1 c2 /\
                                           (psresproof hyps sos T cl' \/
                                            (?m'.
                                                 m' < m /\
                                                 npresproof
                                                 (hyps DIFF sos)
                                                 cl'
                                                 m')))) [37];
              assume ~(q = ~~ q) [38];
              assume ~~ q IN B [39];
              assume ~~ q IN C [40];
              assume q IN B [41];
              assume ~~ q IN resolve q B C [42];
              assume q IN A [43];
              assume npresproof (hyps DIFF sos) C nc [44];
              assume npresproof (hyps DIFF sos) B nb [45];
              assume psresproof hyps sos T A [46];
              assume ~tautologous (resolve q A (resolve q B C)) [47];
              C SUBSET resolve q B C [48]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_TAUT_L; tautologous]),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31;
              A SUBSET A /\ C SUBSET resolve q B C [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_REFL]),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,48;
              resolve q A C SUBSET resolve q A (resolve q B C) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RESOLVE_MONO),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,49;
              resolve q A C SUBSET resolve q A (resolve q B C)
              ==> (?cl'.
                       cl' SUBSET resolve q A (resolve q B C) /\
                       (psresproof hyps sos T cl' \/
                        (?m.
                             m < nb + nc + 1 /\
                             npresproof (hyps DIFF sos) cl' m))) [51]
              proof
                assume resolve q A C SUBSET resolve q A (resolve q B C) [52];
                ~tautologous (resolve q A C) [53]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_TAUT]),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,52;
                (?cl'.
                     cl' SUBSET resolve q A C /\
                     (psresproof hyps sos T cl' \/
                      (?m'.
                           m' < nc /\ npresproof (hyps DIFF sos) cl' m')))
                ==> (?cl'.
                         cl' SUBSET resolve q A (resolve q B C) /\
                         (psresproof hyps sos T cl' \/
                          (?m.
                               m < nb + nc + 1 /\
                               npresproof (hyps DIFF sos) cl' m))) [54]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [SUBSET_TRANS; ARITH_RULE (parse_term "x < c ==> x < b + c + 1")]),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,52;
                (~tautologous (resolve q A C)
                 ==> (?cl'.
                          cl' SUBSET resolve q A C /\
                          (psresproof hyps sos T cl' \/
                           (?m'.
                                m' < nc /\
                                npresproof (hyps DIFF sos) cl' m'))))
                ==> (?cl'.
                         cl' SUBSET resolve q A (resolve q B C) /\
                         (psresproof hyps sos T cl' \/
                          (?m.
                               m < nb + nc + 1 /\
                               npresproof (hyps DIFF sos) cl' m))) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,52,53,54;
                (psresproof hyps sos T A /\
                 npresproof (hyps DIFF sos) C nc /\
                 q IN A /\
                 ~~ q IN C /\
                 ~tautologous (resolve q A C)
                 ==> (?cl'.
                          cl' SUBSET resolve q A C /\
                          (psresproof hyps sos T cl' \/
                           (?m'.
                                m' < nc /\
                                npresproof (hyps DIFF sos) cl' m'))))
                ==> (?cl'.
                         cl' SUBSET resolve q A (resolve q B C) /\
                         (psresproof hyps sos T cl' \/
                          (?m.
                               m < nb + nc + 1 /\
                               npresproof (hyps DIFF sos) cl' m))) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,52,55;
                (!c1 c2 p.
                     psresproof hyps sos T c1 /\
                     npresproof (hyps DIFF sos) c2 nc /\
                     p IN c1 /\
                     ~~ p IN c2 /\
                     ~tautologous (resolve p c1 c2)
                     ==> (?cl'.
                              cl' SUBSET resolve p c1 c2 /\
                              (psresproof hyps sos T cl' \/
                               (?m'.
                                    m' < nc /\
                                    npresproof (hyps DIFF sos) cl' m'))))
                ==> (?cl'.
                         cl' SUBSET resolve q A (resolve q B C) /\
                         (psresproof hyps sos T cl' \/
                          (?m.
                               m < nb + nc + 1 /\
                               npresproof (hyps DIFF sos) cl' m))) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "A:form->bool";
        parse_term "C:form->bool";
        parse_term "q:form"]))),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,52,56;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (C MATCH_MP (ARITH_RULE (parse_term "nc < nb + nc + 1"))))),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,52,57;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(resolve q A C) SUBSET (resolve q A (resolve q B C))")
  ASSUME_TAC),14,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,33,31,50,51;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,29,30;
          ~(p = q)
          ==> (?cl'.
                   cl' SUBSET resolve p A (resolve q B C) /\
                   (psresproof hyps sos T cl' \/
                    (?m.
                         m < nb + nc + 1 /\
                         npresproof (hyps DIFF sos) cl' m))) [58]
          proof
            assume ~(p = q) [59];
            ~~ q IN C
            ==> q IN B
            ==> ~~ p IN B /\ ~(~~ p = q) \/ ~~ p IN C /\ ~(~~ p = ~~ q)
            ==> ~~ p IN B
            ==> p IN A
            ==> ~(~~ p IN C)
            ==> (!x.
                     (x IN A /\ ~(x = p) \/ x IN B /\ ~(x = ~~ p)) /\
                     ~(x = q) \/
                     x IN C /\ ~(x = ~~ q)
                     ==> x IN A /\ ~(x = p) \/
                         (x IN B /\ ~(x = q) \/ x IN C /\ ~(x = ~~ q)) /\
                         ~(x = ~~ p)) [60]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),14,13,12,11,10,4,3,19,18,17,23,22,27,59;
            ~~ q IN C
            ==> q IN B
            ==> ~~ p IN resolve q B C
            ==> ~~ p IN B
            ==> p IN A
            ==> ~(~~ p IN C)
            ==> resolve q (resolve p A B) C SUBSET
                resolve p A (resolve q B C) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE; SUBSET]),14,13,12,11,10,4,3,19,18,17,23,22,27,59,60;
            ~(~~ p IN C)
            ==> resolve q (resolve p A B) C SUBSET
                resolve p A (resolve q B C) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "p:form IN A";
  parse_term "~~p IN B";
  parse_term "~~p IN resolve q B C";
  parse_term "q:form IN B";
  parse_term "~~q IN C"]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,61;
            (~(~~ p IN C)
             ==> resolve q (resolve p A B) C SUBSET
                 resolve p A (resolve q B C))
            ==> (?cl'.
                     cl' SUBSET resolve p A (resolve q B C) /\
                     (psresproof hyps sos T cl' \/
                      (?m.
                           m < nb + nc + 1 /\
                           npresproof (hyps DIFF sos) cl' m))) [63]
            proof
              assume ~(~~ p IN C)
                     ==> resolve q (resolve p A B) C SUBSET
                         resolve p A (resolve q B C) [64];
              ~~ q IN C
              ==> q IN B
              ==> ~~ p IN B /\ ~(~~ p = q) \/
                  ~~ p IN C /\ ~(~~ p = ~~ q)
              ==> ~~ p IN B
              ==> p IN A
              ==> ~~ p IN C
              ==> (!x.
                       x IN A /\ ~(x = p) \/
                       ((x IN A /\ ~(x = p) \/ x IN B /\ ~(x = ~~ p)) /\
                        ~(x = q) \/
                        x IN C /\ ~(x = ~~ q)) /\
                       ~(x = ~~ p)
                       ==> x IN A /\ ~(x = p) \/
                           (x IN B /\ ~(x = q) \/
                            x IN C /\ ~(x = ~~ q)) /\
                           ~(x = ~~ p)) [65]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),14,13,12,11,10,4,3,19,18,17,23,22,27,59,64;
              ~~ q IN C
              ==> q IN B
              ==> ~~ p IN resolve q B C
              ==> ~~ p IN B
              ==> p IN A
              ==> ~~ p IN C
              ==> resolve p A (resolve q (resolve p A B) C) SUBSET
                  resolve p A (resolve q B C) [66]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE; SUBSET]),14,13,12,11,10,4,3,19,18,17,23,22,27,59,64,65;
              ~~ p IN C
              ==> resolve p A (resolve q (resolve p A B) C) SUBSET
                  resolve p A (resolve q B C) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "p:form IN A";
  parse_term "~~p IN B";
  parse_term "~~p IN resolve q B C";
  parse_term "q:form IN B";
  parse_term "~~q IN C"]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,66;
              (~~ p IN C
               ==> resolve p A (resolve q (resolve p A B) C) SUBSET
                   resolve p A (resolve q B C))
              ==> (?cl'.
                       cl' SUBSET resolve p A (resolve q B C) /\
                       (psresproof hyps sos T cl' \/
                        (?m.
                             m < nb + nc + 1 /\
                             npresproof (hyps DIFF sos) cl' m))) [68]
              proof
                assume ~~ p IN C
                       ==> resolve p A (resolve q (resolve p A B) C) SUBSET
                           resolve p A (resolve q B C) [69];
                ~(p = q)
                ==> ~(q = ~~ p)
                ==> ~~ q IN C
                ==> q IN B
                ==> ~~ p IN B /\ ~(~~ p = q) \/
                    ~~ p IN C /\ ~(~~ p = ~~ q)
                ==> ~~ p IN B
                ==> p IN A
                ==> ~~ p IN C
                ==> (~~ p IN A /\ ~(~~ p = p)) /\ ~(~~ p = q) \/
                    ~~ p IN C /\ ~(~~ p = ~~ q) [70]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_NEGATE]),14,13,12,11,10,3,19,18,17,23,22,27,64,69;
                ~(p = q)
                ==> ~(q = ~~ p)
                ==> ~~ q IN C
                ==> q IN B
                ==> ~~ p IN resolve q B C
                ==> ~~ p IN B
                ==> p IN A
                ==> ~~ p IN C
                ==> ~~ p IN resolve q (resolve p A B) C [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE; SUBSET]),14,13,12,11,10,3,19,18,17,23,22,27,64,69,70;
                ~~ p IN C ==> ~~ p IN resolve q (resolve p A B) C [72]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "p:form IN A";
  parse_term "~~p IN B";
  parse_term "~~p IN resolve q B C";
  parse_term "q:form IN B";
  parse_term "~~q IN C";
  parse_term "~(q = ~~ p)";
  parse_term "~(p:form = q)"]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,71;
                (~~ p IN C ==> ~~ p IN resolve q (resolve p A B) C)
                ==> (?cl'.
                         cl' SUBSET resolve p A (resolve q B C) /\
                         (psresproof hyps sos T cl' \/
                          (?m.
                               m < nb + nc + 1 /\
                               npresproof (hyps DIFF sos) cl' m))) [73]
                proof
                  assume ~~ p IN C
                         ==> ~~ p IN resolve q (resolve p A B) C [74];
                  tautologous (resolve q (resolve p A B) C)
                  ==> (?cl'.
                           cl' SUBSET resolve p A (resolve q B C) /\
                           (psresproof hyps sos T cl' \/
                            (?m.
                                 m < nb + nc + 1 /\
                                 npresproof (hyps DIFF sos) cl' m))) [75]
                  proof
                    assume tautologous (resolve q (resolve p A B) C) [76];
                    ~~ p IN C [77]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_TAUT_R; SUBSET_TRANS; RESOLVE_CLAUSE; SUBSET_TAUT]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,76;
                    ~~ p IN C
                    ==> tautologous (resolve q (resolve p A B) C)
                    ==> ~~ p IN resolve q (resolve p A B) C
                    ==> resolve p A (resolve q (resolve p A B) C) SUBSET
                        resolve p A (resolve q B C)
                    ==> T
                    ==> (?cl'.
                             cl' SUBSET resolve p A (resolve q B C) /\
                             (psresproof hyps sos T cl' \/
                              (?m.
                                   m < nb + nc + 1 /\
                                   npresproof (hyps DIFF sos) cl' m))) [78]
                    proof
                      assume ~~ p IN C [79];
                      assume tautologous (resolve q (resolve p A B) C) [80];
                      assume ~~ p IN resolve q (resolve p A B) C [81];
                      assume resolve p A (resolve q (resolve p A B) C) SUBSET
                             resolve p A (resolve q B C) [82];
                      assume T [83];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_TAUT_R; SUBSET_TRANS; RESOLVE_CLAUSE; SUBSET_TAUT]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,83,82,81,80,79;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~~p IN C")
  (fun th -> then_ (RULE_ASSUM_TAC (REWRITE_RULE [th])) (ASSUME_TAC th))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,76,77,78;
                  ~tautologous (resolve q (resolve p A B) C)
                  ==> (?cl'.
                           cl' SUBSET resolve p A (resolve q B C) /\
                           (psresproof hyps sos T cl' \/
                            (?m.
                                 m < nb + nc + 1 /\
                                 npresproof (hyps DIFF sos) cl' m))) [84]
                  proof
                    assume ~tautologous (resolve q (resolve p A B) C) [85];
                    tautologous (resolve p A B)
                    ==> (?cl'.
                             cl' SUBSET resolve p A (resolve q B C) /\
                             (psresproof hyps sos T cl' \/
                              (?m.
                                   m < nb + nc + 1 /\
                                   npresproof (hyps DIFF sos) cl' m))) [86]
                    proof
                      assume tautologous (resolve p A B) [87];
                      ~~ p IN C
                      ==> (?cl'.
                               cl' SUBSET resolve p A (resolve q B C) /\
                               (psresproof hyps sos T cl' \/
                                (?m.
                                     m < nb + nc + 1 /\
                                     npresproof (hyps DIFF sos) cl' m))) [88]
                      proof
                        assume ~~ p IN C [89];
                        resolve p A (resolve q (resolve p A B) C) SUBSET
                        resolve p A (resolve q B C)
                        ==> ~~ p IN resolve q (resolve p A B) C
                        ==> (?cl'.
                                 cl' SUBSET resolve p A (resolve q B C) /\
                                 (psresproof hyps sos T cl' \/
                                  (?m.
                                       m < nb + nc + 1 /\
                                       npresproof (hyps DIFF sos) cl' m))) [90]
                        proof
                          assume resolve p A
                                 (resolve q (resolve p A B) C) SUBSET
                                 resolve p A (resolve q B C) [91];
                          assume ~~ p IN resolve q (resolve p A B) C [92];
                          resolve p A C SUBSET
                          resolve p A (resolve q B C) [93]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS; RESOLVE_TAUT_L; RESOLVE_CLAUSE]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,87,89,92,91;
                          resolve p A C SUBSET
                          resolve p A (resolve q B C)
                          ==> (?cl'.
                                   cl' SUBSET
                                   resolve p A (resolve q B C) /\
                                   (psresproof hyps sos T cl' \/
                                    (?m.
                                         m < nb + nc + 1 /\
                                         npresproof (hyps DIFF sos) cl'
                                         m))) [94]
                          proof
                            assume resolve p A C SUBSET
                                   resolve p A (resolve q B C) [95];
                            ~tautologous (resolve p A C) [96]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_TAUT]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,87,89,92,91,95;
                            (?cl'.
                                 cl' SUBSET resolve p A C /\
                                 (psresproof hyps sos T cl' \/
                                  (?m'.
                                       m' < nc /\
                                       npresproof (hyps DIFF sos) cl'
                                       m')))
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [97]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [SUBSET_TRANS; ARITH_RULE (parse_term "x < nc ==> x < nb + nc + 1")]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,87,89,92,91,95;
                            (~tautologous (resolve p A C)
                             ==> (?cl'.
                                      cl' SUBSET resolve p A C /\
                                      (psresproof hyps sos T cl' \/
                                       (?m'.
                                            m' < nc /\
                                            npresproof (hyps DIFF sos)
                                            cl'
                                            m'))))
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [98]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,87,89,92,91,95,96,97;
                            (psresproof hyps sos T A /\
                             npresproof (hyps DIFF sos) C nc /\
                             p IN A /\
                             ~~ p IN C /\
                             ~tautologous (resolve p A C)
                             ==> (?cl'.
                                      cl' SUBSET resolve p A C /\
                                      (psresproof hyps sos T cl' \/
                                       (?m'.
                                            m' < nc /\
                                            npresproof (hyps DIFF sos)
                                            cl'
                                            m'))))
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [99]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,87,89,92,91,95,98;
                            (!c1 c2 p.
                                 psresproof hyps sos T c1 /\
                                 npresproof (hyps DIFF sos) c2 nc /\
                                 p IN c1 /\
                                 ~~ p IN c2 /\
                                 ~tautologous (resolve p c1 c2)
                                 ==> (?cl'.
                                          cl' SUBSET resolve p c1 c2 /\
                                          (psresproof hyps sos T cl' \/
                                           (?m'.
                                                m' < nc /\
                                                npresproof
                                                (hyps DIFF sos)
                                                cl'
                                                m'))))
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [100]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "A:form->bool";
        parse_term "C:form->bool";
        parse_term "p:form"]))),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,87,89,92,91,95,99;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (C MATCH_MP (ARITH_RULE (parse_term "nc < nb + nc + 1"))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,87,89,92,91,95,100;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(resolve p A C) SUBSET (resolve p A (resolve q B C))")
  ASSUME_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,87,89,92,91,93,94;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ASSUME_TAC (C MATCH_MP (ASSUME (parse_term "~~p IN C")))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,87,89,90;
                      ~(~~ p IN C)
                      ==> (?cl'.
                               cl' SUBSET resolve p A (resolve q B C) /\
                               (psresproof hyps sos T cl' \/
                                (?m.
                                     m < nb + nc + 1 /\
                                     npresproof (hyps DIFF sos) cl' m))) [101]
                      proof
                        assume ~(~~ p IN C) [102];
                        resolve q (resolve p A B) C SUBSET
                        resolve p A (resolve q B C)
                        ==> (?cl'.
                                 cl' SUBSET resolve p A (resolve q B C) /\
                                 (psresproof hyps sos T cl' \/
                                  (?m.
                                       m < nb + nc + 1 /\
                                       npresproof (hyps DIFF sos) cl' m))) [103]
                        proof
                          assume resolve q (resolve p A B) C SUBSET
                                 resolve p A (resolve q B C) [104];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [SUBSET_TRANS;
  RESOLVE_TAUT_L;
  RESOLVE_CLAUSE;
  ARITH_RULE (parse_term "nc < nb + nc + 1")]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,87,102,104;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ASSUME_TAC (C MATCH_MP (ASSUME (parse_term "~(~~p IN C)")))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,87,102,103;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN C")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,87,88,101;
                    ~tautologous (resolve p A B)
                    ==> (?cl'.
                             cl' SUBSET resolve p A (resolve q B C) /\
                             (psresproof hyps sos T cl' \/
                              (?m.
                                   m < nb + nc + 1 /\
                                   npresproof (hyps DIFF sos) cl' m))) [105]
                    proof
                      assume ~tautologous (resolve p A B) [106];
                      !D.
                          psresproof hyps sos T D \/
                          (?m'.
                               m' < nb /\
                               npresproof (hyps DIFF sos) D m')
                          ==> D SUBSET resolve p A B
                          ==> (?cl'.
                                   cl' SUBSET
                                   resolve p A (resolve q B C) /\
                                   (psresproof hyps sos T cl' \/
                                    (?m.
                                         m < nb + nc + 1 /\
                                         npresproof (hyps DIFF sos) cl'
                                         m))) [107]
                      proof
                        let D be form->bool;
                        assume psresproof hyps sos T D \/
                               (?m'.
                                    m' < nb /\
                                    npresproof (hyps DIFF sos) D m') [108];
                        assume D SUBSET resolve p A B [109];
                        q IN D
                        ==> (?cl'.
                                 cl' SUBSET resolve p A (resolve q B C) /\
                                 (psresproof hyps sos T cl' \/
                                  (?m.
                                       m < nb + nc + 1 /\
                                       npresproof (hyps DIFF sos) cl' m))) [110]
                        proof
                          assume q IN D [111];
                          psresproof hyps sos T D
                          ==> (?cl'.
                                   cl' SUBSET
                                   resolve p A (resolve q B C) /\
                                   (psresproof hyps sos T cl' \/
                                    (?m.
                                         m < nb + nc + 1 /\
                                         npresproof (hyps DIFF sos) cl'
                                         m))) [112]
                          proof
                            assume psresproof hyps sos T D [113];
                            ~tautologous (resolve q D C) [114]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_TAUT; RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113;
                            !E.
                                E SUBSET resolve q D C /\
                                (psresproof hyps sos T E \/
                                 (?m'.
                                      m' < nc /\
                                      npresproof (hyps DIFF sos) E m'))
                                ==> (?cl'.
                                         cl' SUBSET
                                         resolve p A (resolve q B C) /\
                                         (psresproof hyps sos T cl' \/
                                          (?m.
                                               m < nb + nc + 1 /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m))) [115]
                            proof
                              let E be form->bool;
                              E SUBSET resolve q D C
                              ==> psresproof hyps sos T E
                              ==> (?cl'.
                                       cl' SUBSET
                                       resolve p A (resolve q B C) /\
                                       (psresproof hyps sos T cl' \/
                                        (?m.
                                             m < nb + nc + 1 /\
                                             npresproof (hyps DIFF sos)
                                             cl'
                                             m))) [116]
                              proof
                                assume E SUBSET resolve q D C [117];
                                psresproof hyps sos T E
                                ==> (?cl'.
                                         cl' SUBSET
                                         resolve p A (resolve q B C) /\
                                         (psresproof hyps sos T cl' \/
                                          (?m.
                                               m < nb + nc + 1 /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m))) [118]
                                proof
                                  assume psresproof hyps sos T E [119];
                                  ~~ p IN C
                                  ==> (?cl'.
                                           cl' SUBSET
                                           resolve p A (resolve q B C) /\
                                           (psresproof hyps sos T cl' \/
                                            (?m.
                                                 m < nb + nc + 1 /\
                                                 npresproof
                                                 (hyps DIFF sos)
                                                 cl'
                                                 m))) [120]
                                  proof
                                    assume ~~ p IN C [121];
                                    ~~ p IN E
                                    ==> (?cl'.
                                             cl' SUBSET
                                             resolve p A
                                             (resolve q B C) /\
                                             (psresproof hyps sos T cl' \/
                                              (?m.
                                                   m < nb + nc + 1 /\
                                                   npresproof
                                                   (hyps DIFF sos)
                                                   cl'
                                                   m))) [122]
                                    proof
                                      assume ~~ p IN E [123];
                                      resolve p A E SUBSET
                                      resolve p A (resolve q B C) [124]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,123;
                                      ~tautologous (resolve p A E) [125]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_TAUT; RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,123;
                                      psresproof hyps sos T A /\
                                      psresproof hyps sos T E /\
                                      p IN A /\
                                      ~~ p IN E /\
                                      (T \/ T) /\
                                      ~tautologous (resolve p A E) [126]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,123,125;
                                      ?s1 s2.
                                          psresproof hyps sos s1 A /\
                                          psresproof hyps sos s2 E /\
                                          p IN A /\
                                          ~~ p IN E /\
                                          (s1 \/ s2) /\
                                          ~tautologous (resolve p A E) [127]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "T"))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,123,126;
                                      psresproof hyps sos T
                                      (resolve p A E) [128]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL psresproof_RULES))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,123,127;
                                      psresproof hyps sos T
                                      (resolve p A E) \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           (resolve p A E)
                                           m) [129]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,123,128;
                                      resolve p A E SUBSET
                                      resolve p A (resolve q B C) /\
                                      (psresproof hyps sos T
                                       (resolve p A E) \/
                                       (?m.
                                            m < nb + nc + 1 /\
                                            npresproof (hyps DIFF sos)
                                            (resolve p A E)
                                            m)) [130]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,123,124,129;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "resolve p A E")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,123,130;
                                    ~(~~ p IN E)
                                    ==> (?cl'.
                                             cl' SUBSET
                                             resolve p A
                                             (resolve q B C) /\
                                             (psresproof hyps sos T cl' \/
                                              (?m.
                                                   m < nb + nc + 1 /\
                                                   npresproof
                                                   (hyps DIFF sos)
                                                   cl'
                                                   m))) [131]
                                    proof
                                      assume ~(~~ p IN E) [132];
                                      ~(~~ p IN E)
                                      ==> (!x.
                                               x IN E
                                               ==> x IN A /\ ~(x = p) \/
                                                   x IN E /\
                                                   ~(x = ~~ p)) [133]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121;
                                      ~(~~ p IN E)
                                      ==> E SUBSET resolve p A E [134]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; SUBSET; IN_UNION; IN_DELETE]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,133;
                                      E SUBSET resolve p A E [135]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(~~p IN E)")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,132,134;
                                      resolve p A E SUBSET
                                      resolve p A (resolve q B C) [136]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,132;
                                      E SUBSET resolve p A E /\
                                      resolve p A E SUBSET
                                      resolve p A (resolve q B C) [137]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,132,135,136;
                                      ?t.
                                          E SUBSET t /\
                                          t SUBSET
                                          resolve p A (resolve q B C) [138]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "resolve p A E")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,132,137;
                                      E SUBSET
                                      resolve p A (resolve q B C) [139]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,132,138;
                                      E SUBSET
                                      resolve p A (resolve q B C) /\
                                      (psresproof hyps sos T E \/
                                       (?m.
                                            m < nb + nc + 1 /\
                                            npresproof (hyps DIFF sos)
                                            E
                                            m)) [140]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,132,139;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "E:form->bool")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,132,140;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN E")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,121,122,131;
                                  ~(~~ p IN C)
                                  ==> (?cl'.
                                           cl' SUBSET
                                           resolve p A (resolve q B C) /\
                                           (psresproof hyps sos T cl' \/
                                            (?m.
                                                 m < nb + nc + 1 /\
                                                 npresproof
                                                 (hyps DIFF sos)
                                                 cl'
                                                 m))) [141]
                                  proof
                                    assume ~(~~ p IN C) [142];
                                    resolve q (resolve p A B) C SUBSET
                                    resolve p A (resolve q B C)
                                    ==> (?cl'.
                                             cl' SUBSET
                                             resolve p A
                                             (resolve q B C) /\
                                             (psresproof hyps sos T cl' \/
                                              (?m.
                                                   m < nb + nc + 1 /\
                                                   npresproof
                                                   (hyps DIFF sos)
                                                   cl'
                                                   m))) [143]
                                    proof
                                      assume resolve q (resolve p A B)
                                             C SUBSET
                                             resolve p A
                                             (resolve q B C) [144];
                                      E SUBSET
                                      resolve p A (resolve q B C) [145]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,113,117,119,142,144;
                                      E SUBSET
                                      resolve p A (resolve q B C) /\
                                      (psresproof hyps sos T E \/
                                       (?m.
                                            m < nb + nc + 1 /\
                                            npresproof (hyps DIFF sos)
                                            E
                                            m)) [146]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,113,117,119,142,144,145;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "E:form->bool")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,113,117,119,142,144,146;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ASSUME_TAC (C MATCH_MP (ASSUME (parse_term "~(~~p IN C)")))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,142,143;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN C")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,119,120,141;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,117,118;
                              E SUBSET resolve q D C
                              ==> (?m'.
                                       m' < nc /\
                                       npresproof (hyps DIFF sos) E m')
                              ==> (?cl'.
                                       cl' SUBSET
                                       resolve p A (resolve q B C) /\
                                       (psresproof hyps sos T cl' \/
                                        (?m.
                                             m < nb + nc + 1 /\
                                             npresproof (hyps DIFF sos)
                                             cl'
                                             m))) [147]
                              proof
                                assume E SUBSET resolve q D C [148];
                                !ne.
                                    npresproof (hyps DIFF sos) E ne
                                    ==> ne < nc
                                    ==> (?cl'.
                                             cl' SUBSET
                                             resolve p A
                                             (resolve q B C) /\
                                             (psresproof hyps sos T cl' \/
                                              (?m.
                                                   m < nb + nc + 1 /\
                                                   npresproof
                                                   (hyps DIFF sos)
                                                   cl'
                                                   m))) [149]
                                proof
                                  let ne be num;
                                  assume npresproof (hyps DIFF sos) E
                                         ne [150];
                                  assume ne < nc [151];
                                  ~~ p IN C
                                  ==> (?cl'.
                                           cl' SUBSET
                                           resolve p A (resolve q B C) /\
                                           (psresproof hyps sos T cl' \/
                                            (?m.
                                                 m < nb + nc + 1 /\
                                                 npresproof
                                                 (hyps DIFF sos)
                                                 cl'
                                                 m))) [152]
                                  proof
                                    assume ~~ p IN C [153];
                                    resolve p A
                                    (resolve q (resolve p A B) C) SUBSET
                                    resolve p A (resolve q B C)
                                    ==> ~~ p IN
                                        resolve q (resolve p A B) C
                                    ==> (?cl'.
                                             cl' SUBSET
                                             resolve p A
                                             (resolve q B C) /\
                                             (psresproof hyps sos T cl' \/
                                              (?m.
                                                   m < nb + nc + 1 /\
                                                   npresproof
                                                   (hyps DIFF sos)
                                                   cl'
                                                   m))) [154]
                                    proof
                                      assume resolve p A
                                             (resolve q (resolve p A B)
                                             C) SUBSET
                                             resolve p A
                                             (resolve q B C) [155];
                                      assume ~~ p IN
                                             resolve q (resolve p A B)
                                             C [156];
                                      ~~ p IN E
                                      ==> (?cl'.
                                               cl' SUBSET
                                               resolve p A
                                               (resolve q B C) /\
                                               (psresproof hyps sos T
                                                cl' \/
                                                (?m.
                                                     m < nb + nc + 1 /\
                                                     npresproof
                                                     (hyps DIFF sos)
                                                     cl'
                                                     m))) [157]
                                      proof
                                        assume ~~ p IN E [158];
                                        (~tautologous (resolve p A E)
                                         ==> (?cl'.
                                                  cl' SUBSET
                                                  resolve p A E /\
                                                  (psresproof hyps sos
                                                   T
                                                   cl' \/
                                                   (?m'.
                                                        m' < ne /\
                                                        npresproof
                                                        (hyps DIFF sos)
                                                        cl'
                                                        m'))))
                                        ==> (?cl'.
                                                 cl' SUBSET
                                                 resolve p A
                                                 (resolve q B C) /\
                                                 (psresproof hyps sos T
                                                  cl' \/
                                                  (?m.
                                                       m < nb + nc + 1 /\
                                                       npresproof
                                                       (hyps DIFF sos)
                                                       cl'
                                                       m))) [159]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [SUBSET_TAUT;
  RESOLVE_MONO;
  SUBSET_REFL;
  SUBSET_TRANS;
  ARITH_RULE (parse_term "m < ne /\\ ne < nc ==> m < nb + nc + 1")]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,158;
                                        (psresproof hyps sos T A /\
                                         npresproof (hyps DIFF sos) E
                                         ne /\
                                         p IN A /\
                                         ~~ p IN E /\
                                         ~tautologous (resolve p A E)
                                         ==> (?cl'.
                                                  cl' SUBSET
                                                  resolve p A E /\
                                                  (psresproof hyps sos
                                                   T
                                                   cl' \/
                                                   (?m'.
                                                        m' < ne /\
                                                        npresproof
                                                        (hyps DIFF sos)
                                                        cl'
                                                        m'))))
                                        ==> (?cl'.
                                                 cl' SUBSET
                                                 resolve p A
                                                 (resolve q B C) /\
                                                 (psresproof hyps sos T
                                                  cl' \/
                                                  (?m.
                                                       m < nb + nc + 1 /\
                                                       npresproof
                                                       (hyps DIFF sos)
                                                       cl'
                                                       m))) [160]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,158,159;
                                        (!c1 c2 p.
                                             psresproof hyps sos T c1 /\
                                             npresproof (hyps DIFF sos)
                                             c2
                                             ne /\
                                             p IN c1 /\
                                             ~~ p IN c2 /\
                                             ~tautologous
                                              (resolve p c1 c2)
                                             ==> (?cl'.
                                                      cl' SUBSET
                                                      resolve p c1 c2 /\
                                                      (psresproof hyps
                                                       sos
                                                       T
                                                       cl' \/
                                                       (?m'.
                                                            m' < ne /\
                                                            npresproof
                                                            (hyps DIFF
                                                             sos)
                                                            cl'
                                                            m'))))
                                        ==> (?cl'.
                                                 cl' SUBSET
                                                 resolve p A
                                                 (resolve q B C) /\
                                                 (psresproof hyps sos T
                                                  cl' \/
                                                  (?m.
                                                       m < nb + nc + 1 /\
                                                       npresproof
                                                       (hyps DIFF sos)
                                                       cl'
                                                       m))) [161]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "A:form->bool";
        parse_term "E:form->bool";
        parse_term "p:form"]))),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,158,160;
                                        (ne < nb + nc + 1
                                         ==> (!c1 c2 p.
                                                  psresproof hyps sos T
                                                  c1 /\
                                                  npresproof
                                                  (hyps DIFF sos)
                                                  c2
                                                  ne /\
                                                  p IN c1 /\
                                                  ~~ p IN c2 /\
                                                  ~tautologous
                                                   (resolve p c1 c2)
                                                  ==> (?cl'.
                                                           cl' SUBSET
                                                           resolve p c1
                                                           c2 /\
                                                           (psresproof
                                                            hyps
                                                            sos
                                                            T
                                                            cl' \/
                                                            (?m'.
                                                              m' < ne /\
                                                              npresproof
                                                              (hyps DIFF
                                                              sos)
                                                              cl'
                                                              m')))))
                                        ==> (?cl'.
                                                 cl' SUBSET
                                                 resolve p A
                                                 (resolve q B C) /\
                                                 (psresproof hyps sos T
                                                  cl' \/
                                                  (?m.
                                                       m < nb + nc + 1 /\
                                                       npresproof
                                                       (hyps DIFF sos)
                                                       cl'
                                                       m))) [162]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "ne < nc ==> ne < nb + nc + 1")]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,158,161;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "ne:num")))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,158,162;
                                      ~(~~ p IN E)
                                      ==> (?cl'.
                                               cl' SUBSET
                                               resolve p A
                                               (resolve q B C) /\
                                               (psresproof hyps sos T
                                                cl' \/
                                                (?m.
                                                     m < nb + nc + 1 /\
                                                     npresproof
                                                     (hyps DIFF sos)
                                                     cl'
                                                     m))) [163]
                                      proof
                                        assume ~(~~ p IN E) [164];
                                        ~(~~ p IN E)
                                        ==> (!x.
                                                 x IN E
                                                 ==> x IN A /\ ~(x = p) \/
                                                     x IN E /\
                                                     ~(x = ~~ p)) [165]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155;
                                        ~(~~ p IN E)
                                        ==> E SUBSET resolve p A E [166]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; SUBSET; IN_UNION; IN_DELETE]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,165;
                                        E SUBSET resolve p A E [167]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(~~p IN E)")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,164,166;
                                        resolve p A E SUBSET
                                        resolve p A (resolve q B C) [168]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,164;
                                        E SUBSET resolve p A E /\
                                        resolve p A E SUBSET
                                        resolve p A (resolve q B C) [169]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,164,167,168;
                                        ?t.
                                            E SUBSET t /\
                                            t SUBSET
                                            resolve p A (resolve q B C) [170]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "resolve p A E")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,164,169;
                                        E SUBSET
                                        resolve p A (resolve q B C) [171]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,164,170;
                                        psresproof hyps sos T E \/
                                        (?m.
                                             m < nb + nc + 1 /\
                                             npresproof (hyps DIFF sos)
                                             E
                                             m) [172]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "ne < nc ==> ne < nb + nc + 1")]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,164;
                                        E SUBSET
                                        resolve p A (resolve q B C) /\
                                        (psresproof hyps sos T E \/
                                         (?m.
                                              m < nb + nc + 1 /\
                                              npresproof
                                              (hyps DIFF sos)
                                              E
                                              m)) [173]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,164,171,172;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "E:form->bool")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,164,173;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN E")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,113,148,151,150,153,156,155,157,163;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ASSUME_TAC (C MATCH_MP (ASSUME (parse_term "~~p IN C")))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,148,151,150,153,154;
                                  ~(~~ p IN C)
                                  ==> (?cl'.
                                           cl' SUBSET
                                           resolve p A (resolve q B C) /\
                                           (psresproof hyps sos T cl' \/
                                            (?m.
                                                 m < nb + nc + 1 /\
                                                 npresproof
                                                 (hyps DIFF sos)
                                                 cl'
                                                 m))) [174]
                                  proof
                                    assume ~(~~ p IN C) [175];
                                    resolve q (resolve p A B) C SUBSET
                                    resolve p A (resolve q B C)
                                    ==> (?cl'.
                                             cl' SUBSET
                                             resolve p A
                                             (resolve q B C) /\
                                             (psresproof hyps sos T cl' \/
                                              (?m.
                                                   m < nb + nc + 1 /\
                                                   npresproof
                                                   (hyps DIFF sos)
                                                   cl'
                                                   m))) [176]
                                    proof
                                      assume resolve q (resolve p A B)
                                             C SUBSET
                                             resolve p A
                                             (resolve q B C) [177];
                                      E SUBSET
                                      resolve p A (resolve q B C) /\
                                      (psresproof hyps sos T E \/
                                       (?m.
                                            m < nb + nc + 1 /\
                                            npresproof (hyps DIFF sos)
                                            E
                                            m)) [178]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [RESOLVE_MONO;
  SUBSET_REFL;
  SUBSET_TRANS;
  ARITH_RULE (parse_term "ne < nc ==> ne < nb + nc + 1")]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,113,148,151,150,175,177;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "E:form->bool")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,113,148,151,150,175,177,178;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ASSUME_TAC (C MATCH_MP (ASSUME (parse_term "~(~~p IN C)")))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,148,151,150,175,176;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN C")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,148,151,150,152,174;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ne:num") STRIP_ASSUME_TAC)),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,148,149;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,116,147;
                            (?cl'.
                                 cl' SUBSET resolve q D C /\
                                 (psresproof hyps sos T cl' \/
                                  (?m'.
                                       m' < nc /\
                                       npresproof (hyps DIFF sos) cl'
                                       m')))
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [179]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "E:form->bool") MP_TAC)),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,115;
                            (~tautologous (resolve q D C)
                             ==> (?cl'.
                                      cl' SUBSET resolve q D C /\
                                      (psresproof hyps sos T cl' \/
                                       (?m'.
                                            m' < nc /\
                                            npresproof (hyps DIFF sos)
                                            cl'
                                            m'))))
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [180]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,114,179;
                            (psresproof hyps sos T D /\
                             npresproof (hyps DIFF sos) C nc /\
                             q IN D /\
                             ~~ q IN C /\
                             ~tautologous (resolve q D C)
                             ==> (?cl'.
                                      cl' SUBSET resolve q D C /\
                                      (psresproof hyps sos T cl' \/
                                       (?m'.
                                            m' < nc /\
                                            npresproof (hyps DIFF sos)
                                            cl'
                                            m'))))
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [181]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,180;
                            (!c1 c2 p.
                                 psresproof hyps sos T c1 /\
                                 npresproof (hyps DIFF sos) c2 nc /\
                                 p IN c1 /\
                                 ~~ p IN c2 /\
                                 ~tautologous (resolve p c1 c2)
                                 ==> (?cl'.
                                          cl' SUBSET resolve p c1 c2 /\
                                          (psresproof hyps sos T cl' \/
                                           (?m'.
                                                m' < nc /\
                                                npresproof
                                                (hyps DIFF sos)
                                                cl'
                                                m'))))
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [182]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "D:form->bool";
        parse_term "C:form->bool";
        parse_term "q:form"]))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,181;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (C MATCH_MP (ARITH_RULE (parse_term "nc < nb + nc + 1"))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,113,182;
                          !nd.
                              npresproof (hyps DIFF sos) D nd
                              ==> nd < nb
                              ==> (?cl'.
                                       cl' SUBSET
                                       resolve p A (resolve q B C) /\
                                       (psresproof hyps sos T cl' \/
                                        (?m.
                                             m < nb + nc + 1 /\
                                             npresproof (hyps DIFF sos)
                                             cl'
                                             m))) [183]
                          proof
                            let nd be num;
                            assume npresproof (hyps DIFF sos) D nd [184];
                            assume nd < nb [185];
                            ~~ p IN C
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [186]
                            proof
                              assume ~~ p IN C [187];
                              resolve p A (resolve q (resolve p A B) C) SUBSET
                              resolve p A (resolve q B C)
                              ==> ~~ p IN resolve q (resolve p A B) C
                              ==> (?cl'.
                                       cl' SUBSET
                                       resolve p A (resolve q B C) /\
                                       (psresproof hyps sos T cl' \/
                                        (?m.
                                             m < nb + nc + 1 /\
                                             npresproof (hyps DIFF sos)
                                             cl'
                                             m))) [188]
                              proof
                                assume resolve p A
                                       (resolve q (resolve p A B) C) SUBSET
                                       resolve p A (resolve q B C) [189];
                                assume ~~ p IN
                                       resolve q (resolve p A B) C [190];
                                npresproof (hyps DIFF sos) D nd /\
                                npresproof (hyps DIFF sos) C nc /\
                                q IN D /\
                                ~~ q IN C [191]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189;
                                npresproof (hyps DIFF sos)
                                (resolve q D C)
                                (nd + nc + 1) [192]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL npresproof_RULES))),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,191;
                                ~(~~ p = ~~ q) [193]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_NEGATE]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189;
                                ~~ p IN C
                                ==> ~(~~ p = ~~ q)
                                ==> ~~ p IN D /\ ~(~~ p = q) \/
                                    ~~ p IN C /\ ~(~~ p = ~~ q) [194]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,190,189;
                                ~~ p IN C
                                ==> ~(~~ p = ~~ q)
                                ==> ~~ p IN resolve q D C [195]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,190,189,194;
                                ~(~~ p = ~~ q)
                                ==> ~~ p IN resolve q D C [196]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~~p IN C")),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,195;
                                ~~ p IN resolve q D C [197]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(~~p = ~~q)") MP_TAC),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,193,196;
                                ~tautologous
                                 (resolve p A (resolve q D C)) [198]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_TAUT; RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189;
                                npresproof (hyps DIFF sos)
                                (resolve q D C)
                                (nd + nc + 1) /\
                                ~~ p IN resolve q D C /\
                                ~tautologous
                                 (resolve p A (resolve q D C)) [199]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,192,197,198;
                                (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q D C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m'.
                                           m' < nd + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m')))
                                ==> (?cl'.
                                         cl' SUBSET
                                         resolve p A (resolve q B C) /\
                                         (psresproof hyps sos T cl' \/
                                          (?m.
                                               m < nb + nc + 1 /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m))) [200]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [RESOLVE_MONO;
  SUBSET_REFL;
  SUBSET_TRANS;
  ARITH_RULE (parse_term "d < b /\\ m < d + c ==> m < b + c")]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189;
                                (npresproof (hyps DIFF sos)
                                 (resolve q D C)
                                 (nd + nc + 1) /\
                                 ~~ p IN resolve q D C /\
                                 ~tautologous
                                  (resolve p A (resolve q D C))
                                 ==> (?cl'.
                                          cl' SUBSET
                                          resolve p A (resolve q D C) /\
                                          (psresproof hyps sos T cl' \/
                                           (?m'.
                                                m' < nd + nc + 1 /\
                                                npresproof
                                                (hyps DIFF sos)
                                                cl'
                                                m'))))
                                ==> (?cl'.
                                         cl' SUBSET
                                         resolve p A (resolve q B C) /\
                                         (psresproof hyps sos T cl' \/
                                          (?m.
                                               m < nb + nc + 1 /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m))) [201]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,199,200;
                                (psresproof hyps sos T A /\
                                 npresproof (hyps DIFF sos)
                                 (resolve q D C)
                                 (nd + nc + 1) /\
                                 p IN A /\
                                 ~~ p IN resolve q D C /\
                                 ~tautologous
                                  (resolve p A (resolve q D C))
                                 ==> (?cl'.
                                          cl' SUBSET
                                          resolve p A (resolve q D C) /\
                                          (psresproof hyps sos T cl' \/
                                           (?m'.
                                                m' < nd + nc + 1 /\
                                                npresproof
                                                (hyps DIFF sos)
                                                cl'
                                                m'))))
                                ==> (?cl'.
                                         cl' SUBSET
                                         resolve p A (resolve q B C) /\
                                         (psresproof hyps sos T cl' \/
                                          (?m.
                                               m < nb + nc + 1 /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m))) [202]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,201;
                                (!c1 c2 p.
                                     psresproof hyps sos T c1 /\
                                     npresproof (hyps DIFF sos) c2
                                     (nd + nc + 1) /\
                                     p IN c1 /\
                                     ~~ p IN c2 /\
                                     ~tautologous (resolve p c1 c2)
                                     ==> (?cl'.
                                              cl' SUBSET
                                              resolve p c1 c2 /\
                                              (psresproof hyps sos T
                                               cl' \/
                                               (?m'.
                                                    m' < nd + nc + 1 /\
                                                    npresproof
                                                    (hyps DIFF sos)
                                                    cl'
                                                    m'))))
                                ==> (?cl'.
                                         cl' SUBSET
                                         resolve p A (resolve q B C) /\
                                         (psresproof hyps sos T cl' \/
                                          (?m.
                                               m < nb + nc + 1 /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m))) [203]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "A:form->bool";
        parse_term "resolve q D C";
        parse_term "p:form"]))),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,202;
                                (nd < nb
                                 ==> (!c1 c2 p.
                                          psresproof hyps sos T c1 /\
                                          npresproof (hyps DIFF sos) c2
                                          (nd + nc + 1) /\
                                          p IN c1 /\
                                          ~~ p IN c2 /\
                                          ~tautologous
                                           (resolve p c1 c2)
                                          ==> (?cl'.
                                                   cl' SUBSET
                                                   resolve p c1 c2 /\
                                                   (psresproof hyps sos
                                                    T
                                                    cl' \/
                                                    (?m'.
                                                         m' <
                                                         nd + nc + 1 /\
                                                         npresproof
                                                         (hyps DIFF
                                                          sos)
                                                         cl'
                                                         m')))))
                                ==> (?cl'.
                                         cl' SUBSET
                                         resolve p A (resolve q B C) /\
                                         (psresproof hyps sos T cl' \/
                                          (?m.
                                               m < nb + nc + 1 /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m))) [204]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,203;
                                (nd + nc + 1 < nb + nc + 1
                                 ==> (!c1 c2 p.
                                          psresproof hyps sos T c1 /\
                                          npresproof (hyps DIFF sos) c2
                                          (nd + nc + 1) /\
                                          p IN c1 /\
                                          ~~ p IN c2 /\
                                          ~tautologous
                                           (resolve p c1 c2)
                                          ==> (?cl'.
                                                   cl' SUBSET
                                                   resolve p c1 c2 /\
                                                   (psresproof hyps sos
                                                    T
                                                    cl' \/
                                                    (?m'.
                                                         m' <
                                                         nd + nc + 1 /\
                                                         npresproof
                                                         (hyps DIFF
                                                          sos)
                                                         cl'
                                                         m')))))
                                ==> (?cl'.
                                         cl' SUBSET
                                         resolve p A (resolve q B C) /\
                                         (psresproof hyps sos T cl' \/
                                          (?m.
                                               m < nb + nc + 1 /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m))) [205]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_ADD_RCANCEL]),14,13,12,11,10,9,8,7,6,5,4,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,204;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "nd + nc + 1")))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,85,106,109,111,185,184,187,190,189,205;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ASSUME_TAC (C MATCH_MP (ASSUME (parse_term "~~p IN C")))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,185,184,187,188;
                            ~(~~ p IN C)
                            ==> (?cl'.
                                     cl' SUBSET
                                     resolve p A (resolve q B C) /\
                                     (psresproof hyps sos T cl' \/
                                      (?m.
                                           m < nb + nc + 1 /\
                                           npresproof (hyps DIFF sos)
                                           cl'
                                           m))) [206]
                            proof
                              assume ~(~~ p IN C) [207];
                              resolve q (resolve p A B) C SUBSET
                              resolve p A (resolve q B C)
                              ==> (?cl'.
                                       cl' SUBSET
                                       resolve p A (resolve q B C) /\
                                       (psresproof hyps sos T cl' \/
                                        (?m.
                                             m < nb + nc + 1 /\
                                             npresproof (hyps DIFF sos)
                                             cl'
                                             m))) [208]
                              proof
                                assume resolve q (resolve p A B) C SUBSET
                                       resolve p A (resolve q B C) [209];
                                resolve q D C SUBSET
                                resolve p A (resolve q B C) [210]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_MONO; SUBSET_REFL; SUBSET_TRANS]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,185,184,207,209;
                                npresproof (hyps DIFF sos) D nd /\
                                npresproof (hyps DIFF sos) C nc /\
                                q IN D /\
                                ~~ q IN C [211]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,185,184,207,209;
                                npresproof (hyps DIFF sos)
                                (resolve q D C)
                                (nd + nc + 1) [212]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL npresproof_RULES))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,185,184,207,209,211;
                                nd + nc + 1 < nb + nc + 1 /\
                                npresproof (hyps DIFF sos)
                                (resolve q D C)
                                (nd + nc + 1) [213]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_RCANCEL]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,185,184,207,209,212;
                                ?m.
                                    m < nb + nc + 1 /\
                                    npresproof (hyps DIFF sos)
                                    (resolve q D C)
                                    m [214]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "nd + nc + 1")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,185,184,207,209,213;
                                psresproof hyps sos T (resolve q D C) \/
                                (?m.
                                     m < nb + nc + 1 /\
                                     npresproof (hyps DIFF sos)
                                     (resolve q D C)
                                     m) [215]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,185,184,207,209,214;
                                resolve q D C SUBSET
                                resolve p A (resolve q B C) /\
                                (psresproof hyps sos T (resolve q D C) \/
                                 (?m.
                                      m < nb + nc + 1 /\
                                      npresproof (hyps DIFF sos)
                                      (resolve q D C)
                                      m)) [216]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,185,184,207,209,210,215;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "resolve q D C")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,109,111,185,184,207,209,216;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) ASSUME_TAC (C MATCH_MP (ASSUME (parse_term "~(~~p IN C)")))))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,185,184,207,208;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN C")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,185,184,186,206;
                          (?m'.
                               m' < nb /\
                               npresproof (hyps DIFF sos) D m')
                          ==> (?cl'.
                                   cl' SUBSET
                                   resolve p A (resolve q B C) /\
                                   (psresproof hyps sos T cl' \/
                                    (?m.
                                         m < nb + nc + 1 /\
                                         npresproof (hyps DIFF sos) cl'
                                         m))) [217]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "nd:num") STRIP_ASSUME_TAC)),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,111,183;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM (DISJ_CASES_THEN MP_TAC)),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,108,111,112,217;
                        ~(q IN D)
                        ==> (?cl'.
                                 cl' SUBSET resolve p A (resolve q B C) /\
                                 (psresproof hyps sos T cl' \/
                                  (?m.
                                       m < nb + nc + 1 /\
                                       npresproof (hyps DIFF sos) cl' m))) [218]
                        proof
                          assume ~(q IN D) [219];
                          (~(~~ p IN C)
                           ==> (!x.
                                    (x IN A /\ ~(x = p) \/
                                     x IN B /\ ~(x = ~~ p)) /\
                                    ~(x = q) \/
                                    x IN C /\ ~(x = ~~ q)
                                    ==> x IN A /\ ~(x = p) \/
                                        (x IN B /\ ~(x = q) \/
                                         x IN C /\ ~(x = ~~ q)) /\
                                        ~(x = ~~ p)))
                          ==> ~(q IN D)
                          ==> (!x.
                                   x IN D
                                   ==> x IN A /\ ~(x = p) \/
                                       x IN B /\ ~(x = ~~ p))
                          ==> (!x.
                                   x IN D
                                   ==> x IN A /\ ~(x = p) \/
                                       (x IN B /\ ~(x = q) \/
                                        x IN C /\ ~(x = ~~ q)) /\
                                       ~(x = ~~ p)) [220]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,108;
                          (~(~~ p IN C)
                           ==> resolve q (resolve p A B) C SUBSET
                               resolve p A (resolve q B C))
                          ==> ~(q IN D)
                          ==> D SUBSET resolve p A B
                          ==> D SUBSET resolve p A (resolve q B C) [221]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; SUBSET; IN_UNION; IN_DELETE]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,69,74,85,106,108,220;
                          D SUBSET resolve p A (resolve q B C) [222]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "D SUBSET resolve p A B";
  parse_term "~(q:form IN D)";
  parse_term
    "~(~~ p IN C)\n         ==> resolve q (resolve p A B) C SUBSET\n             resolve p A (resolve q B C)"]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,108,219,221;
                          psresproof hyps sos T D \/
                          (?m.
                               m < nb + nc + 1 /\
                               npresproof (hyps DIFF sos) D m) [223]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "x < nb ==> x < nb + nc + 1")]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,108,219;
                          D SUBSET resolve p A (resolve q B C) /\
                          (psresproof hyps sos T D \/
                           (?m.
                                m < nb + nc + 1 /\
                                npresproof (hyps DIFF sos) D m)) [224]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,108,219,222,223;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "D:form->bool")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,108,219,224;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q:form IN D")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,109,108,110,218;
                      (?cl'.
                           cl' SUBSET resolve p A B /\
                           (psresproof hyps sos T cl' \/
                            (?m'.
                                 m' < nb /\
                                 npresproof (hyps DIFF sos) cl' m')))
                      ==> (?cl'.
                               cl' SUBSET resolve p A (resolve q B C) /\
                               (psresproof hyps sos T cl' \/
                                (?m.
                                     m < nb + nc + 1 /\
                                     npresproof (hyps DIFF sos) cl' m))) [225]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "D:form->bool") (CONJUNCTS_THEN ASSUME_TAC))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,107;
                      (psresproof hyps sos T A /\
                       npresproof (hyps DIFF sos) B nb /\
                       p IN A /\
                       ~~ p IN B /\
                       ~tautologous (resolve p A B)
                       ==> (?cl'.
                                cl' SUBSET resolve p A B /\
                                (psresproof hyps sos T cl' \/
                                 (?m'.
                                      m' < nb /\
                                      npresproof (hyps DIFF sos) cl' m'))))
                      ==> (?cl'.
                               cl' SUBSET resolve p A (resolve q B C) /\
                               (psresproof hyps sos T cl' \/
                                (?m.
                                     m < nb + nc + 1 /\
                                     npresproof (hyps DIFF sos) cl' m))) [226]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,225;
                      (!c1 c2 p.
                           psresproof hyps sos T c1 /\
                           npresproof (hyps DIFF sos) c2 nb /\
                           p IN c1 /\
                           ~~ p IN c2 /\
                           ~tautologous (resolve p c1 c2)
                           ==> (?cl'.
                                    cl' SUBSET resolve p c1 c2 /\
                                    (psresproof hyps sos T cl' \/
                                     (?m'.
                                          m' < nb /\
                                          npresproof (hyps DIFF sos)
                                          cl'
                                          m'))))
                      ==> (?cl'.
                               cl' SUBSET resolve p A (resolve q B C) /\
                               (psresproof hyps sos T cl' \/
                                (?m.
                                     m < nb + nc + 1 /\
                                     npresproof (hyps DIFF sos) cl' m))) [227]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "A:form->bool";
        parse_term "B:form->bool";
        parse_term "p:form"]))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,226;
                      (nb < nb + nc + 1
                       ==> (!c1 c2 p.
                                psresproof hyps sos T c1 /\
                                npresproof (hyps DIFF sos) c2 nb /\
                                p IN c1 /\
                                ~~ p IN c2 /\
                                ~tautologous (resolve p c1 c2)
                                ==> (?cl'.
                                         cl' SUBSET resolve p c1 c2 /\
                                         (psresproof hyps sos T cl' \/
                                          (?m'.
                                               m' < nb /\
                                               npresproof
                                               (hyps DIFF sos)
                                               cl'
                                               m')))))
                      ==> (?cl'.
                               cl' SUBSET resolve p A (resolve q B C) /\
                               (psresproof hyps sos T cl' \/
                                (?m.
                                     m < nb + nc + 1 /\
                                     npresproof (hyps DIFF sos) cl' m))) [228]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "nb < nb + nc + 1")]),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,227;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "nb:num")))),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,106,228;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "tautologous(resolve p A B)")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,85,86,105;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "tautologous(resolve q (resolve p A B) C)")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,74,75,84;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~~p IN C ==> ~~p IN (resolve q (resolve p A B) C)")
  ASSUME_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,69,72,73;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~~p IN C ==> (resolve p A (resolve q (resolve p A B) C)) SUBSET\n                 (resolve p A (resolve q B C))")
  ASSUME_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,64,67,68;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(~~p IN C)\n    ==> (resolve q (resolve p A B) C) SUBSET (resolve p A (resolve q B C))")
  ASSUME_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,59,62,63;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form = q")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,27,28,58;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "tautologous (resolve q B C)")),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,23,22,24,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal p /\\ literal q") STRIP_ASSUME_TAC),14,13,12,11,10,9,8,7,6,5,4,3,19,18,17,20,21;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause A /\\ clause B /\\ clause C")
  STRIP_ASSUME_TAC),14,13,12,11,10,9,8,7,6,5,4,3,15,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUPPORT_SYMMETRIC = Miz3_inline.prove
 (`!hyps sos A B C p q nb nc.
      (!c. c IN hyps ==> clause c /\ ~tautologous c) /\
      ~tautologous(resolve p A (resolve q B C)) /\
      psresproof hyps sos T A /\
      npresproof (hyps DIFF sos) B nb /\
      npresproof (hyps DIFF sos) C nc /\
      p IN A /\ ~~p IN (resolve q B C) /\ q IN B /\ ~~ q IN C /\
      (!m. m < nb + nc + 1
              ==> (!c1 c2 p.
                       psresproof hyps sos T c1 /\
                       npresproof (hyps DIFF sos) c2 m /\
                       p IN c1 /\
                       ~~ p IN c2 /\
                       ~tautologous (resolve p c1 c2)
                       ==> (?cl'. cl' SUBSET resolve p c1 c2 /\
                                  (psresproof hyps sos T cl' \/
                                   (?m'. m' < m /\
                                         npresproof (hyps DIFF sos) cl' m')))))
      ==> ?cl'. cl' SUBSET resolve p A (resolve q B C) /\
                (psresproof hyps sos T cl' \/
                 ?m. m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m)`,
  ("@binding:Logic/support.ml:302:4:SUPPORT_SYMMETRIC:0", {miz|!hyps sos A B C p q nb nc. ((forall c. c IN hyps ==> clause c /\ ~tautologous c) /\
~tautologous (resolve p A (resolve q B C)) /\
psresproof hyps sos true A /\
npresproof (hyps DIFF sos) B nb /\
npresproof (hyps DIFF sos) C nc /\
p IN A /\
~~ p IN resolve q B C /\
q IN B /\
~~ q IN C /\
(forall m.
     m < nb + nc + 1
     ==> (forall c1 c2 p.
              psresproof hyps sos true c1 /\
              npresproof (hyps DIFF sos) c2 m /\
              p IN c1 /\
              ~~ p IN c2 /\
              ~tautologous (resolve p c1 c2)
              ==> (exists cl'.
                       cl' SUBSET resolve p c1 c2 /\
                       (psresproof hyps sos true cl' \/
                        (exists m'.
                             m' < m /\
                             npresproof (hyps DIFF sos) cl' m')))))
==> (exists cl'.
         cl' SUBSET resolve p A (resolve q B C) /\
         (psresproof hyps sos true cl' \/
          (exists m.
               m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))))
proof
  let hyps sos be (form->bool)->bool;
  let A B C be form->bool;
  let p q be form;
  let nb nc be num;
  assume (forall c. c IN hyps ==> clause c /\ ~tautologous c) /\
  ~tautologous (resolve p A (resolve q B C)) /\
  psresproof hyps sos true A /\
  npresproof (hyps DIFF sos) B nb /\
  npresproof (hyps DIFF sos) C nc /\
  p IN A /\
  ~~ p IN resolve q B C /\
  q IN B /\
  ~~ q IN C /\
  (forall m.
       m < nb + nc + 1
       ==> (forall c1 c2 p.
                psresproof hyps sos true c1 /\
                npresproof (hyps DIFF sos) c2 m /\
                p IN c1 /\
                ~~ p IN c2 /\
                ~tautologous (resolve p c1 c2)
                ==> (exists cl'.
                         cl' SUBSET resolve p c1 c2 /\
                         (psresproof hyps sos true cl' \/
                          (exists m'.
                               m' < m /\
                               npresproof (hyps DIFF sos) cl' m'))))) [hyp];
  forall c. c IN hyps ==> clause c /\ ~tautologous c [part] by MESON_TAC, hyp;
  ~tautologous (resolve p A (resolve q B C)) [part2] by MESON_TAC, hyp;
  psresproof hyps sos true A [part3] by MESON_TAC, hyp;
  npresproof (hyps DIFF sos) B nb [part4] by MESON_TAC, hyp;
  npresproof (hyps DIFF sos) C nc [part5] by MESON_TAC, hyp;
  p IN A [part6] by MESON_TAC, hyp;
  ~~ p IN resolve q B C [part7] by MESON_TAC, hyp;
  q IN B [part8] by MESON_TAC, hyp;
  ~~ q IN C [part9] by MESON_TAC, hyp;
  forall m.
      m < nb + nc + 1
      ==> (forall c1 c2 p.
               psresproof hyps sos true c1 /\
               npresproof (hyps DIFF sos) c2 m /\
               p IN c1 /\
               ~~ p IN c2 /\
               ~tautologous (resolve p c1 c2)
               ==> (exists cl'.
                        cl' SUBSET resolve p c1 c2 /\
                        (psresproof hyps sos true cl' \/
                         (exists m'.
                              m' < m /\ npresproof (hyps DIFF sos) cl' m')))) [part10] by MESON_TAC, hyp;
  now [first]
    assume ~~ p IN B [hyp2];
    assume ~(~~ p = q) [hyp3];
    thus exists cl'.
        cl' SUBSET resolve p A (resolve q B C) /\
        (psresproof hyps sos true cl' \/
         (exists m. m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))
    proof
      ((forall c. c IN hyps ==> clause c /\ ~tautologous c) /\
       ~tautologous (resolve p A (resolve q B C)) /\
       psresproof hyps sos true A /\
       npresproof (hyps DIFF sos) B nb /\
       npresproof (hyps DIFF sos) C nc /\
       p IN A /\
       ~~ p IN resolve q B C /\
       q IN B /\
       ~~ q IN C /\
       ~~ p IN B /\
       ~(q = ~~ p) /\
       (forall m.
            m < nb + nc + 1
            ==> (forall c1 c2 p.
                     psresproof hyps sos true c1 /\
                     npresproof (hyps DIFF sos) c2 m /\
                     p IN c1 /\
                     ~~ p IN c2 /\
                     ~tautologous (resolve p c1 c2)
                     ==> (exists cl'.
                              cl' SUBSET resolve p c1 c2 /\
                              (psresproof hyps sos true cl' \/
                               (exists m'.
                                    m' < m /\
                                    npresproof (hyps DIFF sos) cl' m')))))
       ==> (exists cl'.
                cl' SUBSET resolve p A (resolve q B C) /\
                (psresproof hyps sos true cl' \/
                 (exists m.
                      m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))))
      ==> (exists cl'.
               cl' SUBSET resolve p A (resolve q B C) /\
               (psresproof hyps sos true cl' \/
                (exists m.
                     m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [sufficient3] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp2, hyp3;
    qed by MP_TAC
      (SPECL
         [`hyps:(form->bool)->bool`;
         `sos:(form->bool)->bool`;
         `A:form->bool`;
         `B:form->bool`;
         `C:form->bool`;
         `p:form`;
         `q:form`;
         `nb:num`;
         `nc:num`] SUPPORT_ASYMMETRIC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp2, hyp3, sufficient3;
  end;
  now [second]
    assume ~~ p IN C [hyp4];
    assume ~(~~ p = ~~ q) [hyp5];
    thus exists cl'.
        cl' SUBSET resolve p A (resolve q B C) /\
        (psresproof hyps sos true cl' \/
         (exists m. m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))
    proof
      clause A /\ clause B /\ clause C [first2] by ASM_MESON_TAC [PSRESPROOF_CLAUSE; NPRESPROOF_CLAUSE; IN_DIFF], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, hyp5;
      now [second2]
        assume clause A [hyp6];
        assume clause B [hyp7];
        assume clause C [hyp8];
        thus (~tautologous (resolve p A (resolve (~~ q) C B)) /\
         ~~ p IN resolve (~~ q) C B /\
         ~~ (~~ q) IN B /\
         (forall m.
              m < nc + nb + 1
              ==> (forall c1 c2 p.
                       psresproof hyps sos true c1 /\
                       npresproof (hyps DIFF sos) c2 m /\
                       p IN c1 /\
                       ~~ p IN c2 /\
                       ~tautologous (resolve p c1 c2)
                       ==> (exists cl'.
                                cl' SUBSET resolve p c1 c2 /\
                                (psresproof hyps sos true cl' \/
                                 (exists m'.
                                      m' < m /\
                                      npresproof (hyps DIFF sos) cl' m')))))
         ==> (exists cl'.
                  cl' SUBSET resolve p A (resolve (~~ q) C B) /\
                  (psresproof hyps sos true cl' \/
                   (exists m.
                        m < nc + nb + 1 /\ npresproof (hyps DIFF sos) cl' m))))
        ==> (exists cl'.
                 cl' SUBSET resolve p A (resolve q B C) /\
                 (psresproof hyps sos true cl' \/
                  (exists m.
                       m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m)))
        proof
          literal q [fact] by ASM_MESON_TAC [clause], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, hyp5, hyp6, hyp7, hyp8;
          (~tautologous (resolve p A (resolve (~~ q) C B)) /\
           ~~ p IN resolve (~~ q) C B /\
           ~~ (~~ q) IN B /\
           (forall m.
                m < nb + nc + 1
                ==> (forall c1 c2 p.
                         psresproof hyps sos true c1 /\
                         npresproof (hyps DIFF sos) c2 m /\
                         p IN c1 /\
                         ~~ p IN c2 /\
                         ~tautologous (resolve p c1 c2)
                         ==> (exists cl'.
                                  cl' SUBSET resolve p c1 c2 /\
                                  (psresproof hyps sos true cl' \/
                                   (exists m'.
                                        m' < m /\
                                        npresproof (hyps DIFF sos) cl' m')))))
           ==> (exists cl'.
                    cl' SUBSET resolve p A (resolve (~~ q) C B) /\
                    (psresproof hyps sos true cl' \/
                     (exists m.
                          m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))))
          ==> (exists cl'.
                   cl' SUBSET resolve p A (resolve q B C) /\
                   (psresproof hyps sos true cl' \/
                    (exists m.
                         m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [sufficient6] by ASM_SIMP_TAC [RESOLVE_SYM; NEGATE_NEGATE], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, hyp5, hyp6, hyp7, hyp8, fact;
        qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
          [ARITH_RULE `a + b + 1 = b + a + 1`], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, hyp5, hyp6, hyp7, hyp8, fact, sufficient6;
      end;
      (~tautologous (resolve p A (resolve (~~ q) C B)) /\
       ~~ p IN resolve (~~ q) C B /\
       ~~ (~~ q) IN B /\
       (forall m.
            m < nc + nb + 1
            ==> (forall c1 c2 p.
                     psresproof hyps sos true c1 /\
                     npresproof (hyps DIFF sos) c2 m /\
                     p IN c1 /\
                     ~~ p IN c2 /\
                     ~tautologous (resolve p c1 c2)
                     ==> (exists cl'.
                              cl' SUBSET resolve p c1 c2 /\
                              (psresproof hyps sos true cl' \/
                               (exists m'.
                                    m' < m /\
                                    npresproof (hyps DIFF sos) cl' m')))))
       ==> (exists cl'.
                cl' SUBSET resolve p A (resolve (~~ q) C B) /\
                (psresproof hyps sos true cl' \/
                 (exists m.
                      m < nc + nb + 1 /\ npresproof (hyps DIFF sos) cl' m))))
      ==> (exists cl'.
               cl' SUBSET resolve p A (resolve q B C) /\
               (psresproof hyps sos true cl' \/
                (exists m.
                     m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [sufficient5] by SUBGOAL_THEN `clause A /\ clause B /\ clause C`
        STRIP_ASSUME_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, hyp5, first2, second2;
      ((forall c. c IN hyps ==> clause c /\ ~tautologous c) /\
       ~tautologous (resolve p A (resolve (~~ q) C B)) /\
       psresproof hyps sos true A /\
       npresproof (hyps DIFF sos) C nc /\
       npresproof (hyps DIFF sos) B nb /\
       p IN A /\
       ~~ p IN resolve (~~ q) C B /\
       ~~ q IN C /\
       ~~ (~~ q) IN B /\
       ~~ p IN C /\
       ~(~~ q = ~~ p) /\
       (forall m.
            m < nc + nb + 1
            ==> (forall c1 c2 p.
                     psresproof hyps sos true c1 /\
                     npresproof (hyps DIFF sos) c2 m /\
                     p IN c1 /\
                     ~~ p IN c2 /\
                     ~tautologous (resolve p c1 c2)
                     ==> (exists cl'.
                              cl' SUBSET resolve p c1 c2 /\
                              (psresproof hyps sos true cl' \/
                               (exists m'.
                                    m' < m /\
                                    npresproof (hyps DIFF sos) cl' m')))))
       ==> (exists cl'.
                cl' SUBSET resolve p A (resolve (~~ q) C B) /\
                (psresproof hyps sos true cl' \/
                 (exists m.
                      m < nc + nb + 1 /\ npresproof (hyps DIFF sos) cl' m))))
      ==> (exists cl'.
               cl' SUBSET resolve p A (resolve q B C) /\
               (psresproof hyps sos true cl' \/
                (exists m.
                     m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [sufficient4] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, hyp5, sufficient5;
    qed by MP_TAC
      (SPECL
         [`hyps:(form->bool)->bool`;
         `sos:(form->bool)->bool`;
         `A:form->bool`;
         `C:form->bool`;
         `B:form->bool`;
         `p:form`;
         `~~q`;
         `nc:num`;
         `nb:num`] SUPPORT_ASYMMETRIC), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, hyp4, hyp5, sufficient4;
  end;
  ~~ p IN B /\ ~(~~ p = q) \/ ~~ p IN C /\ ~(~~ p = ~~ q)
  ==> (exists cl'.
           cl' SUBSET resolve p A (resolve q B C) /\
           (psresproof hyps sos true cl' \/
            (exists m.
                 m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [sufficient2] by STRIP_TAC, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, first, second;
  ~~ p IN resolve q B C
  ==> (exists cl'.
           cl' SUBSET resolve p A (resolve q B C) /\
           (psresproof hyps sos true cl' \/
            (exists m.
                 m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [sufficient] by DISCH_THEN ((o) MP_TAC (REWRITE_RULE [resolve; IN_UNION; IN_DELETE])), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient2;
qed by MP_TAC (ASSUME `~~p IN (resolve q B C)`), part, part2, part3, part4, part5, part6, part7, part8, part9, part10, sufficient;
|miz}));;

let SUPPORT_LEMMA = Miz3_inline.prove
 (`!hyps sos.
        (!c. c IN hyps ==> clause c /\ ~tautologous c)
        ==> !n c1 c2 p.
                psresproof hyps sos T c1 /\
                npresproof (hyps DIFF sos) c2 n /\
                p IN c1 /\ ~~p IN c2 /\
                ~(tautologous(resolve p c1 c2))
                ==> ?cl'. cl' SUBSET (resolve p c1 c2) /\
                          (psresproof hyps sos T cl' \/
                           ?m. m < n /\ npresproof (hyps DIFF sos) cl' m)`,
  ("@binding:Logic/support.ml:346:4:SUPPORT_LEMMA:0", {miz|!hyps sos. ((forall c. c IN hyps ==> clause c /\ ~tautologous c)
==> (forall n c1 c2 p.
         psresproof hyps sos true c1 /\
         npresproof (hyps DIFF sos) c2 n /\
         p IN c1 /\
         ~~ p IN c2 /\
         ~tautologous (resolve p c1 c2)
         ==> (exists cl'.
                  cl' SUBSET resolve p c1 c2 /\
                  (psresproof hyps sos true cl' \/
                   (exists m.
                        m < n /\ npresproof (hyps DIFF sos) cl' m)))))
proof
  let hyps sos be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c /\ ~tautologous c [hyp];
  forall n.
      (forall m.
           m < n
           ==> (forall c1 c2 p.
                    psresproof hyps sos true c1 /\
                    npresproof (hyps DIFF sos) c2 m /\
                    p IN c1 /\
                    ~~ p IN c2 /\
                    ~tautologous (resolve p c1 c2)
                    ==> (exists cl'.
                             cl' SUBSET resolve p c1 c2 /\
                             (psresproof hyps sos true cl' \/
                              (exists m'.
                                   m' < m /\
                                   npresproof (hyps DIFF sos) cl' m')))))
      ==> (forall c1 c2 p.
               psresproof hyps sos true c1 /\
               npresproof (hyps DIFF sos) c2 n /\
               p IN c1 /\
               ~~ p IN c2 /\
               ~tautologous (resolve p c1 c2)
               ==> (exists cl'.
                        cl' SUBSET resolve p c1 c2 /\
                        (psresproof hyps sos true cl' \/
                         (exists m.
                              m < n /\ npresproof (hyps DIFF sos) cl' m)))) [sufficient]
  proof
    let n be num;
    assume forall m.
        m < n
        ==> (forall c1 c2 p.
                 psresproof hyps sos true c1 /\
                 npresproof (hyps DIFF sos) c2 m /\
                 p IN c1 /\
                 ~~ p IN c2 /\
                 ~tautologous (resolve p c1 c2)
                 ==> (exists cl'.
                          cl' SUBSET resolve p c1 c2 /\
                          (psresproof hyps sos true cl' \/
                           (exists m'.
                                m' < m /\ npresproof (hyps DIFF sos) cl' m')))) [hyp2];
    now [sufficient2]
      let p be form;
      let A Z be form->bool;
      thus psresproof hyps sos true A /\
      npresproof (hyps DIFF sos) Z n /\
      p IN A /\
      ~~ p IN Z /\
      ~tautologous (resolve p A Z)
      ==> (exists cl'.
               cl' SUBSET resolve p A Z /\
               (psresproof hyps sos true cl' \/
                (exists m. m < n /\ npresproof (hyps DIFF sos) cl' m)))
      proof
        assume psresproof hyps sos true A /\
        npresproof (hyps DIFF sos) Z n /\
        p IN A /\
        ~~ p IN Z /\
        ~tautologous (resolve p A Z) [hyp3];
        psresproof hyps sos true A [part] by MESON_TAC, hyp3;
        npresproof (hyps DIFF sos) Z n [part2] by MESON_TAC, hyp3;
        p IN A [part3] by MESON_TAC, hyp3;
        ~~ p IN Z [part4] by MESON_TAC, hyp3;
        ~tautologous (resolve p A Z) [part5] by MESON_TAC, hyp3;
        n = 1 /\ Z IN hyps DIFF sos
        ==> (exists cl'.
                 cl' SUBSET resolve p A Z /\
                 (psresproof hyps sos true cl' \/
                  (exists m. m < n /\ npresproof (hyps DIFF sos) cl' m))) [first]
        proof
          now [sufficient5]
            assume forall m.
                m < 1
                ==> (forall c1 c2 p.
                         psresproof hyps sos true c1 /\
                         npresproof (hyps DIFF sos) c2 m /\
                         p IN c1 /\
                         ~~ p IN c2 /\
                         ~tautologous (resolve p c1 c2)
                         ==> (exists cl'.
                                  cl' SUBSET resolve p c1 c2 /\
                                  (psresproof hyps sos true cl' \/
                                   (exists m'.
                                        m' < m /\ npresproof (hyps DIFF sos) cl' m')))) [hyp4];
            assume npresproof (hyps DIFF sos) Z 1 [hyp5];
            assume Z IN hyps DIFF sos [hyp6];
            thus exists cl'.
                cl' SUBSET resolve p A Z /\
                (psresproof hyps sos true cl' \/
                 (exists m. m < 1 /\ npresproof (hyps DIFF sos) cl' m))
            proof
              take resolve p A Z;
              now [sufficient13]
                assume Z IN hyps /\ ~(Z IN sos) [hyp7];
                thus (Z IN hyps /\ ~tautologous Z ==> psresproof hyps sos (Z IN sos) Z)
                ==> psresproof hyps sos false Z by ASM_SIMP_TAC [], hyp, hyp4, part, hyp5, part3, part4, part5, hyp7;
              end;
              (Z IN hyps /\ ~tautologous Z ==> psresproof hyps sos (Z IN sos) Z)
              ==> psresproof hyps sos false Z [sufficient12] by RULE_ASSUM_TAC (REWRITE_RULE [IN_DIFF]), hyp, hyp4, part, hyp5, part3, part4, part5, hyp6, sufficient13;
              (forall c.
                   c IN hyps /\ ~tautologous c ==> psresproof hyps sos (c IN sos) c) /\
              (forall c1 c2 s1 s2 p.
                   psresproof hyps sos s1 c1 /\
                   psresproof hyps sos s2 c2 /\
                   p IN c1 /\
                   ~~ p IN c2 /\
                   (s1 \/ s2) /\
                   ~tautologous (resolve p c1 c2)
                   ==> psresproof hyps sos true (resolve p c1 c2))
              ==> psresproof hyps sos false Z [sufficient11] by DISCH_THEN ((o) ((o) MP_TAC (SPEC `Z:form->bool`)) CONJUNCT1), hyp, hyp4, part, hyp5, part3, part4, part5, hyp6, sufficient12;
              psresproof hyps sos false Z [sufficient10] by MP_TAC
                (SPECL
                   [`hyps:(form->bool)->bool`;
                   `sos:(form->bool)->bool`] psresproof_RULES), hyp, hyp4, part, hyp5, part3, part4, part5, hyp6, sufficient11;
              psresproof hyps sos true A /\
              psresproof hyps sos false Z /\
              p IN A /\
              ~~ p IN Z /\
              (true \/ false) /\
              ~tautologous (resolve p A Z) [sufficient9] by ASM_REWRITE_TAC [], hyp, hyp4, part, hyp5, part3, part4, part5, hyp6, sufficient10;
              exists s1 s2.
                  psresproof hyps sos s1 A /\
                  psresproof hyps sos s2 Z /\
                  p IN A /\
                  ~~ p IN Z /\
                  (s1 \/ s2) /\
                  ~tautologous (resolve p A Z) [sufficient8] by MAP_EVERY EXISTS_TAC [`T`; `F`], hyp, hyp4, part, hyp5, part3, part4, part5, hyp6, sufficient9;
              psresproof hyps sos true (resolve p A Z) [sufficient7] by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL psresproof_RULES)), sufficient8;
              psresproof hyps sos true (resolve p A Z) \/
              (exists m. m < 1 /\ npresproof (hyps DIFF sos) (resolve p A Z) m) [sufficient6] by DISJ1_TAC, hyp, hyp4, part, hyp5, part3, part4, part5, hyp6, sufficient7;
            qed by REWRITE_TAC [SUBSET_REFL], sufficient6;
          end;
        qed by DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC), hyp, hyp2, part, part2, part3, part4, part5, sufficient5;
        (exists p n1 n2 cl1 cl2.
             Z = resolve p cl1 cl2 /\
             n = n1 + n2 + 1 /\
             npresproof (hyps DIFF sos) cl1 n1 /\
             npresproof (hyps DIFF sos) cl2 n2 /\
             p IN cl1 /\
             ~~ p IN cl2)
        ==> (exists cl'.
                 cl' SUBSET resolve p A Z /\
                 (psresproof hyps sos true cl' \/
                  (exists m. m < n /\ npresproof (hyps DIFF sos) cl' m))) [second]
        proof
          now [sufficient15]
            let nb nc be num;
            let B C be form->bool;
            let q be form;
            thus Z = resolve q B C /\
            n = nb + nc + 1 /\
            npresproof (hyps DIFF sos) B nb /\
            npresproof (hyps DIFF sos) C nc /\
            q IN B /\
            ~~ q IN C
            ==> (exists cl'.
                     cl' SUBSET resolve p A Z /\
                     (psresproof hyps sos true cl' \/
                      (exists m. m < n /\ npresproof (hyps DIFF sos) cl' m)))
            proof
              now [sufficient16]
                assume npresproof (hyps DIFF sos) (resolve q B C) n [hyp8];
                assume ~~ p IN resolve q B C [hyp9];
                assume ~tautologous (resolve p A (resolve q B C)) [hyp10];
                thus n = nb + nc + 1 /\
                npresproof (hyps DIFF sos) B nb /\
                npresproof (hyps DIFF sos) C nc /\
                q IN B /\
                ~~ q IN C
                ==> (exists cl'.
                         cl' SUBSET resolve p A (resolve q B C) /\
                         (psresproof hyps sos true cl' \/
                          (exists m. m < n /\ npresproof (hyps DIFF sos) cl' m)))
                proof
                  now [sufficient17]
                    assume forall m.
                        m < nb + nc + 1
                        ==> (forall c1 c2 p.
                                 psresproof hyps sos true c1 /\
                                 npresproof (hyps DIFF sos) c2 m /\
                                 p IN c1 /\
                                 ~~ p IN c2 /\
                                 ~tautologous (resolve p c1 c2)
                                 ==> (exists cl'.
                                          cl' SUBSET resolve p c1 c2 /\
                                          (psresproof hyps sos true cl' \/
                                           (exists m'.
                                                m' < m /\ npresproof (hyps DIFF sos) cl' m')))) [hyp11];
                    assume npresproof (hyps DIFF sos) (resolve q B C) (nb + nc + 1) [hyp12];
                    thus npresproof (hyps DIFF sos) B nb /\
                    npresproof (hyps DIFF sos) C nc /\
                    q IN B /\
                    ~~ q IN C
                    ==> (exists cl'.
                             cl' SUBSET resolve p A (resolve q B C) /\
                             (psresproof hyps sos true cl' \/
                              (exists m.
                                   m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m)))
                    proof
                      assume npresproof (hyps DIFF sos) B nb /\
                      npresproof (hyps DIFF sos) C nc /\
                      q IN B /\
                      ~~ q IN C [hyp13];
                      npresproof (hyps DIFF sos) B nb [part6] by MESON_TAC, hyp13;
                      npresproof (hyps DIFF sos) C nc [part7] by MESON_TAC, hyp13;
                      q IN B [part8] by MESON_TAC, hyp13;
                      ~~ q IN C [part9] by MESON_TAC, hyp13;
                      ((forall c. c IN hyps ==> clause c /\ ~tautologous c) /\
                       ~tautologous (resolve p A (resolve q B C)) /\
                       psresproof hyps sos true A /\
                       npresproof (hyps DIFF sos) B nb /\
                       npresproof (hyps DIFF sos) C nc /\
                       p IN A /\
                       ~~ p IN resolve q B C /\
                       q IN B /\
                       ~~ q IN C /\
                       (forall m.
                            m < nb + nc + 1
                            ==> (forall c1 c2 p.
                                     psresproof hyps sos true c1 /\
                                     npresproof (hyps DIFF sos) c2 m /\
                                     p IN c1 /\
                                     ~~ p IN c2 /\
                                     ~tautologous (resolve p c1 c2)
                                     ==> (exists cl'.
                                              cl' SUBSET resolve p c1 c2 /\
                                              (psresproof hyps sos true cl' \/
                                               (exists m'.
                                                    m' < m /\
                                                    npresproof (hyps DIFF sos) cl' m')))))
                       ==> (exists cl'.
                                cl' SUBSET resolve p A (resolve q B C) /\
                                (psresproof hyps sos true cl' \/
                                 (exists m.
                                      m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))))
                      ==> (exists cl'.
                               cl' SUBSET resolve p A (resolve q B C) /\
                               (psresproof hyps sos true cl' \/
                                (exists m.
                                     m < nb + nc + 1 /\ npresproof (hyps DIFF sos) cl' m))) [sufficient18] by ASM_REWRITE_TAC [], hyp, hyp11, part, hyp12, part3, hyp9, hyp10, part6, part7, part8, part9;
                    qed by MP_TAC
                      (SPECL
                         [`hyps:(form->bool)->bool`;
                         `sos:(form->bool)->bool`;
                         `A:form->bool`;
                         `B:form->bool`;
                         `C:form->bool`;
                         `p:form`;
                         `q:form`;
                         `nb:num`;
                         `nc:num`] SUPPORT_SYMMETRIC), hyp, hyp11, part, hyp12, part3, hyp9, hyp10, part6, part7, part8, part9, sufficient18;
                  end;
                qed by DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC), hyp, hyp2, part, hyp8, part3, hyp9, hyp10, sufficient17;
              end;
            qed by DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC), hyp, hyp2, part, part2, part3, part4, part5, sufficient16;
          end;
          forall p' n1 n2 cl1 cl2.
              Z = resolve p' cl1 cl2 /\
              n = n1 + n2 + 1 /\
              npresproof (hyps DIFF sos) cl1 n1 /\
              npresproof (hyps DIFF sos) cl2 n2 /\
              p' IN cl1 /\
              ~~ p' IN cl2
              ==> (exists cl'.
                       cl' SUBSET resolve p A Z /\
                       (psresproof hyps sos true cl' \/
                        (exists m. m < n /\ npresproof (hyps DIFF sos) cl' m))) [sufficient14] by MAP_EVERY X_GEN_TAC
            [`q:form`;
            `nb:num`;
            `nc:num`;
            `B:form->bool`;
            `C:form->bool`], hyp, hyp2, part, part2, part3, part4, part5, sufficient15;
        qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient14;
        n = 1 /\ Z IN hyps DIFF sos \/
        (exists p n1 n2 cl1 cl2.
             Z = resolve p cl1 cl2 /\
             n = n1 + n2 + 1 /\
             npresproof (hyps DIFF sos) cl1 n1 /\
             npresproof (hyps DIFF sos) cl2 n2 /\
             p IN cl1 /\
             ~~ p IN cl2)
        ==> (exists cl'.
                 cl' SUBSET resolve p A Z /\
                 (psresproof hyps sos true cl' \/
                  (exists m. m < n /\ npresproof (hyps DIFF sos) cl' m))) [sufficient4] by DISCH_THEN (DISJ_CASES_THEN MP_TAC), hyp, hyp2, part, part2, part3, part4, part5, first, second;
        npresproof (hyps DIFF sos) Z n
        ==> (exists cl'.
                 cl' SUBSET resolve p A Z /\
                 (psresproof hyps sos true cl' \/
                  (exists m. m < n /\ npresproof (hyps DIFF sos) cl' m))) [sufficient3] by GEN_REWRITE_TAC LAND_CONV [npresproof_CASES], hyp, hyp2, part, part2, part3, part4, part5, sufficient4;
      qed by MP_TAC (ASSUME `npresproof (hyps DIFF sos) Z n`), hyp, hyp2, part, part2, part3, part4, part5, sufficient3;
    end;
  qed by MAP_EVERY X_GEN_TAC
    [`A:form->bool`; `Z:form->bool`; `p:form`], hyp, hyp2, sufficient2;
qed by MATCH_MP_TAC num_WF, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Old stuff; should be able to recycle it.                                  *)
(* ------------------------------------------------------------------------- *)

let SUPPORT_INDUCT_LEMMA = Miz3_inline.prove
 (`!hyps sos p c1 c2.
        (!c. c IN hyps ==> clause c /\ ~tautologous c) /\
        psresproof hyps sos T c1 /\
        presproof (hyps DIFF sos) c2 /\
        p IN c1 /\ ~~p IN c2 /\ ~(tautologous(resolve p c1 c2))
        ==> ?cl'. cl' SUBSET (resolve p c1 c2) /\
                  (presproof (hyps DIFF sos) cl' \/
                   psresproof hyps sos T cl')`,
  ("@binding:Logic/support.ml:385:4:SUPPORT_INDUCT_LEMMA:0", {miz|!hyps sos p c1 c2.
    (!c. c IN hyps ==> clause c /\ ~tautologous c) /\
    psresproof hyps sos T c1 /\
    presproof (hyps DIFF sos) c2 /\
    p IN c1 /\
    ~~ p IN c2 /\
    ~tautologous (resolve p c1 c2)
    ==> (?cl'.
             cl' SUBSET resolve p c1 c2 /\
             (presproof (hyps DIFF sos) cl' \/
              psresproof hyps sos T cl')) [1]
proof
  !p c1 c2 hyps sos.
      ~tautologous (resolve p c1 c2)
      ==> ~~ p IN c2
      ==> p IN c1
      ==> presproof (hyps DIFF sos) c2
      ==> psresproof hyps sos T c1
      ==> (!c. c IN hyps ==> clause c /\ ~tautologous c)
      ==> (?cl'.
               cl' SUBSET resolve p c1 c2 /\
               (presproof (hyps DIFF sos) cl' \/
                psresproof hyps sos T cl')) [2]
  proof
    let p be form;
    let c1 c2 be form->bool;
    let hyps sos be (form->bool)->bool;
    assume ~tautologous (resolve p c1 c2) [3];
    assume ~~ p IN c2 [4];
    assume p IN c1 [5];
    assume presproof (hyps DIFF sos) c2 [6];
    assume psresproof hyps sos T c1 [7];
    assume !c. c IN hyps ==> clause c /\ ~tautologous c [8];
    !n.
    npresproof (hyps DIFF sos) c2 n
    ==> (!n c1 c2 p.
       psresproof hyps sos T c1 /\
       npresproof (hyps DIFF sos) c2 n /\
       p IN c1 /\
       ~~ p IN c2 /\
       ~tautologous (resolve p c1 c2)
       ==> (?cl'.
                cl' SUBSET resolve p c1 c2 /\
                (psresproof hyps sos T cl' \/
                 (?m. m < n /\ npresproof (hyps DIFF sos) cl' m))))
    ==> (?cl'.
       cl' SUBSET resolve p c1 c2 /\
       (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')) [9]
    proof
      let n be num;
      assume npresproof (hyps DIFF sos) c2 n [10];
      (?cl'.
           cl' SUBSET resolve p c1 c2 /\
           (psresproof hyps sos T cl' \/
            (?m. m < n /\ npresproof (hyps DIFF sos) cl' m)))
      ==> (?cl'.
               cl' SUBSET resolve p c1 c2 /\
               (presproof (hyps DIFF sos) cl' \/
                psresproof hyps sos T cl')) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [NPRESPROOF]),8,7,6,5,4,3,10;
      (psresproof hyps sos T c1 /\
       npresproof (hyps DIFF sos) c2 n /\
       p IN c1 /\
       ~~ p IN c2 /\
       ~tautologous (resolve p c1 c2)
       ==> (?cl'.
                cl' SUBSET resolve p c1 c2 /\
                (psresproof hyps sos T cl' \/
                 (?m. m < n /\ npresproof (hyps DIFF sos) cl' m))))
      ==> (?cl'.
               cl' SUBSET resolve p c1 c2 /\
               (presproof (hyps DIFF sos) cl' \/
                psresproof hyps sos T cl')) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,10,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "n:num";
        parse_term "c1:form->bool";
        parse_term "c2:form->bool";
        parse_term "p:form"]))),8,7,6,5,4,3,10,12;
    (?n. npresproof (hyps DIFF sos) c2 n)
    ==> (!n c1 c2 p.
    psresproof hyps sos T c1 /\
    npresproof (hyps DIFF sos) c2 n /\
    p IN c1 /\
    ~~ p IN c2 /\
    ~tautologous (resolve p c1 c2)
    ==> (?cl'.
            cl' SUBSET resolve p c1 c2 /\
            (psresproof hyps sos T cl' \/
             (?m. m < n /\ npresproof (hyps DIFF sos) cl' m))))
    ==> (?cl'.
    cl' SUBSET resolve p c1 c2 /\
    (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "n:num"))),8,7,6,5,4,3,9;
    (!n c1 c2 p.
    psresproof hyps sos T c1 /\
    npresproof (hyps DIFF sos) c2 n /\
    p IN c1 /\
    ~~ p IN c2 /\
    ~tautologous (resolve p c1 c2)
    ==> (?cl'.
        cl' SUBSET resolve p c1 c2 /\
        (psresproof hyps sos T cl' \/
         (?m. m < n /\ npresproof (hyps DIFF sos) cl' m))))
    ==> (?cl'.
    cl' SUBSET resolve p c1 c2 /\
    (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NPRESPROOF]))),8,7,6,5,4,3,13;
    ((!c. c IN hyps ==> clause c /\ ~tautologous c)
    ==> (!n c1 c2 p.
    psresproof hyps sos T c1 /\
    npresproof (hyps DIFF sos) c2 n /\
    p IN c1 /\
    ~~ p IN c2 /\
    ~tautologous (resolve p c1 c2)
    ==> (?cl'.
             cl' SUBSET resolve p c1 c2 /\
             (psresproof hyps sos T cl' \/
              (?m. m < n /\ npresproof (hyps DIFF sos) cl' m)))))
    ==> (?cl'.
    cl' SUBSET resolve p c1 c2 /\
    (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,5,4,3,14;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "hyps:(form->bool)->bool";
     parse_term "sos:(form->bool)->bool"] SUPPORT_LEMMA)),8,7,6,5,4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUPPORT_INDUCT = Miz3_inline.prove
 (`!hyps sos.
     (!c. c IN hyps ==> clause c /\ ~(tautologous c))
     ==> !cl. presproof hyps cl
              ==> clause cl /\
                  (~(tautologous cl)
                   ==> ?cl'. cl' SUBSET cl /\
                                 (presproof (hyps DIFF sos) cl' \/
                                  psresproof hyps sos T cl'))`,
  ("@binding:Logic/support.ml:403:4:SUPPORT_INDUCT:0", {miz|!hyps sos.
    (!c. c IN hyps ==> clause c /\ ~tautologous c)
    ==> (!cl.
             presproof hyps cl
             ==> clause cl /\
                 (~tautologous cl
                  ==> (?cl'.
                           cl' SUBSET cl /\
                           (presproof (hyps DIFF sos) cl' \/
                            psresproof hyps sos T cl')))) [1]
proof
  let hyps sos be (form->bool)->bool;
  (!c. c IN hyps ==> clause c /\ ~tautologous c)
  ==> (!cl.
           presproof hyps cl
           ==> clause cl /\
               (~tautologous cl
                ==> (?cl'.
                         cl' SUBSET cl /\
                         (presproof (hyps DIFF sos) cl' \/
                          psresproof hyps sos T cl')))) [2]
  proof
    assume !c. c IN hyps ==> clause c /\ ~tautologous c [3];
    !cl.
    cl IN hyps
    ==> clause cl /\
    (~tautologous cl
    ==> (?cl'.
            cl' SUBSET cl /\
            (presproof (hyps DIFF sos) cl' \/
             psresproof hyps sos T cl'))) [4]
    proof
      let cl be form->bool;
      cl IN hyps ==> clause cl [5]
      proof
        assume cl IN hyps [6];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC []),3,6;
      ~tautologous cl
      ==> cl IN hyps
      ==> (?cl'.
               cl' SUBSET cl /\
               (presproof (hyps DIFF sos) cl' \/
                psresproof hyps sos T cl')) [7]
      proof
        assume ~tautologous cl [8];
        assume cl IN hyps [9];
        cl IN sos
        ==> presproof (hyps DIFF sos) cl \/ psresproof hyps sos T cl [10]
        proof
          assume cl IN sos [11];
          (cl IN hyps /\ ~tautologous cl
           ==> psresproof hyps sos (cl IN sos) cl)
          ==> psresproof hyps sos T cl [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),3,9,8,11;
          (!c.
               c IN hyps /\ ~tautologous c
               ==> psresproof hyps sos (c IN sos) c) /\
          (!c1 c2 s1 s2 p.
               psresproof hyps sos s1 c1 /\
               psresproof hyps sos s2 c2 /\
               p IN c1 /\
               ~~ p IN c2 /\
               (s1 \/ s2) /\
               ~tautologous (resolve p c1 c2)
               ==> psresproof hyps sos T (resolve p c1 c2))
          ==> psresproof hyps sos T cl [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "cl:form->bool"))) CONJUNCT1)),3,9,8,11,12;
          psresproof hyps sos T cl [14] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "hyps:(form->bool)->bool";
     parse_term "sos:(form->bool)->bool"] psresproof_RULES)),3,9,8,11,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),3,9,8,11,14;
        ~(cl IN sos)
        ==> presproof (hyps DIFF sos) cl \/ psresproof hyps sos T cl [15]
        proof
          assume ~(cl IN sos) [16];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [presproof_RULES; IN_DIFF]),3,9,8,16;
        presproof (hyps DIFF sos) cl \/ psresproof hyps sos T cl [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "cl:form->bool IN sos")),3,9,8,10,15;
        cl SUBSET cl /\
        (presproof (hyps DIFF sos) cl \/ psresproof hyps sos T cl) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET_REFL]),3,9,8,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "cl:form->bool")),3,9,8,18;
    qed by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),3,5,7;
    !p c1 c2.
    (clause c1 /\
    (~tautologous c1
    ==> (?cl'.
         cl' SUBSET c1 /\
         (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')))) /\
    (clause c2 /\
    (~tautologous c2
    ==> (?cl'.
         cl' SUBSET c2 /\
         (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')))) /\
    p IN c1 /\
    ~~ p IN c2
    ==> clause (resolve p c1 c2) /\
    (~tautologous (resolve p c1 c2)
    ==> (?cl'.
            cl' SUBSET resolve p c1 c2 /\
            (presproof (hyps DIFF sos) cl' \/
             psresproof hyps sos T cl'))) [19]
    proof
      let p be form;
      let c1 c2 be form->bool;
      ~~ p IN c2
      ==> p IN c1
      ==> (~tautologous c2
           ==> (?cl'.
                    cl' SUBSET c2 /\
                    (presproof (hyps DIFF sos) cl' \/
                     psresproof hyps sos T cl')))
      ==> clause c2
      ==> (~tautologous c1
           ==> (?cl'.
                    cl' SUBSET c1 /\
                    (presproof (hyps DIFF sos) cl' \/
                     psresproof hyps sos T cl')))
      ==> clause c1
      ==> clause (resolve p c1 c2) /\
          (~tautologous (resolve p c1 c2)
           ==> (?cl'.
                    cl' SUBSET resolve p c1 c2 /\
                    (presproof (hyps DIFF sos) cl' \/
                     psresproof hyps sos T cl'))) [20]
      proof
        assume ~~ p IN c2 [21];
        assume p IN c1 [22];
        assume ~tautologous c2
               ==> (?cl'.
                        cl' SUBSET c2 /\
                        (presproof (hyps DIFF sos) cl' \/
                         psresproof hyps sos T cl')) [23];
        assume clause c2 [24];
        assume ~tautologous c1
               ==> (?cl'.
                        cl' SUBSET c1 /\
                        (presproof (hyps DIFF sos) cl' \/
                         psresproof hyps sos T cl')) [25];
        assume clause c1 [26];
        ~tautologous (resolve p c1 c2)
        ==> (?cl'.
                 cl' SUBSET resolve p c1 c2 /\
                 (presproof (hyps DIFF sos) cl' \/
                  psresproof hyps sos T cl')) [27]
        proof
          assume ~tautologous (resolve p c1 c2) [28];
          tautologous c1
          ==> (?cl'.
                   cl' SUBSET resolve p c1 c2 /\
                   (presproof (hyps DIFF sos) cl' \/
                    psresproof hyps sos T cl')) [29]
          proof
            assume tautologous c1 [30];
            ~tautologous c2 [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_TAUT_L; SUBSET_TAUT]),3,26,25,24,23,22,21,28,30;
            ~tautologous c2
            ==> (?cl'.
                     cl' SUBSET resolve p c1 c2 /\
                     (presproof (hyps DIFF sos) cl' \/
                      psresproof hyps sos T cl')) [32]
            proof
              assume ~tautologous c2 [33];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_TAUT_L; SUBSET_TRANS; SUBSET_UNION]),3,26,25,24,23,22,21,28,30,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(tautologous c2)") ASSUME_TAC),3,26,25,24,23,22,21,28,30,31,32;
          ~tautologous c1
          ==> (?cl'.
                   cl' SUBSET resolve p c1 c2 /\
                   (presproof (hyps DIFF sos) cl' \/
                    psresproof hyps sos T cl')) [34]
          proof
            assume ~tautologous c1 [35];
            tautologous c2
            ==> (?cl'.
                     cl' SUBSET resolve p c1 c2 /\
                     (presproof (hyps DIFF sos) cl' \/
                      psresproof hyps sos T cl')) [36]
            proof
              assume tautologous c2 [37];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_TAUT_R; clause; SUBSET_TRANS; SUBSET_UNION]),3,26,25,24,23,22,21,28,35,37;
            ~tautologous c2
            ==> (?cl'.
                     cl' SUBSET resolve p c1 c2 /\
                     (presproof (hyps DIFF sos) cl' \/
                      psresproof hyps sos T cl')) [38]
            proof
              assume ~tautologous c2 [39];
              !c1'.
                  presproof (hyps DIFF sos) c1' \/
                  psresproof hyps sos T c1'
                  ==> c1' SUBSET c1
                  ==> (?cl'.
                           cl' SUBSET c2 /\
                           (presproof (hyps DIFF sos) cl' \/
                            psresproof hyps sos T cl'))
                  ==> (?cl'.
                           cl' SUBSET resolve p c1 c2 /\
                           (presproof (hyps DIFF sos) cl' \/
                            psresproof hyps sos T cl')) [40]
              proof
                let c1' be form->bool;
                assume presproof (hyps DIFF sos) c1' \/
                       psresproof hyps sos T c1' [41];
                assume c1' SUBSET c1 [42];
                !c2'.
                    presproof (hyps DIFF sos) c2' \/
                    psresproof hyps sos T c2'
                    ==> c2' SUBSET c2
                    ==> (?cl'.
                             cl' SUBSET resolve p c1 c2 /\
                             (presproof (hyps DIFF sos) cl' \/
                              psresproof hyps sos T cl')) [43]
                proof
                  let c2' be form->bool;
                  assume presproof (hyps DIFF sos) c2' \/
                         psresproof hyps sos T c2' [44];
                  assume c2' SUBSET c2 [45];
                  p IN c1'
                  ==> (?cl'.
                           cl' SUBSET resolve p c1 c2 /\
                           (presproof (hyps DIFF sos) cl' \/
                            psresproof hyps sos T cl')) [46]
                  proof
                    assume p IN c1' [47];
                    ~~ p IN c2'
                    ==> (?cl'.
                             cl' SUBSET resolve p c1 c2 /\
                             (presproof (hyps DIFF sos) cl' \/
                              psresproof hyps sos T cl')) [48]
                    proof
                      assume ~~ p IN c2' [49];
                      presproof (hyps DIFF sos) c1'
                      ==> (?cl'.
                               cl' SUBSET resolve p c1 c2 /\
                               (presproof (hyps DIFF sos) cl' \/
                                psresproof hyps sos T cl')) [50]
                      proof
                        assume presproof (hyps DIFF sos) c1' [51];
                        presproof (hyps DIFF sos) c2'
                        ==> (?cl'.
                                 cl' SUBSET resolve p c1 c2 /\
                                 (presproof (hyps DIFF sos) cl' \/
                                  psresproof hyps sos T cl')) [52]
                        proof
                          assume presproof (hyps DIFF sos) c2' [53];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [presproof_RULES; RESOLVE_MONO]),3,26,24,22,21,28,35,39,42,45,47,49,51,53;
                        psresproof hyps sos T c2'
                        ==> (?cl'.
                                 cl' SUBSET resolve p c1 c2 /\
                                 (presproof (hyps DIFF sos) cl' \/
                                  psresproof hyps sos T cl')) [54]
                        proof
                          assume psresproof hyps sos T c2' [55];
                          ~~ (~~ p) IN c1' /\
                          ~tautologous (resolve (~~ p) c2' c1') [56]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [NEGATE_NEGATE; SUBSET_TAUT; RESOLVE_MONO; clause; SUBSET; RESOLVE_SYM]),3,26,24,22,21,28,35,39,42,45,47,49,51,55;
                          (?cl'.
                               cl' SUBSET resolve (~~ p) c2' c1' /\
                               (presproof (hyps DIFF sos) cl' \/
                                psresproof hyps sos T cl'))
                          ==> (?cl'.
                                   cl' SUBSET resolve p c1 c2 /\
                                   (presproof (hyps DIFF sos) cl' \/
                                    psresproof hyps sos T cl')) [57]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [RESOLVE_MONO; SUBSET_TRANS; SUBSET_TAUT; clause; SUBSET; RESOLVE_SYM]),3,26,24,22,21,28,35,39,42,45,47,49,51,55;
                          (~~ (~~ p) IN c1' /\
                           ~tautologous (resolve (~~ p) c2' c1')
                           ==> (?cl'.
                                    cl' SUBSET resolve (~~ p) c2' c1' /\
                                    (presproof (hyps DIFF sos) cl' \/
                                     psresproof hyps sos T cl')))
                          ==> (?cl'.
                                   cl' SUBSET resolve p c1 c2 /\
                                   (presproof (hyps DIFF sos) cl' \/
                                    psresproof hyps sos T cl')) [58]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,26,24,22,21,28,35,39,42,45,47,49,51,55,56,57;
                          ((!c.
                                c IN hyps
                                ==> clause c /\ ~tautologous c) /\
                           psresproof hyps sos T c2' /\
                           presproof (hyps DIFF sos) c1' /\
                           ~~ p IN c2' /\
                           ~~ (~~ p) IN c1' /\
                           ~tautologous (resolve (~~ p) c2' c1')
                           ==> (?cl'.
                                    cl' SUBSET resolve (~~ p) c2' c1' /\
                                    (presproof (hyps DIFF sos) cl' \/
                                     psresproof hyps sos T cl')))
                          ==> (?cl'.
                                   cl' SUBSET resolve p c1 c2 /\
                                   (presproof (hyps DIFF sos) cl' \/
                                    psresproof hyps sos T cl')) [59]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,26,24,22,21,28,35,39,42,45,47,49,51,55,58;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "hyps:(form->bool)->bool";
     parse_term "sos:(form->bool)->bool";
     parse_term "~~p";
     parse_term "c2':form->bool";
     parse_term "c1':form->bool"] SUPPORT_INDUCT_LEMMA)),3,26,24,22,21,28,35,39,42,45,47,49,51,55,59;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),3,26,24,22,21,28,35,39,42,45,44,47,49,51,52,54;
                      psresproof hyps sos T c1'
                      ==> (?cl'.
                               cl' SUBSET resolve p c1 c2 /\
                               (presproof (hyps DIFF sos) cl' \/
                                psresproof hyps sos T cl')) [60]
                      proof
                        assume psresproof hyps sos T c1' [61];
                        presproof (hyps DIFF sos) c2'
                        ==> (?cl'.
                                 cl' SUBSET resolve p c1 c2 /\
                                 (presproof (hyps DIFF sos) cl' \/
                                  psresproof hyps sos T cl')) [62]
                        proof
                          assume presproof (hyps DIFF sos) c2' [63];
                          (~tautologous (resolve p c1' c2')
                           ==> (?cl'.
                                    cl' SUBSET resolve p c1' c2' /\
                                    (presproof (hyps DIFF sos) cl' \/
                                     psresproof hyps sos T cl')))
                          ==> (?cl'.
                                   cl' SUBSET resolve p c1 c2 /\
                                   (presproof (hyps DIFF sos) cl' \/
                                    psresproof hyps sos T cl')) [64]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_MONO; SUBSET_TRANS; SUBSET_TAUT]),3,26,24,22,21,28,35,39,42,45,47,49,61,63;
                          ((!c.
                                c IN hyps
                                ==> clause c /\ ~tautologous c) /\
                           psresproof hyps sos T c1' /\
                           presproof (hyps DIFF sos) c2' /\
                           p IN c1' /\
                           ~~ p IN c2' /\
                           ~tautologous (resolve p c1' c2')
                           ==> (?cl'.
                                    cl' SUBSET resolve p c1' c2' /\
                                    (presproof (hyps DIFF sos) cl' \/
                                     psresproof hyps sos T cl')))
                          ==> (?cl'.
                                   cl' SUBSET resolve p c1 c2 /\
                                   (presproof (hyps DIFF sos) cl' \/
                                    psresproof hyps sos T cl')) [65]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,26,24,22,21,28,35,39,42,45,47,49,61,63,64;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "hyps:(form->bool)->bool";
     parse_term "sos:(form->bool)->bool";
     parse_term "p:form";
     parse_term "c1':form->bool";
     parse_term "c2':form->bool"] SUPPORT_INDUCT_LEMMA)),3,26,24,22,21,28,35,39,42,45,47,49,61,63,65;
                        psresproof hyps sos T c2'
                        ==> (?cl'.
                                 cl' SUBSET resolve p c1 c2 /\
                                 (presproof (hyps DIFF sos) cl' \/
                                  psresproof hyps sos T cl')) [66]
                        proof
                          assume psresproof hyps sos T c2' [67];
                          ~tautologous (resolve p c1' c2') [68]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_TAUT; RESOLVE_MONO]),3,26,24,22,21,28,35,39,42,45,47,49,61,67;
                          psresproof hyps sos T c1' /\
                          psresproof hyps sos T c2' /\
                          p IN c1' /\
                          ~~ p IN c2' /\
                          (T \/ T) /\
                          ~tautologous (resolve p c1' c2') [69]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,26,24,22,21,28,35,39,42,45,47,49,61,67,68;
                          ?s1 s2.
                              psresproof hyps sos s1 c1' /\
                              psresproof hyps sos s2 c2' /\
                              p IN c1' /\
                              ~~ p IN c2' /\
                              (s1 \/ s2) /\
                              ~tautologous (resolve p c1' c2') [70]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "T"))),3,26,24,22,21,28,35,39,42,45,47,49,61,67,69;
                          psresproof hyps sos T (resolve p c1' c2') [71]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL psresproof_RULES))),3,26,24,22,21,28,35,39,42,45,47,49,61,67,70;
                          presproof (hyps DIFF sos) (resolve p c1' c2') \/
                          psresproof hyps sos T (resolve p c1' c2') [72]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),3,26,24,22,21,28,35,39,42,45,47,49,61,67,71;
                          resolve p c1' c2' SUBSET resolve p c1 c2 /\
                          (presproof (hyps DIFF sos)
                           (resolve p c1' c2') \/
                           psresproof hyps sos T (resolve p c1' c2')) [73]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RESOLVE_MONO]),3,26,24,22,21,28,35,39,42,45,47,49,61,67,72;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "resolve p c1' c2'")),3,26,24,22,21,28,35,39,42,45,47,49,61,67,73;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),3,26,24,22,21,28,35,39,42,45,44,47,49,61,62,66;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (UNDISCH_THEN
  (parse_term "presproof (hyps DIFF sos) c1' \\/ psresproof hyps sos T c1'")
  DISJ_CASES_TAC),3,26,24,22,21,28,35,39,42,41,45,44,47,49,50,60;
                    ~(~~ p IN c2')
                    ==> (?cl'.
                             cl' SUBSET resolve p c1 c2 /\
                             (presproof (hyps DIFF sos) cl' \/
                              psresproof hyps sos T cl')) [74]
                    proof
                      assume ~(~~ p IN c2') [75];
                      !x.
                          x IN c2'
                          ==> x IN c1 /\ ~(x = p) \/
                              x IN c2 /\ ~(x = ~~ p) [76]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),3,26,24,22,21,28,35,39,42,41,45,44,47,75;
                      c2' SUBSET resolve p c1 c2 [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; resolve; IN_UNION; IN_DELETE]),3,26,24,22,21,28,35,39,42,41,45,44,47,75,76;
                      c2' SUBSET resolve p c1 c2 /\
                      (presproof (hyps DIFF sos) c2' \/
                       psresproof hyps sos T c2') [78]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,26,24,22,21,28,35,39,42,41,45,44,47,75,77;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c2':form->bool")),3,26,24,22,21,28,35,39,42,41,45,44,47,75,78;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "~~p IN c2'")),3,26,24,22,21,28,35,39,42,41,45,44,47,48,74;
                  ~(p IN c1')
                  ==> (?cl'.
                           cl' SUBSET resolve p c1 c2 /\
                           (presproof (hyps DIFF sos) cl' \/
                            psresproof hyps sos T cl')) [79]
                  proof
                    assume ~(p IN c1') [80];
                    !x.
                        x IN c1'
                        ==> x IN c1 /\ ~(x = p) \/
                            x IN c2 /\ ~(x = ~~ p) [81]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),3,26,24,22,21,28,35,39,42,41,45,44,80;
                    c1' SUBSET resolve p c1 c2 [82]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; resolve; IN_UNION; IN_DELETE]),3,26,24,22,21,28,35,39,42,41,45,44,80,81;
                    c1' SUBSET resolve p c1 c2 /\
                    (presproof (hyps DIFF sos) c1' \/
                     psresproof hyps sos T c1') [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,26,24,22,21,28,35,39,42,41,45,44,80,82;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c1':form->bool")),3,26,24,22,21,28,35,39,42,41,45,44,80,83;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form IN c1'")),3,26,24,22,21,28,35,39,42,41,45,44,46,79;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "c2':form->bool")
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),3,26,24,22,21,28,35,39,42,41,43;
              (?cl'.
                   cl' SUBSET c1 /\
                   (presproof (hyps DIFF sos) cl' \/
                    psresproof hyps sos T cl'))
              ==> (?cl'.
                       cl' SUBSET c2 /\
                       (presproof (hyps DIFF sos) cl' \/
                        psresproof hyps sos T cl'))
              ==> (?cl'.
                       cl' SUBSET resolve p c1 c2 /\
                       (presproof (hyps DIFF sos) cl' \/
                        psresproof hyps sos T cl')) [84] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "c1':form->bool")
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),3,26,24,22,21,28,35,39,40;
              (?cl'.
                   cl' SUBSET c2 /\
                   (presproof (hyps DIFF sos) cl' \/
                    psresproof hyps sos T cl'))
              ==> (?cl'.
                       cl' SUBSET resolve p c1 c2 /\
                       (presproof (hyps DIFF sos) cl' \/
                        psresproof hyps sos T cl')) [85]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "~(tautologous c1)"))))),3,26,25,24,22,21,28,35,39,84;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "~(tautologous c2)"))))),3,26,25,24,23,22,21,28,35,39,85;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "tautologous c2")),3,26,25,24,23,22,21,28,35,36,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "tautologous c1")),3,26,25,24,23,22,21,28,29,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RESOLVE_CLAUSE]),3,26,25,24,23,22,21,27;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),3,20;
    !p cl1 cl2.
    (clause cl1 /\
    (~tautologous cl1
    ==> (?cl'.
         cl' SUBSET cl1 /\
         (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')))) /\
    (clause cl2 /\
    (~tautologous cl2
    ==> (?cl'.
         cl' SUBSET cl2 /\
         (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')))) /\
    p IN cl1 /\
    ~~ p IN cl2
    ==> clause (resolve p cl1 cl2) /\
    (~tautologous (resolve p cl1 cl2)
    ==> (?cl'.
            cl' SUBSET resolve p cl1 cl2 /\
            (presproof (hyps DIFF sos) cl' \/
             psresproof hyps sos T cl'))) [86] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:form";
  parse_term "c1:form->bool";
  parse_term "c2:form->bool"]),3,19;
    (!cl.
    cl IN hyps
    ==> clause cl /\
    (~tautologous cl
    ==> (?cl'.
             cl' SUBSET cl /\
             (presproof (hyps DIFF sos) cl' \/
              psresproof hyps sos T cl')))) /\
    (!p cl1 cl2.
    (clause cl1 /\
    (~tautologous cl1
    ==> (?cl'.
          cl' SUBSET cl1 /\
          (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')))) /\
    (clause cl2 /\
    (~tautologous cl2
    ==> (?cl'.
          cl' SUBSET cl2 /\
          (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')))) /\
    p IN cl1 /\
    ~~ p IN cl2
    ==> clause (resolve p cl1 cl2) /\
    (~tautologous (resolve p cl1 cl2)
    ==> (?cl'.
             cl' SUBSET resolve p cl1 cl2 /\
             (presproof (hyps DIFF sos) cl' \/
              psresproof hyps sos T cl')))) [87]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,4,86;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC presproof_INDUCT),3,87;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let SUPPORT = Miz3_inline.prove
 (`!sos hyps cl.
     (!c. c IN hyps ==> clause c /\ ~(tautologous c)) /\
     presproof hyps cl /\ ~(tautologous cl)
     ==> ?cl'. cl' SUBSET cl /\
               (presproof (hyps DIFF sos) cl' \/ psresproof hyps sos T cl')`,
  ("@binding:Logic/support.ml:472:4:SUPPORT:0", {miz|forall sos hyps cl.
    (forall c. c IN hyps ==> clause c /\ ~tautologous c) /\
    presproof hyps cl /\
    ~tautologous cl
    ==> (exists cl'.
             cl' SUBSET cl /\
             (presproof (hyps DIFF sos) cl' \/
              psresproof hyps sos true cl'))
proof
  let sos hyps be (form->bool)->bool;
  let cl be form->bool;
  assume (forall c. c IN hyps ==> clause c /\ ~tautologous c) /\
  presproof hyps cl /\
  ~tautologous cl [hyp];
  ((forall c. c IN hyps ==> clause c /\ ~tautologous c)
   ==> (forall cl.
            presproof hyps cl
            ==> clause cl /\
                (~tautologous cl
                 ==> (exists cl'.
                          cl' SUBSET cl /\
                          (presproof (hyps DIFF sos) cl' \/
                           psresproof hyps sos true cl')))))
  ==> (exists cl'.
           cl' SUBSET cl /\
           (presproof (hyps DIFF sos) cl' \/
            psresproof hyps sos true cl')) [sufficient] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp;
qed by MP_TAC
  (SPECL
     [`hyps:(form->bool)->bool`;
     `sos:(form->bool)->bool`] SUPPORT_INDUCT), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Slightly different formulation of the propositional case.                 *)
(* ------------------------------------------------------------------------- *)

let spresproof_RULES,spresproof_INDUCT,spresproof_CASES =
  new_inductive_definition
   `(!c. c IN hyps /\ c IN sos /\ ~(tautologous c)
         ==> spresproof hyps sos c) /\
    (!c1 c2 p.
             spresproof hyps sos c1 /\
             (spresproof hyps sos c2 \/ c2 IN hyps) /\
             p IN c1 /\ ~~p IN c2 /\
             ~(tautologous(resolve p c1 c2))
             ==> spresproof hyps sos (resolve p c1 c2))`;;

(* ------------------------------------------------------------------------- *)
(* Relation to previous version.                                             *)
(* ------------------------------------------------------------------------- *)

let SPRESPROOF_PSRESPROOF = Miz3_inline.prove
 (`!hyps sos. (!c. c IN hyps ==> clause c /\ ~(tautologous c))
              ==> !cl. spresproof hyps sos cl = psresproof hyps sos T cl`,
  ("@binding:Logic/support.ml:502:4:SPRESPROOF_PSRESPROOF:0", {miz|!hyps sos.
    (!c. c IN hyps ==> clause c /\ ~tautologous c)
    ==> (!cl. spresproof hyps sos cl = psresproof hyps sos T cl) [1]
proof
  let hyps be (form->bool)->bool;
  !sos.
      (!c. c IN hyps ==> clause c /\ ~tautologous c)
      ==> (!cl. spresproof hyps sos cl = psresproof hyps sos T cl) [2]
  proof
    let sos be (form->bool)->bool;
    (!c. c IN hyps ==> clause c /\ ~tautologous c)
    ==> (!cl. spresproof hyps sos cl = psresproof hyps sos T cl) [3]
    proof
      assume !c. c IN hyps ==> clause c /\ ~tautologous c [4];
      !c.
          ~tautologous c
          ==> c IN sos
          ==> c IN hyps
          ==> psresproof hyps sos T c [5]
      proof
        let c be form->bool;
        assume ~tautologous c [6];
        assume c IN sos [7];
        assume c IN hyps [8];
        (c IN hyps /\ ~tautologous c
         ==> psresproof hyps sos (c IN sos) c)
        ==> psresproof hyps sos T c [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,8,7,6;
        (!c.
             c IN hyps /\ ~tautologous c
             ==> psresproof hyps sos (c IN sos) c) /\
        (!c1 c2 s1 s2 p.
             psresproof hyps sos s1 c1 /\
             psresproof hyps sos s2 c2 /\
             p IN c1 /\
             ~~ p IN c2 /\
             (s1 \/ s2) /\
             ~tautologous (resolve p c1 c2)
             ==> psresproof hyps sos T (resolve p c1 c2))
        ==> psresproof hyps sos T c [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "c:form->bool"))) CONJUNCT1)),4,8,7,6,9;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "hyps:(form->bool)->bool";
     parse_term "sos:(form->bool)->bool"] psresproof_RULES)),4,8,7,6,10;
      !c.
          c IN hyps /\ c IN sos /\ ~tautologous c
          ==> psresproof hyps sos T c [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
      !p c1 c2.
          ~tautologous (resolve p c1 c2)
          ==> ~~ p IN c2
          ==> p IN c1
          ==> psresproof hyps sos T c2
          ==> psresproof hyps sos T c1
          ==> psresproof hyps sos T (resolve p c1 c2) [12]
      proof
        let p be form;
        let c1 c2 be form->bool;
        assume ~tautologous (resolve p c1 c2) [13];
        assume ~~ p IN c2 [14];
        assume p IN c1 [15];
        assume psresproof hyps sos T c2 [16];
        assume psresproof hyps sos T c1 [17];
        psresproof hyps sos T c1 /\
        psresproof hyps sos T c2 /\
        p IN c1 /\
        ~~ p IN c2 /\
        (T \/ T) /\
        ~tautologous (resolve p c1 c2) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,17,16,15,14,13;
        ?s1 s2.
            psresproof hyps sos s1 c1 /\
            psresproof hyps sos s2 c2 /\
            p IN c1 /\
            ~~ p IN c2 /\
            (s1 \/ s2) /\
            ~tautologous (resolve p c1 c2) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "T"))),4,17,16,15,14,13,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL psresproof_RULES))),4,17,16,15,14,13,19;
      !p c1 c2.
          ~tautologous (resolve p c1 c2)
          ==> ~~ p IN c2
          ==> p IN c1
          ==> c2 IN hyps
          ==> psresproof hyps sos T c1
          ==> psresproof hyps sos T (resolve p c1 c2) [20]
      proof
        let p be form;
        let c1 c2 be form->bool;
        assume ~tautologous (resolve p c1 c2) [21];
        assume ~~ p IN c2 [22];
        assume p IN c1 [23];
        assume c2 IN hyps [24];
        assume psresproof hyps sos T c1 [25];
        psresproof hyps sos T c1 /\
        psresproof hyps sos (c2 IN sos) c2 /\
        p IN c1 /\
        ~~ p IN c2 /\
        (T \/ c2 IN sos) /\
        ~tautologous (resolve p c1 c2) [26]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [psresproof_RULES]),4,25,24,23,22,21;
        ?s1 s2.
            psresproof hyps sos s1 c1 /\
            psresproof hyps sos s2 c2 /\
            p IN c1 /\
            ~~ p IN c2 /\
            (s1 \/ s2) /\
            ~tautologous (resolve p c1 c2) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "T"; parse_term "c2:form->bool IN sos"]),4,25,24,23,22,21,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL psresproof_RULES))),4,25,24,23,22,21,27;
      !c1 c2 p.
          psresproof hyps sos T c1 /\
          (psresproof hyps sos T c2 \/ c2 IN hyps) /\
          p IN c1 /\
          ~~ p IN c2 /\
          ~tautologous (resolve p c1 c2)
          ==> psresproof hyps sos T (resolve p c1 c2) [28]
        by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),4,12,20;
      (!c.
           c IN hyps /\ c IN sos /\ ~tautologous c
           ==> psresproof hyps sos T c) /\
      (!c1 c2 p.
           psresproof hyps sos T c1 /\
           (psresproof hyps sos T c2 \/ c2 IN hyps) /\
           p IN c1 /\
           ~~ p IN c2 /\
           ~tautologous (resolve p c1 c2)
           ==> psresproof hyps sos T (resolve p c1 c2)) [29]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,11,28;
      !cl. spresproof hyps sos cl ==> psresproof hyps sos T cl [30]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC spresproof_INDUCT),4,29;
      !c.
          ~tautologous c
          ==> c IN hyps
          ==> (if c IN sos
               then spresproof hyps sos c
               else c IN hyps /\ ~(c IN sos) /\ ~tautologous c) [31]
      proof
        let c be form->bool;
        assume ~tautologous c [32];
        assume c IN hyps [33];
        c IN sos ==> spresproof hyps sos c [34]
        proof
          assume c IN sos [35];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [spresproof_RULES]),4,33,32,35;
        ~(c IN sos) ==> c IN hyps /\ ~F /\ ~tautologous c [36]
        proof
          assume ~(c IN sos) [37];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [spresproof_RULES]),4,33,32,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,33,32,34,36;
      !c.
          c IN hyps /\ ~tautologous c
          ==> (if c IN sos
               then spresproof hyps sos c
               else c IN hyps /\ ~(c IN sos) /\ ~tautologous c) [38]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,31;
      !s1 s2 p c1 c2.
          (if s1
           then spresproof hyps sos c1
           else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
          (if s2
           then spresproof hyps sos c2
           else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
          p IN c1 /\
          ~~ p IN c2 /\
          (s1 \/ s2) /\
          ~tautologous (resolve p c1 c2)
          ==> (if T
               then spresproof hyps sos (resolve p c1 c2)
               else resolve p c1 c2 IN hyps /\
                    ~(resolve p c1 c2 IN sos) /\
                    ~tautologous (resolve p c1 c2)) [39]
      proof
        let s1 s2 be bool;
        let p be form;
        let c1 c2 be form->bool;
        ~tautologous (resolve p c1 c2)
        ==> s1 \/ s2
        ==> ~~ p IN c2
        ==> p IN c1
        ==> (if s2
             then spresproof hyps sos c2
             else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2)
        ==> (if s1
             then spresproof hyps sos c1
             else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1)
        ==> (if T
             then spresproof hyps sos (resolve p c1 c2)
             else resolve p c1 c2 IN hyps /\
                  ~(resolve p c1 c2 IN sos) /\
                  ~tautologous (resolve p c1 c2)) [40]
        proof
          assume ~tautologous (resolve p c1 c2) [41];
          assume s1 \/ s2 [42];
          assume ~~ p IN c2 [43];
          assume p IN c1 [44];
          assume if s2
                  then spresproof hyps sos c2
                  else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2 [45];
          assume if s1
                  then spresproof hyps sos c1
                  else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1 [46];
          ~tautologous (resolve p c1 c2) /\
          ~~ p IN c2 /\
          p IN c1 /\
          spresproof hyps sos c2 /\
          spresproof hyps sos c1 /\
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> spresproof hyps sos (resolve p c1 c2) [47]
            from MESON_TAC [spresproof_RULES];
          ~tautologous (resolve p c1 c2) /\
          (T \/ T) /\
          ~~ p IN c2 /\
          p IN c1 /\
          (if T
           then spresproof hyps sos c2
           else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
          (if T
           then spresproof hyps sos c1
           else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> spresproof hyps sos (resolve p c1 c2) [48]
            by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC []),47;
          ~tautologous (resolve p c1 c2) /\
          ~~ p IN c2 /\
          p IN c1 /\
          (c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
          spresproof hyps sos c1 /\
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> spresproof hyps sos (resolve p c1 c2) [49]
            from MESON_TAC [spresproof_RULES; IN_DIFF];
          ~tautologous (resolve p c1 c2) /\
          (T \/ F) /\
          ~~ p IN c2 /\
          p IN c1 /\
          (if F
           then spresproof hyps sos c2
           else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
          (if T
           then spresproof hyps sos c1
           else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> spresproof hyps sos (resolve p c1 c2) [50]
            by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC []),49;
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> ~tautologous c1
          ==> ~(c1 IN sos)
          ==> c1 IN hyps
          ==> spresproof hyps sos c2
          ==> p IN c1
          ==> ~~ p IN c2
          ==> ~tautologous (resolve p c1 c2)
          ==> spresproof hyps sos (resolve p c1 c2) [51]
          proof
            assume !c. c IN hyps ==> clause c /\ ~tautologous c [52];
            assume ~tautologous c1 [53];
            assume ~(c1 IN sos) [54];
            assume c1 IN hyps [55];
            assume spresproof hyps sos c2 [56];
            assume p IN c1 [57];
            assume ~~ p IN c2 [58];
            assume ~tautologous (resolve p c1 c2) [59];
            resolve p c1 c2 = resolve (~~ p) c2 c1 [60]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RESOLVE_SYM; clause]),59,58,57,56,55,54,53,52;
            (!c. c IN hyps ==> clause c /\ ~tautologous c)
            ==> ~tautologous c1
            ==> ~(c1 IN sos)
            ==> c1 IN hyps
            ==> spresproof hyps sos c2
            ==> p IN c1
            ==> ~~ p IN c2
            ==> ~tautologous (resolve (~~ p) c2 c1)
            ==> spresproof hyps sos (resolve (~~ p) c2 c1) [61]
            proof
              assume !c. c IN hyps ==> clause c /\ ~tautologous c [62];
              assume ~tautologous c1 [63];
              assume ~(c1 IN sos) [64];
              assume c1 IN hyps [65];
              assume spresproof hyps sos c2 [66];
              assume p IN c1 [67];
              assume ~~ p IN c2 [68];
              assume ~tautologous (resolve (~~ p) c2 c1) [69];
              ~~ (~~ p) IN c1 [70]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEGATE_NEGATE; clause]),69,68,67,66,65,64,63,62;
              spresproof hyps sos c2 /\
              (spresproof hyps sos c1 \/ c1 IN hyps) /\
              ~~ p IN c2 /\
              ~~ (~~ p) IN c1 /\
              ~tautologous (resolve (~~ p) c2 c1) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DIFF]),69,68,67,66,65,64,63,62,70;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL spresproof_RULES))),69,68,67,66,65,64,63,62,71;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "resolve p c1 c2 = resolve (~~p) c2 c1")
  SUBST_ALL_TAC),59,58,57,56,55,54,53,52,60,61;
          ~tautologous (resolve p c1 c2) /\
          ~~ p IN c2 /\
          p IN c1 /\
          spresproof hyps sos c2 /\
          (c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> spresproof hyps sos (resolve p c1 c2) [72]
            by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),51;
          ~tautologous (resolve p c1 c2) /\
          (F \/ T) /\
          ~~ p IN c2 /\
          p IN c1 /\
          (if T
           then spresproof hyps sos c2
           else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
          (if F
           then spresproof hyps sos c1
           else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> spresproof hyps sos (resolve p c1 c2) [73]
            by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC []),72;
          ~tautologous (resolve p c1 c2) /\
          (F \/ F) /\
          ~~ p IN c2 /\
          p IN c1 /\
          (if F
           then spresproof hyps sos c2
           else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
          (if F
           then spresproof hyps sos c1
           else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> spresproof hyps sos (resolve p c1 c2) [74]
            from ASM_REWRITE_TAC [];
          ~tautologous (resolve p c1 c2) /\
          (s1 \/ s2) /\
          ~~ p IN c2 /\
          p IN c1 /\
          (if s2
           then spresproof hyps sos c2
           else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
          (if s1
           then spresproof hyps sos c1
           else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
          (!c. c IN hyps ==> clause c /\ ~tautologous c)
          ==> spresproof hyps sos (resolve p c1 c2) [75]
            by MIZ3_HOL_BRANCHES [] 4 (MAP_EVERY BOOL_CASES_TAC [parse_term "s1:bool"; parse_term "s2:bool"]),48,50,73,74;
          spresproof hyps sos (resolve p c1 c2) [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,46,45,44,43,42,41,75;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,46,45,44,43,42,41,76;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),4,40;
      !c1 c2 s1 s2 p.
          (if s1
           then spresproof hyps sos c1
           else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
          (if s2
           then spresproof hyps sos c2
           else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
          p IN c1 /\
          ~~ p IN c2 /\
          (s1 \/ s2) /\
          ~tautologous (resolve p c1 c2)
          ==> (if T
               then spresproof hyps sos (resolve p c1 c2)
               else resolve p c1 c2 IN hyps /\
                    ~(resolve p c1 c2 IN sos) /\
                    ~tautologous (resolve p c1 c2)) [77]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,39;
      (!c.
           c IN hyps /\ ~tautologous c
           ==> (if c IN sos
                then spresproof hyps sos c
                else c IN hyps /\ ~(c IN sos) /\ ~tautologous c)) /\
      (!c1 c2 s1 s2 p.
           (if s1
            then spresproof hyps sos c1
            else c1 IN hyps /\ ~(c1 IN sos) /\ ~tautologous c1) /\
           (if s2
            then spresproof hyps sos c2
            else c2 IN hyps /\ ~(c2 IN sos) /\ ~tautologous c2) /\
           p IN c1 /\
           ~~ p IN c2 /\
           (s1 \/ s2) /\
           ~tautologous (resolve p c1 c2)
           ==> (if T
                then spresproof hyps sos (resolve p c1 c2)
                else resolve p c1 c2 IN hyps /\
                     ~(resolve p c1 c2 IN sos) /\
                     ~tautologous (resolve p c1 c2))) [78]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,38,77;
      !s cl.
          psresproof hyps sos s cl
          ==> (if s
               then spresproof hyps sos cl
               else cl IN hyps /\ ~(cl IN sos) /\ ~tautologous cl) [79]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC psresproof_INDUCT),4,78;
      !cl. psresproof hyps sos T cl ==> spresproof hyps sos cl [80]
        by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN
  (parse_term
     "!s cl. psresproof hyps sos s cl\n           ==> (if s then spresproof hyps sos cl\n                else cl IN hyps /\\ ~(cl IN sos) /\\ ~(tautologous cl))")
  (fun th -> then_ (MP_TAC (SPEC (parse_term "T") th)) (REWRITE_TAC []))),4,79;
      (!cl. spresproof hyps sos cl ==> psresproof hyps sos T cl) /\
      (!cl. psresproof hyps sos T cl ==> spresproof hyps sos cl) [81]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,30,80;
      !cl.
          (spresproof hyps sos cl ==> psresproof hyps sos T cl) /\
          (psresproof hyps sos T cl ==> spresproof hyps sos cl) [82]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_AND_THM]),4,81;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a <=> b) <=> (a ==> b) /\\ (b ==> a)")]),4,82;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let SPRESPROOF_CLAUSE_NONTAUT = Miz3_inline.prove
 (`!hyps sos.
        (!c. c IN hyps ==> clause c /\ ~(tautologous c))
        ==> !c. spresproof hyps sos c ==> clause c /\ ~(tautologous c)`,
  ("@binding:Logic/support.ml:543:4:SPRESPROOF_CLAUSE_NONTAUT:0", {miz|forall hyps sos.
    (forall c. c IN hyps ==> clause c /\ ~tautologous c)
    ==> (forall c.
             spresproof hyps sos c ==> clause c /\ ~tautologous c)
proof
  let hyps sos be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c /\ ~tautologous c [hyp];
  forall c1 c2 p.
      (clause c1 /\ ~tautologous c1) /\
      (clause c2 /\ ~tautologous c2 \/ c2 IN hyps) /\
      p IN c1 /\
      ~~ p IN c2 /\
      ~tautologous (resolve p c1 c2)
      ==> clause (resolve p c1 c2) [sufficient2] by ASM_MESON_TAC [RESOLVE_CLAUSE], hyp;
  (forall c.
       c IN hyps /\ c IN sos /\ ~tautologous c
       ==> clause c /\ ~tautologous c) /\
  (forall c1 c2 p.
       (clause c1 /\ ~tautologous c1) /\
       (clause c2 /\ ~tautologous c2 \/ c2 IN hyps) /\
       p IN c1 /\
       ~~ p IN c2 /\
       ~tautologous (resolve p c1 c2)
       ==> clause (resolve p c1 c2) /\ ~tautologous (resolve p c1 c2)) [sufficient] by ASM_SIMP_TAC [RESOLVE_CLAUSE; IN_DIFF], hyp, sufficient2;
qed by MATCH_MP_TAC spresproof_INDUCT, sufficient;
|miz}));;

let SPRESPROOF_CLAUSE = Miz3_inline.prove
 (`!hyps sos.
        (!c. c IN hyps ==> clause c)
        ==> !c. spresproof hyps sos c ==> clause c`,
  ("@binding:Logic/support.ml:550:4:SPRESPROOF_CLAUSE:0", {miz|forall hyps sos.
    (forall c. c IN hyps ==> clause c)
    ==> (forall c. spresproof hyps sos c ==> clause c)
proof
  let hyps sos be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c [hyp];
  forall c1 c2 p.
      clause c1 /\
      (clause c2 \/ c2 IN hyps) /\
      p IN c1 /\
      ~~ p IN c2 /\
      ~tautologous (resolve p c1 c2)
      ==> clause (resolve p c1 c2) [sufficient2] by ASM_MESON_TAC [RESOLVE_CLAUSE], hyp;
  (forall c. c IN hyps /\ c IN sos /\ ~tautologous c ==> clause c) /\
  (forall c1 c2 p.
       clause c1 /\
       (clause c2 \/ c2 IN hyps) /\
       p IN c1 /\
       ~~ p IN c2 /\
       ~tautologous (resolve p c1 c2)
       ==> clause (resolve p c1 c2)) [sufficient] by ASM_SIMP_TAC [RESOLVE_CLAUSE; IN_DIFF], hyp, sufficient2;
qed by MATCH_MP_TAC spresproof_INDUCT, sufficient;
|miz}));;

let SPRESPROOF_MONO = Miz3_inline.prove
 (`!hyps1 hyps2 sos cl.
      spresproof hyps1 sos cl /\ hyps1 SUBSET hyps2
      ==> spresproof hyps2 sos cl`,
  ("@binding:Logic/support.ml:557:4:SPRESPROOF_MONO:0", {miz|forall hyps1 hyps2 sos cl.
    spresproof hyps1 sos cl /\ hyps1 SUBSET hyps2
    ==> spresproof hyps2 sos cl
proof
  let hyps1 be (form->bool)->bool;
  let hyps2 be (form->bool)->bool;
  let sos be (form->bool)->bool;
  (forall x. x IN hyps1 ==> x IN hyps2)
  ==> (forall cl. spresproof hyps1 sos cl ==> spresproof hyps2 sos cl) [sufficient2]
  proof
    assume forall x. x IN hyps1 ==> x IN hyps2 [hyp];
    (forall c.
         c IN hyps1 /\ c IN sos /\ ~tautologous c
         ==> spresproof hyps2 sos c) /\
    (forall c1 c2 p.
         spresproof hyps2 sos c1 /\
         (spresproof hyps2 sos c2 \/ c2 IN hyps1) /\
         p IN c1 /\
         ~~ p IN c2 /\
         ~tautologous (resolve p c1 c2)
         ==> spresproof hyps2 sos (resolve p c1 c2)) [sufficient3] by ASM_MESON_TAC [IN_DIFF; spresproof_RULES], hyp;
  qed by MATCH_MP_TAC spresproof_INDUCT, sufficient3;
  forall cl.
      hyps1 SUBSET hyps2
      ==> spresproof hyps1 sos cl
      ==> spresproof hyps2 sos cl [sufficient] by REWRITE_TAC [SUBSET; RIGHT_FORALL_IMP_THM], sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ_ALT], sufficient;
|miz}));;

let SPRESPROOF_MONO_SOS = Miz3_inline.prove
 (`!hyps1 hyps2 sos1 sos2 cl.
      spresproof hyps1 sos1 cl /\ hyps1 SUBSET hyps2 /\ sos1 SUBSET sos2
      ==> spresproof hyps2 sos2 cl`,
  ("@binding:Logic/support.ml:567:4:SPRESPROOF_MONO_SOS:0", {miz|forall hyps1 hyps2 sos1 sos2 cl.
    spresproof hyps1 sos1 cl /\ hyps1 SUBSET hyps2 /\ sos1 SUBSET sos2
    ==> spresproof hyps2 sos2 cl
proof
  forall hyps1 hyps2 sos1 sos2.
      (forall x. x IN hyps1 ==> x IN hyps2) /\
      (forall x. x IN sos1 ==> x IN sos2)
      ==> (forall cl.
               spresproof hyps1 sos1 cl ==> spresproof hyps2 sos2 cl) [sufficient2]
  proof
    let hyps1 hyps2 sos1 sos2 be (form->bool)->bool;
    assume (forall x. x IN hyps1 ==> x IN hyps2) /\
    (forall x. x IN sos1 ==> x IN sos2) [hyp];
    (forall c.
         c IN hyps1 /\ c IN sos1 /\ ~tautologous c
         ==> spresproof hyps2 sos2 c) /\
    (forall c1 c2 p.
         spresproof hyps2 sos2 c1 /\
         (spresproof hyps2 sos2 c2 \/ c2 IN hyps1) /\
         p IN c1 /\
         ~~ p IN c2 /\
         ~tautologous (resolve p c1 c2)
         ==> spresproof hyps2 sos2 (resolve p c1 c2)) [sufficient3] by ASM_MESON_TAC [spresproof_RULES], hyp;
  qed by MATCH_MP_TAC spresproof_INDUCT, sufficient3;
  forall hyps1 hyps2 sos1 sos2 cl.
      hyps1 SUBSET hyps2 /\ sos1 SUBSET sos2
      ==> spresproof hyps1 sos1 cl
      ==> spresproof hyps2 sos2 cl [sufficient] by REWRITE_TAC [SUBSET; RIGHT_FORALL_IMP_THM], sufficient2;
qed by ONCE_REWRITE_TAC
  [TAUT `a /\ b /\ c ==> d <=> b /\ c ==> a ==> d`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Nicer statement of completeness.                                          *)
(* ------------------------------------------------------------------------- *)

let TAUTOLOGOUS_SATISFIED = Miz3_inline.prove
 (`!c d. clause c /\ tautologous c ==> pholds d (interp c)`,
  ("@binding:Logic/support.ml:580:4:TAUTOLOGOUS_SATISFIED:0", {miz|!(c:form->bool) (d:form->bool).
    (clause:(form->bool)->bool) (c:form->bool) /\
    (tautologous:(form->bool)->bool) (c:form->bool)
    ==> (pholds:(form->bool)->form->bool) (d:form->bool)
        ((interp:(form->bool)->form) (c:form->bool)) [1]
proof
  !(c:form->bool) (d:form->bool).
      ((FINITE:(form->bool)->bool) (c:form->bool) /\
       (!(p:form).
            (p:form) IN (c:form->bool)
            ==> (literal:form->bool) (p:form))) /\
      (?(p:form).
           (p:form) IN (c:form->bool) /\
           (~~ :form->form) (p:form) IN (c:form->bool))
      ==> (?(p:form).
               (p:form) IN (c:form->bool) /\
               (pholds:(form->bool)->form->bool) (d:form->bool)
               (p:form)) [2] by MESON_TAC [PHOLDS_NEGATE];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [clause; tautologous; PHOLDS_INTERP]),2;
|miz}));;

let PRESPROOF_SOUND = Miz3_inline.prove
 (`!asm. (!c. c IN asm ==> clause c) /\ presproof asm {}
         ==> ~psatisfiable (IMAGE interp asm)`,
  ("@binding:Logic/support.ml:584:4:PRESPROOF_SOUND:0", {miz|forall asm.
    (forall c. c IN asm ==> clause c) /\ presproof asm {}
    ==> ~psatisfiable (IMAGE interp asm) by MESON_TAC [PSATISFIABLE_MONO; PPRESPROOF_SOUND; IMAGE_SUBSET; PPRESPROOF];
|miz}));;

let SPRESPROOF_REFUTATION_COMPLETE = Miz3_inline.prove
 (`!hyps sos.
        (!c. c IN hyps ==> clause c) /\
        ~(psatisfiable {interp cl | cl IN hyps}) /\
        psatisfiable {interp cl | cl IN (hyps DIFF sos)}
        ==> spresproof hyps sos {}`,
  ("@binding:Logic/support.ml:589:4:SPRESPROOF_REFUTATION_COMPLETE:0", {miz|!hyps sos.
    (!c. c IN hyps ==> clause c) /\
    ~psatisfiable {interp cl | cl IN hyps} /\
    psatisfiable {interp cl | cl IN hyps DIFF sos}
    ==> spresproof hyps sos {} [1]
proof
  !hyps sos.
      psatisfiable {interp cl | cl IN hyps DIFF sos}
      ==> ~psatisfiable {interp cl | cl IN hyps}
      ==> (!c. c IN hyps ==> clause c)
      ==> spresproof hyps sos {} [2]
  proof
    let hyps sos be (form->bool)->bool;
    assume psatisfiable {interp cl | cl IN hyps DIFF sos} [3];
    assume ~psatisfiable {interp cl | cl IN hyps} [4];
    assume !c. c IN hyps ==> clause c [5];
    !c. c IN {c | c IN hyps /\ ~tautologous c} ==> clause c /\ ~tautologous c [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IN_ELIM_THM]),5,4,3;
    !cl. cl IN {c | c IN hyps /\ ~tautologous c} ==> clause cl [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IN_ELIM_THM]),5,4,3;
    !d.
    (!p.
    p IN {interp cl | cl IN {c | c IN hyps /\ ~tautologous c}}
    ==> pholds d p)
    ==> (!p. p IN {interp cl | cl IN hyps} ==> pholds d p) [8]
    proof
      let d be form->bool;
      !p.
          (!cl.
               (cl IN hyps /\ ~tautologous cl) /\ p = interp cl
               ==> pholds d (interp cl))
          ==> (!cl.
                   cl IN hyps /\ p = interp cl ==> pholds d (interp cl)) [9]
      proof
        let p be form;
        !cl.
            ((cl IN hyps /\ ~tautologous cl) /\ p = interp cl
             ==> pholds d (interp cl))
            ==> cl IN hyps /\ p = interp cl
            ==> pholds d (interp cl) [10]
        proof
          let cl be form->bool;
          tautologous cl
          ==> ((cl IN hyps /\ ~tautologous cl) /\ p = interp cl
               ==> pholds d (interp cl))
          ==> cl IN hyps /\ p = interp cl
          ==> pholds d (interp cl) [11]
          proof
            assume tautologous cl [12];
            cl IN hyps /\ p = interp cl ==> pholds d (interp cl) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [TAUTOLOGOUS_SATISFIED]),5,3,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,12,13;
          ~tautologous cl
          ==> ((cl IN hyps /\ ~tautologous cl) /\ p = interp cl
               ==> pholds d (interp cl))
          ==> cl IN hyps /\ p = interp cl
          ==> pholds d (interp cl) [14]
          proof
            assume ~tautologous cl [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,3,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "tautologous cl")),5,3,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,3,10;
      (!p cl.
           (cl IN hyps /\ ~tautologous cl) /\ p = interp cl
           ==> pholds d (interp cl))
      ==> (!p cl. cl IN hyps /\ p = interp cl ==> pholds d (interp cl)) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,3,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),5,3,16;
    !v.
    (!p.
    p IN {interp cl | cl IN {c | c IN hyps /\ ~tautologous c}}
    ==> pholds v p)
    ==> (!p. p IN {interp cl | cl IN hyps} ==> pholds v p) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "d:form->bool")),5,3,8;
    (?v.
    !p.
    p IN {interp cl | cl IN {c | c IN hyps /\ ~tautologous c}}
    ==> pholds v p)
    ==> (?v. !p. p IN {interp cl | cl IN hyps} ==> pholds v p) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,3,17;
    ~psatisfiable {interp cl | cl IN hyps}
    ==> ~psatisfiable {interp cl | cl IN {c | c IN hyps /\ ~tautologous c}} [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~b ==> ~a <=> a ==> b"); psatisfiable]),5,3,18;
    ~psatisfiable {interp cl | cl IN {c | c IN hyps /\ ~tautologous c}} [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~psatisfiable {interp cl | cl IN hyps}")),5,4,3,19;
    (!cl. cl IN {c | c IN hyps /\ ~tautologous c} ==> clause cl) /\
    ~psatisfiable {interp cl | cl IN {c | c IN hyps /\ ~tautologous c}} [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,7,20;
    presproof {c | c IN hyps /\ ~tautologous c} {} [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PRESPROOF_REFUTATION_COMPLETE),5,4,3,21;
    ~tautologous {} [23]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [tautologous; NOT_IN_EMPTY]),5,4,3;
    (!c. c IN {c | c IN hyps /\ ~tautologous c} ==> clause c /\ ~tautologous c) /\
    presproof {c | c IN hyps /\ ~tautologous c} {} /\
    ~tautologous {} [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,6,22,23;
    presproof ({c | c IN hyps /\ ~tautologous c} DIFF sos) {}
    ==> spresproof hyps sos {} [25]
    proof
      assume presproof ({c | c IN hyps /\ ~tautologous c} DIFF sos) {} [26];
      !x.
          (?x'.
               x = interp x' /\
               (x' IN hyps /\ ~tautologous x') /\
               ~(x' IN sos))
          ==> (?cl. (cl IN hyps /\ ~(cl IN sos)) /\ x = interp cl) [27]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),5,4,26;
      IMAGE interp ({c | c IN hyps /\ ~tautologous c} DIFF sos) SUBSET
      {interp cl | cl IN hyps DIFF sos} [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM; IN_DIFF]),5,4,26,27;
      psatisfiable {interp cl | cl IN hyps DIFF sos}
      ==> psatisfiable
          (IMAGE interp ({c | c IN hyps /\ ~tautologous c} DIFF sos)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ_ALT] PSATISFIABLE_MONO)),5,4,26,28;
      !c. c IN {c | c IN hyps /\ ~tautologous c} DIFF sos ==> clause c [30]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IN_ELIM_THM; IN_DIFF]),5,4,26;
      (psatisfiable {interp cl | cl IN hyps DIFF sos}
       ==> psatisfiable
           (IMAGE interp ({c | c IN hyps /\ ~tautologous c} DIFF sos))) /\
      (!c.
           c IN {c | c IN hyps /\ ~tautologous c} DIFF sos ==> clause c) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,26,29,30;
      psatisfiable {interp cl | cl IN hyps DIFF sos}
      ==> ((!c.
                c IN {c | c IN hyps /\ ~tautologous c} DIFF sos
                ==> clause c)
           ==> ~psatisfiable
                (IMAGE interp
                ({c | c IN hyps /\ ~tautologous c} DIFF sos)))
      ==> spresproof hyps sos {} [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> c) /\\ b ==> a ==> (b ==> ~c) ==> d"))),5,4,26,31;
      ((!c.
            c IN {c | c IN hyps /\ ~tautologous c} DIFF sos
            ==> clause c)
       ==> ~psatisfiable
            (IMAGE interp ({c | c IN hyps /\ ~tautologous c} DIFF sos)))
      ==> spresproof hyps sos {} [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "psatisfiable {interp cl | cl IN hyps DIFF sos}")),5,4,3,26,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] PRESPROOF_SOUND)))),5,4,3,26,33;
    psresproof {c | c IN hyps /\ ~tautologous c} sos T {}
    ==> spresproof hyps sos {} [34]
    proof
      assume psresproof {c | c IN hyps /\ ~tautologous c} sos T {} [35];
      !c.
          c IN {c | c IN hyps /\ ~tautologous c}
          ==> clause c /\ ~tautologous c [36]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IN_ELIM_THM]),5,4,3;
      !cl.
          spresproof {c | c IN hyps /\ ~tautologous c} sos cl =
          psresproof {c | c IN hyps /\ ~tautologous c} sos T cl [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SPRESPROOF_PSRESPROOF),5,4,3,36;
      spresproof {c | c IN hyps /\ ~tautologous c} sos {} =
      psresproof {c | c IN hyps /\ ~tautologous c} sos T {} [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "{}:form->bool"), (parse_term "cl:form->bool"))),5,4,3,37;
      psresproof {c | c IN hyps /\ ~tautologous c} sos T {}
      ==> spresproof {c | c IN hyps /\ ~tautologous c} sos {} [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> a) ==> a ==> b"))),5,4,3,38;
      spresproof {c | c IN hyps /\ ~tautologous c} sos {} [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "psresproof {c | c IN hyps /\\ ~tautologous c} sos T {}")),5,4,3,35,39;
      {c | c IN hyps /\ ~tautologous c} SUBSET hyps [41]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [IN_ELIM_THM; SUBSET]),5,4,3,35;
      spresproof {c | c IN hyps /\ ~tautologous c} sos {}
      ==> spresproof hyps sos {} [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ONCE_REWRITE_RULE [TAUT (parse_term "(a /\\ b ==> c) <=> b ==> a ==> c")]
     SPRESPROOF_MONO)),5,4,3,35,41;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "spresproof {c | c IN hyps /\\ ~tautologous c} sos {}") MP_TAC),5,4,3,35,40,42;
    presproof ({c | c IN hyps /\ ~tautologous c} DIFF sos) {} \/
    psresproof {c | c IN hyps /\ ~tautologous c} sos T {}
    ==> spresproof hyps sos {} [43]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),5,4,3,25,34;
    (?cl'.
    cl' SUBSET {} /\
    (presproof ({c | c IN hyps /\ ~tautologous c} DIFF sos) cl' \/
    psresproof {c | c IN hyps /\ ~tautologous c} sos T cl'))
    ==> spresproof hyps sos {} [44]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET_EMPTY; UNWIND_THM2]),5,4,3,43;
    ((!c. c IN {c | c IN hyps /\ ~tautologous c} ==> clause c /\ ~tautologous c) /\
    presproof {c | c IN hyps /\ ~tautologous c} {} /\
    ~tautologous {}
    ==> (?cl'.
    cl' SUBSET {} /\
    (presproof ({c | c IN hyps /\ ~tautologous c} DIFF sos) cl' \/
     psresproof {c | c IN hyps /\ ~tautologous c} sos T cl')))
    ==> spresproof hyps sos {} [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),5,4,3,24,44;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "sos:(form->bool)->bool";
     parse_term "{c | c IN hyps /\\ ~(tautologous c)}";
     parse_term "{}:(form->bool)"] SUPPORT)),5,4,3,45;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* First order set-of-support resolution with no tautologies.                *)
(* ------------------------------------------------------------------------- *)

let sresproof_RULES,sresproof_INDUCT,sresproof_CASES =
  new_inductive_definition
   `(!c. c IN hyps /\ c IN sos /\ ~(tautologous c)
         ==> sresproof hyps sos c) /\
    (!cl1 cl2 cl2' ps1 ps2 i.
       sresproof hyps sos cl1 /\
       (sresproof hyps sos cl2 \/ cl2 IN hyps) /\
       (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2') /\
       ps1 SUBSET cl1 /\
       ps2 SUBSET cl2' /\
       ~(ps1 = {}) /\
       ~(ps2 = {}) /\
       (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
       (mgu (ps1 UNION {~~ p | p IN ps2}) = i) /\
       ~(tautologous(IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)))
       ==> sresproof hyps sos
           (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)))`;;

let SRESPROOF_CLAUSE = Miz3_inline.prove
 (`!hyps sos.
     (!c. c IN hyps ==> clause c)
     ==> !c. sresproof hyps sos c ==> clause c`,
  ("@binding:Logic/support.ml:658:4:SRESPROOF_CLAUSE:0", {miz|forall hyps sos.
    (forall c. c IN hyps ==> clause c)
    ==> (forall c. sresproof hyps sos c ==> clause c)
proof
  let hyps sos be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c [hyp];
  (forall c. c IN hyps /\ c IN sos /\ ~tautologous c ==> clause c) /\
  (forall cl1 cl2 cl2' ps1 ps2 i.
       clause cl1 /\
       (clause cl2 \/ cl2 IN hyps) /\
       IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
       ps1 SUBSET cl1 /\
       ps2 SUBSET cl2' /\
       ~(ps1 = {}) /\
       ~(ps2 = {}) /\
       (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
       mgu (ps1 UNION {~~ p | p IN ps2}) = i /\
       ~tautologous
        (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2))
       ==> clause
           (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2))) [sufficient] by ASM_MESON_TAC [CLAUSE_UNION; CLAUSE_DIFF; IMAGE_FORMSUBST_CLAUSE], hyp;
qed by MATCH_MP_TAC sresproof_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lifting to first order level.                                             *)
(* ------------------------------------------------------------------------- *)

let PSATISFIES_IMAGE_LEMMA = Miz3_inline.prove
 (`(!c. c IN s ==> clause c)
   ==> !d. d psatisfies {formsubst v p | prop v /\ p IN IMAGE interp s} <=>
           d psatisfies {interp cl | cl IN
                       {IMAGE (formsubst v) c | prop v /\ c IN s}}`,
  ("@binding:Logic/support.ml:669:4:PSATISFIES_IMAGE_LEMMA:0", {miz|parameter prop be (num->term)->bool;
parameter s be (form->bool)->bool;
(forall c. c IN s ==> clause c)
==> (forall d.
         d psatisfies {formsubst v' p | prop v' /\ p IN IMAGE interp s} <=>
         d psatisfies
         {interp cl | cl IN
                      {IMAGE (formsubst v') c | prop v' /\ c IN s}})
proof
  assume forall c. c IN s ==> clause c [hyp];
  forall d.
      (forall p.
           (exists v p'.
                (prop v /\ p' IN IMAGE interp s) /\ p = formsubst v p')
           ==> pholds d p) <=>
      (forall p.
           (exists cl.
                (exists v c.
                     (prop v /\ c IN s) /\ cl = IMAGE (formsubst v) c) /\
                p = interp cl)
           ==> pholds d p) [sufficient]
  proof
    let d be form->bool;
    (forall p.
         (exists v p'.
              (prop v /\ p' IN IMAGE interp s) /\ p = formsubst v p')
         ==> pholds d p)
    ==> (forall p.
             (exists cl.
                  (exists v c.
                       (prop v /\ c IN s) /\ cl = IMAGE (formsubst v) c) /\
                  p = interp cl)
             ==> pholds d p) [forward]
    proof
      now [sufficient2]
        let cl c be form->bool;
        let v be num->term;
        let p be form;
        assume forall p.
            (exists v p'.
                 (prop v /\ p' IN IMAGE interp s) /\ p = formsubst v p')
            ==> pholds d p [hyp2];
        assume prop v [hyp3];
        assume c IN s [hyp4];
        assume cl = IMAGE (formsubst v) c [hyp5];
        assume p = interp cl [hyp6];
        thus pholds d p by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [IN_IMAGE; PHOLDS_INTERP_IMAGE]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
      end;
    qed by REPEAT STRIP_TAC, hyp, sufficient2;
    (forall p.
         (exists cl.
              (exists v c.
                   (prop v /\ c IN s) /\ cl = IMAGE (formsubst v) c) /\
              p = interp cl)
         ==> pholds d p)
    ==> (forall p.
             (exists v p'.
                  (prop v /\ p' IN IMAGE interp s) /\ p = formsubst v p')
             ==> pholds d p) [backward]
    proof
      now [sufficient3]
        let p' p be form;
        let v be num->term;
        assume forall p.
            (exists cl.
                 (exists v c. (prop v /\ c IN s) /\ cl = IMAGE (formsubst v) c) /\
                 p = interp cl)
            ==> pholds d p [hyp7];
        assume prop v [hyp8];
        assume p' IN IMAGE interp s [hyp9];
        assume p = formsubst v p' [hyp10];
        thus pholds d p by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [IN_IMAGE; PHOLDS_INTERP_IMAGE]), hyp, hyp7, hyp8, hyp9, hyp10;
      end;
    qed by REPEAT STRIP_TAC, hyp, sufficient3;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [psatisfies; IN_ELIM_THM], sufficient;
|miz}));;

let SOS_RESOLUTION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\ sos SUBSET hyps /\
   ~(?M:(term->bool)#(num->term list->term)#(num->term list->bool).
        interpretation (language(IMAGE interp hyps)) M /\ ~(Dom M = {}) /\
        M satisfies (IMAGE interp hyps)) /\
   (?M:(A->bool)#(num->A list->A)#(num->A list->bool).
        interpretation (language(IMAGE interp hyps)) M /\ ~(Dom M = {}) /\
        M satisfies (IMAGE interp (hyps DIFF sos)))
   ==> sresproof hyps sos {}`,
  ("@binding:Logic/support.ml:678:4:SOS_RESOLUTION_COMPLETE:0", {miz|parameter hyps sos be (form->bool)->bool;
(forall cl. cl IN hyps ==> clause cl) /\
sos SUBSET hyps /\
~(exists M.
      interpretation (language (IMAGE interp hyps)) M /\
      ~(Dom M = ({} :term->bool)) /\
      M satisfies IMAGE interp hyps) /\
(exists M.
     interpretation (language (IMAGE interp hyps)) M /\
     ~(Dom M = ({} :A->bool)) /\
     M satisfies IMAGE interp (hyps DIFF sos))
==> sresproof hyps sos {}
proof
  now [sufficient2]
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume forall cl. cl IN hyps ==> clause cl [hyp];
    assume forall x. x IN sos ==> x IN hyps [hyp2];
    assume ~(exists M.
          (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
          (language (IMAGE interp hyps))
          M /\
          ~(Dom M = {}) /\
          M satisfies IMAGE interp hyps) [hyp3];
    assume interpretation (language (IMAGE interp hyps)) M [hyp4];
    assume ~(Dom M = {}) [hyp5];
    assume M satisfies IMAGE interp (hyps DIFF sos) [hyp6];
    thus sresproof hyps sos {}
    proof
      forall p. p IN IMAGE interp hyps ==> qfree p [first] by (REWRITE_TAC [IN_IMAGE] THEN ASM_MESON_TAC [QFREE_INTERP]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
      ~(exists d.
            d psatisfies
            {formsubst v' p | (forall x.
                                   v' x IN
                                   herbase (functions (IMAGE interp hyps))) /\
                              p IN IMAGE interp hyps})
      ==> sresproof hyps sos {} [second]
      proof
        exists d.
            d psatisfies
            {formsubst v' p | (forall x.
                                   v' x IN
                                   herbase (functions (IMAGE interp hyps))) /\
                              p IN IMAGE interp (hyps DIFF sos)} [first2]
        proof
          forall s.
              M satisfies
              {formsubst i p | p IN s /\
                               (forall x.
                                    i x IN
                                    terms (FST (language (IMAGE interp hyps))))} <=>
              M satisfies s [fact] by MATCH_MP SATISFIES_INSTANCES, hyp4;
          now [sufficient9]
            let v be num->A;
            assume valuation M v [hyp7];
            thus (forall v.
                 (forall p.
                      p IN
                      {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                       (forall x.
                                            i x IN
                                            terms
                                            (FST (language (IMAGE interp hyps))))}
                      ==> qfree p) /\
                 valuation M v
                 ==> prop_of_model M v psatisfies
                     {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                      (forall x.
                                           i x IN
                                           terms
                                           (FST (language (IMAGE interp hyps))))})
            ==> (exists d.
                     d psatisfies
                     {formsubst v' p | (forall x.
                                            v' x IN
                                            herbase (functions (IMAGE interp hyps))) /\
                                       p IN IMAGE interp (hyps DIFF sos)})
            proof
              forall p.
                  p IN
                  {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                   (forall x.
                                        i x IN
                                        terms (FST (language (IMAGE interp hyps))))}
                  ==> qfree p [first3]
              proof
                now [sufficient13]
                  let i be num->term;
                  let p' p be form;
                  let x be form->bool;
                  assume p' = interp x [hyp8];
                  assume x IN hyps [hyp9];
                  assume ~(x IN sos) [hyp10];
                  assume forall x. i x IN terms (FST (language (IMAGE interp hyps))) [hyp11];
                  assume p = formsubst i p' [hyp12];
                  thus qfree p by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [QFREE_FORMSUBST; QFREE_INTERP; clause]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
                end;
                forall p.
                    (exists i p'.
                         ((exists x. p' = interp x /\ x IN hyps /\ ~(x IN sos)) /\
                          (forall x. i x IN terms (FST (language (IMAGE interp hyps))))) /\
                         p = formsubst i p')
                    ==> qfree p [sufficient12] by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient13;
              qed by REWRITE_TAC [IN_ELIM_THM; IN_IMAGE; IN_DIFF], sufficient12;
              prop_of_model M v psatisfies
              {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                               (forall x.
                                    i x IN terms (FST (language (IMAGE interp hyps))))}
              ==> (exists d.
                       d psatisfies
                       {formsubst v' p | (forall x.
                                              v' x IN
                                              herbase (functions (IMAGE interp hyps))) /\
                                         p IN IMAGE interp (hyps DIFF sos)}) [second2]
              proof
                forall p.
                    (p IN
                     {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                      (forall x.
                                           i x IN
                                           terms (FST (language (IMAGE interp hyps))))}
                     ==> pholds (prop_of_model M v) p)
                    ==> p IN
                        {formsubst v' p | (forall x.
                                               v' x IN
                                               herbase (functions (IMAGE interp hyps))) /\
                                          p IN IMAGE interp (hyps DIFF sos)}
                    ==> pholds (prop_of_model M v) p [sufficient16]
                proof
                  let p be form;
                  p IN
                  {formsubst v' p | (forall x.
                                         v' x IN herbase (functions (IMAGE interp hyps))) /\
                                    p IN IMAGE interp (hyps DIFF sos)}
                  ==> p IN
                      {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                       (forall x.
                                            i x IN
                                            terms (FST (language (IMAGE interp hyps))))} [sufficient17] by (REWRITE_TAC [IN_ELIM_THM; IN_IMAGE; language] THEN MESON_TAC [HERBASE_SUBSET_TERMS]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                qed by MATCH_MP_TAC (TAUT (parse_term "(a ==> b) ==> (b ==> c) ==> (a ==> c)")), sufficient17;
                (forall p.
                     p IN
                     {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                      (forall x.
                                           i x IN
                                           terms (FST (language (IMAGE interp hyps))))}
                     ==> pholds (prop_of_model M v) p)
                ==> (forall p.
                         p IN
                         {formsubst v' p | (forall x.
                                                v' x IN
                                                herbase (functions (IMAGE interp hyps))) /\
                                           p IN IMAGE interp (hyps DIFF sos)}
                         ==> pholds (prop_of_model M v) p) [sufficient15] by MATCH_MP_TAC MONO_FORALL, sufficient16;
                prop_of_model M v psatisfies
                {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                 (forall x.
                                      i x IN terms (FST (language (IMAGE interp hyps))))}
                ==> prop_of_model M v psatisfies
                    {formsubst v' p | (forall x.
                                           v' x IN
                                           herbase (functions (IMAGE interp hyps))) /\
                                      p IN IMAGE interp (hyps DIFF sos)} [sufficient14] by REWRITE_TAC [psatisfies], sufficient15;
              qed by DISCH_THEN (fun th -> then_ (EXISTS_TAC (lhand (concl th))) (MP_TAC th)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient14;
              ((forall p.
                    p IN
                    {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                     (forall x.
                                          i x IN
                                          terms (FST (language (IMAGE interp hyps))))}
                    ==> qfree p)
               ==> prop_of_model M v psatisfies
                   {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                    (forall x.
                                         i x IN
                                         terms (FST (language (IMAGE interp hyps))))})
              ==> (exists d.
                       d psatisfies
                       {formsubst v' p | (forall x.
                                              v' x IN
                                              herbase (functions (IMAGE interp hyps))) /\
                                         p IN IMAGE interp (hyps DIFF sos)}) [sufficient11] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first3, second2;
              ((forall p.
                    p IN
                    {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                     (forall x.
                                          i x IN
                                          terms (FST (language (IMAGE interp hyps))))}
                    ==> qfree p) /\
               valuation M v
               ==> prop_of_model M v psatisfies
                   {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                    (forall x.
                                         i x IN
                                         terms (FST (language (IMAGE interp hyps))))})
              ==> (exists d.
                       d psatisfies
                       {formsubst v' p | (forall x.
                                              v' x IN
                                              herbase (functions (IMAGE interp hyps))) /\
                                         p IN IMAGE interp (hyps DIFF sos)}) [sufficient10] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient11;
            qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "v:num->A"))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient10;
          end;
          (forall v.
               (forall p.
                    p IN
                    {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                     (forall x.
                                          i x IN
                                          terms
                                          (FST (language (IMAGE interp hyps))))}
                    ==> qfree p) /\
               valuation M v
               ==> prop_of_model M v psatisfies
                   {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                                    (forall x.
                                         i x IN
                                         terms
                                         (FST (language (IMAGE interp hyps))))})
          ==> (exists d.
                   d psatisfies
                   {formsubst v' p | (forall x.
                                          v' x IN
                                          herbase (functions (IMAGE interp hyps))) /\
                                     p IN IMAGE interp (hyps DIFF sos)}) [sufficient8] by FIRST_ASSUM
            ((o) (X_CHOOSE_TAC (parse_term "v:num->A")) (MATCH_MP VALUATION_EXISTS)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient9;
          M satisfies
          {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                           (forall x.
                                i x IN terms (FST (language (IMAGE interp hyps))))}
          ==> (exists d.
                   d psatisfies
                   {formsubst v' p | (forall x.
                                          v' x IN
                                          herbase (functions (IMAGE interp hyps))) /\
                                     p IN IMAGE interp (hyps DIFF sos)}) [sufficient7] by DISCH_THEN
            ((o) MP_TAC
               (MATCH_MP
                  (ONCE_REWRITE_RULE
                     [TAUT (parse_term "a /\\ b /\\ c ==> d <=> b ==> a /\\ c ==> d")]
                     (GEN_ALL SATISFIES_PSATISFIES)))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
          (M satisfies
           {formsubst i p | p IN IMAGE interp (hyps DIFF sos) /\
                            (forall x.
                                 i x IN
                                 terms (FST (language (IMAGE interp hyps))))} <=>
           M satisfies IMAGE interp (hyps DIFF sos))
          ==> (exists d.
                   d psatisfies
                   {formsubst v' p | (forall x.
                                          v' x IN
                                          herbase (functions (IMAGE interp hyps))) /\
                                     p IN IMAGE interp (hyps DIFF sos)}) [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient7;
          (forall s.
               M satisfies
               {formsubst i p | p IN s /\
                                (forall x.
                                     i x IN
                                     terms (FST (language (IMAGE interp hyps))))} <=>
               M satisfies s)
          ==> (exists d.
                   d psatisfies
                   {formsubst v' p | (forall x.
                                          v' x IN
                                          herbase (functions (IMAGE interp hyps))) /\
                                     p IN IMAGE interp (hyps DIFF sos)}) [sufficient5] by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "IMAGE interp (hyps DIFF sos)"))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient6;
        qed by MATCH_MP_TAC, sufficient5, fact;
        (exists d.
             d psatisfies
             {formsubst v' p | (forall x.
                                    v' x IN
                                    herbase (functions (IMAGE interp hyps))) /\
                               p IN IMAGE interp (hyps DIFF sos)})
        ==> ~(exists d.
                  d psatisfies
                  {formsubst v' p | (forall x.
                                         v' x IN
                                         herbase
                                         (functions (IMAGE interp hyps))) /\
                                    p IN IMAGE interp hyps})
        ==> sresproof hyps sos {} [second3]
        proof
          psatisfiable
          {interp cl | cl IN
                       {IMAGE (formsubst v') c | (forall x.
                                                      v' x IN
                                                      herbase
                                                      (functions
                                                      (IMAGE interp hyps))) /\
                                                 c IN hyps DIFF sos}}
          ==> ~psatisfiable
               {interp cl | cl IN
                            {IMAGE (formsubst v') c | (forall x.
                                                           v' x IN
                                                           herbase
                                                           (functions
                                                           (IMAGE interp hyps))) /\
                                                      c IN hyps}}
          ==> sresproof hyps sos {} [sufficient19]
          proof
            assume psatisfiable
            {interp cl | cl IN
                         {IMAGE (formsubst v') c | (forall x.
                                                        v' x IN
                                                        herbase
                                                        (functions
                                                        (IMAGE interp hyps))) /\
                                                   c IN hyps DIFF sos}} [hyp13];
            assume ~psatisfiable
             {interp cl | cl IN
                          {IMAGE (formsubst v') c | (forall x.
                                                         v' x IN
                                                         herbase
                                                         (functions
                                                         (IMAGE interp hyps))) /\
                                                    c IN hyps}} [hyp14];
            spresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
            {IMAGE (formsubst v') cl | v',cl | cl IN sos}
            {} [first4]
            proof
              exists hyps1 sos1.
                  spresproof hyps1 sos1 {} /\
                  hyps1 SUBSET {IMAGE (formsubst v') cl | v',cl | cl IN hyps} /\
                  sos1 SUBSET {IMAGE (formsubst v') cl | v',cl | cl IN sos} [sufficient20]
              proof
                take {IMAGE (formsubst v') c | (forall x.
                                               v' x IN
                                               herbase (functions (IMAGE interp hyps))) /\
                                          c IN hyps};
                take {IMAGE (formsubst v') c | (forall x.
                                               v' x IN
                                               herbase (functions (IMAGE interp hyps))) /\
                                          c IN sos};
                spresproof
                {IMAGE (formsubst v') c | (forall x.
                                               v' x IN
                                               herbase (functions (IMAGE interp hyps))) /\
                                          c IN hyps}
                {IMAGE (formsubst v') c | (forall x.
                                               v' x IN
                                               herbase (functions (IMAGE interp hyps))) /\
                                          c IN sos}
                {} [branch]
                proof
                  forall c.
                      c IN
                      {IMAGE (formsubst v') c | (forall x.
                                                     v' x IN
                                                     herbase
                                                     (functions (IMAGE interp hyps))) /\
                                                c IN hyps}
                      ==> clause c [branch2] by (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14;
                  psatisfiable
                  {interp cl | cl IN
                               {IMAGE (formsubst v') c | (forall x.
                                                              v' x IN
                                                              herbase
                                                              (functions
                                                              (IMAGE interp hyps))) /\
                                                         c IN hyps} DIFF
                               {IMAGE (formsubst v') c | (forall x.
                                                              v' x IN
                                                              herbase
                                                              (functions
                                                              (IMAGE interp hyps))) /\
                                                         c IN sos}} [branch3]
                  proof
                    now [sufficient24]
                      let cl c be form->bool;
                      let v be num->term;
                      let x be form;
                      assume forall x. v x IN herbase (functions (IMAGE interp hyps)) [hyp15];
                      assume c IN hyps [hyp16];
                      assume cl = IMAGE (formsubst v) c [hyp17];
                      assume ~(exists v c.
                            ((forall x. v x IN herbase (functions (IMAGE interp hyps))) /\
                             c IN sos) /\
                            cl = IMAGE (formsubst v) c) [hyp18];
                      assume x = interp cl [hyp19];
                      thus exists cl.
                          (exists v c.
                               ((forall x. v x IN herbase (functions (IMAGE interp hyps))) /\
                                c IN hyps /\
                                ~(c IN sos)) /\
                               cl = IMAGE (formsubst v) c) /\
                          x = interp cl by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, hyp19;
                    end;
                    forall x.
                        (exists cl.
                             ((exists v c.
                                   ((forall x.
                                         v x IN herbase (functions (IMAGE interp hyps))) /\
                                    c IN hyps) /\
                                   cl = IMAGE (formsubst v) c) /\
                              ~(exists v c.
                                    ((forall x.
                                          v x IN herbase (functions (IMAGE interp hyps))) /\
                                     c IN sos) /\
                                    cl = IMAGE (formsubst v) c)) /\
                             x = interp cl)
                        ==> (exists cl.
                                 (exists v c.
                                      ((forall x.
                                            v x IN herbase (functions (IMAGE interp hyps))) /\
                                       c IN hyps /\
                                       ~(c IN sos)) /\
                                      cl = IMAGE (formsubst v) c) /\
                                 x = interp cl) [sufficient23] by REPEAT STRIP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, sufficient24;
                    {interp cl | cl IN
                                 {IMAGE (formsubst v') c | (forall x.
                                                                v' x IN
                                                                herbase
                                                                (functions
                                                                (IMAGE interp hyps))) /\
                                                           c IN hyps} DIFF
                                 {IMAGE (formsubst v') c | (forall x.
                                                                v' x IN
                                                                herbase
                                                                (functions
                                                                (IMAGE interp hyps))) /\
                                                           c IN sos}} SUBSET
                    {interp cl | cl IN
                                 {IMAGE (formsubst v') c | (forall x.
                                                                v' x IN
                                                                herbase
                                                                (functions
                                                                (IMAGE interp hyps))) /\
                                                           c IN hyps DIFF sos}} [sufficient22] by REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_DIFF], sufficient23;
                  qed by FIRST_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP (ONCE_REWRITE_RULE [IMP_CONJ] PSATISFIABLE_MONO))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, sufficient22;
                  (forall c.
                       c IN
                       {IMAGE (formsubst v') c | (forall x.
                                                      v' x IN
                                                      herbase
                                                      (functions (IMAGE interp hyps))) /\
                                                 c IN hyps}
                       ==> clause c) /\
                  ~psatisfiable
                   {interp cl | cl IN
                                {IMAGE (formsubst v') c | (forall x.
                                                               v' x IN
                                                               herbase
                                                               (functions
                                                               (IMAGE interp hyps))) /\
                                                          c IN hyps}} /\
                  psatisfiable
                  {interp cl | cl IN
                               {IMAGE (formsubst v') c | (forall x.
                                                              v' x IN
                                                              herbase
                                                              (functions
                                                              (IMAGE interp hyps))) /\
                                                         c IN hyps} DIFF
                               {IMAGE (formsubst v') c | (forall x.
                                                              v' x IN
                                                              herbase
                                                              (functions
                                                              (IMAGE interp hyps))) /\
                                                         c IN sos}} [sufficient21] by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, branch2, hyp14, branch3;
                qed by MATCH_MP_TAC SPRESPROOF_REFUTATION_COMPLETE, sufficient21;
                {IMAGE (formsubst v') c | (forall x.
                                               v' x IN
                                               herbase (functions (IMAGE interp hyps))) /\
                                          c IN hyps} SUBSET
                {IMAGE (formsubst v') cl | v',cl | cl IN hyps} [branch4] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14;
                {IMAGE (formsubst v') c | (forall x.
                                               v' x IN
                                               herbase (functions (IMAGE interp hyps))) /\
                                          c IN sos} SUBSET
                {IMAGE (formsubst v') cl | v',cl | cl IN sos} [branch5] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14;
              qed by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, branch, branch4, branch5;
            qed by MATCH_MP_TAC SPRESPROOF_MONO_SOS, sufficient20;
            spresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
            {IMAGE (formsubst v') cl | v',cl | cl IN sos}
            {}
            ==> sresproof hyps sos {} [second4]
            proof
              forall cl0.
                  spresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
                  {IMAGE (formsubst v') cl | v',cl | cl IN sos}
                  cl0
                  ==> (exists cl. sresproof hyps sos cl /\ cl0 instance_of cl) [first5]
              proof
                (forall c.
                     c IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps} /\
                     c IN {IMAGE (formsubst v') cl | v',cl | cl IN sos} /\
                     ~tautologous c
                     ==> (exists cl. sresproof hyps sos cl /\ c instance_of cl)) /\
                (forall c1 c2 p.
                     (exists cl. sresproof hyps sos cl /\ c1 instance_of cl) /\
                     ((exists cl. sresproof hyps sos cl /\ c2 instance_of cl) \/
                      c2 IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}) /\
                     p IN c1 /\
                     ~~ p IN c2 /\
                     ~tautologous (resolve p c1 c2)
                     ==> (exists cl.
                              sresproof hyps sos cl /\ resolve p c1 c2 instance_of cl)) [sufficient25]
                proof
                  thus forall c.
                      c IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps} /\
                      c IN {IMAGE (formsubst v') cl | v',cl | cl IN sos} /\
                      ~tautologous c
                      ==> (exists cl. sresproof hyps sos cl /\ c instance_of cl) by (REWRITE_TAC [IN_IMAGE; instance_of; IN_ELIM_THM] THEN ASM_MESON_TAC [sresproof_RULES; TAUTOLOGOUS_INSTANCE]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14;
                  thus forall c1 c2 p.
                      (exists cl. sresproof hyps sos cl /\ c1 instance_of cl) /\
                      ((exists cl. sresproof hyps sos cl /\ c2 instance_of cl) \/
                       c2 IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}) /\
                      p IN c1 /\
                      ~~ p IN c2 /\
                      ~tautologous (resolve p c1 c2)
                      ==> (exists cl.
                               sresproof hyps sos cl /\ resolve p c1 c2 instance_of cl)
                  proof
                    now [sufficient26]
                      let p be form;
                      let A' B' be form->bool;
                      thus (exists cl. sresproof hyps sos cl /\ A' instance_of cl) /\
                      ((exists cl. sresproof hyps sos cl /\ B' instance_of cl) \/
                       B' IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}) /\
                      p IN A' /\
                      ~~ p IN B' /\
                      ~tautologous (resolve p A' B')
                      ==> (exists cl.
                               sresproof hyps sos cl /\ resolve p A' B' instance_of cl)
                      proof
                        now [sufficient27]
                          let A be form->bool;
                          assume sresproof hyps sos A [hyp20];
                          assume A' instance_of A [hyp21];
                          thus ((exists cl. sresproof hyps sos cl /\ B' instance_of cl) \/
                           B' IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}) /\
                          p IN A' /\
                          ~~ p IN B' /\
                          ~tautologous (resolve p A' B')
                          ==> (exists cl.
                                   sresproof hyps sos cl /\ resolve p A' B' instance_of cl)
                          proof
                            now [sufficient28]
                              assume p IN A' [hyp22];
                              assume ~~ p IN B' [hyp23];
                              assume ~tautologous (resolve p A' B') [hyp24];
                              thus (exists cl. sresproof hyps sos cl /\ B' instance_of cl) \/
                              B' IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
                              ==> (exists cl.
                                       sresproof hyps sos cl /\ resolve p A' B' instance_of cl)
                              proof
                                now [sufficient32]
                                  let B be form->bool;
                                  thus sresproof hyps sos B /\ B' instance_of B \/
                                  (exists v. B IN hyps /\ B' = IMAGE (formsubst v) B)
                                  ==> (exists cl.
                                           sresproof hyps sos cl /\ resolve p A' B' instance_of cl)
                                  proof
                                    (sresproof hyps sos B \/ B IN hyps) /\ B' instance_of B
                                    ==> (exists cl.
                                             sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient35]
                                    proof
                                      assume (sresproof hyps sos B \/ B IN hyps) /\ B' instance_of B [hyp25];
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
                                      ==> (exists cl.
                                               sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient36]
                                      proof
                                        set C = IMAGE (formsubst (rename B (FVS A))) B [definition];
                                        IMAGE (formsubst (rename B (FVS A))) B = C [fold] by SYM, definition;
                                        FINITE (FVS A) /\ clause B [first6] by ASM_MESON_TAC [FVS_CLAUSE_FINITE; SRESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold;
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
                                        ==> (exists cl.
                                                 sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [second5]
                                        proof
                                          now [sufficient39]
                                            assume FVS C INTER FVS A = {} [hyp26];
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
                                            ==> (exists cl.
                                                     sresproof hyps sos cl /\ resolve p A' B' instance_of cl)
                                            proof
                                              now [sufficient41]
                                                let j be num->term;
                                                assume forall x. termsubst j (termsubst (rename B (FVS A)) x) = x [hyp27];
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
                                                ==> (exists cl.
                                                         sresproof hyps sos cl /\ resolve p A' B' instance_of cl)
                                                proof
                                                  clause A /\ clause C /\ FVS A INTER FVS C = {} /\ B' instance_of C [first7]
                                                  proof
                                                    clause A [branch6] by ASM_MESON_TAC [SRESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27;
                                                    clause C [branch7] by ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE; SRESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27;
                                                    FVS A INTER FVS C = {} [branch8] by (ONCE_REWRITE_TAC [INTER_COMM] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27;
                                                    B' instance_of C [branch9]
                                                    proof
                                                      now [sufficient44]
                                                        let k be num->term;
                                                        thus exists i. IMAGE (formsubst k) B = IMAGE (formsubst i) C
                                                        proof
                                                          exists i.
                                                              IMAGE (formsubst k) B =
                                                              IMAGE (formsubst i o formsubst (rename B (FVS A))) B [sufficient46]
                                                          proof
                                                            take termsubst k o j;
                                                            termsubst k =
                                                            termsubst (termsubst k o j) o termsubst (rename B (FVS A)) [first8]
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
                                                                       (Fn s l)) [sufficient48]
                                                              proof
                                                                thus forall v.
                                                                    termsubst k (V v) =
                                                                    (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) (V v) by ASM_REWRITE_TAC [termsubst; GSYM TERMSUBST_TERMSUBST; o_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27;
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
                                                                          l [sufficient49]
                                                                  proof
                                                                    let l be (term)list;
                                                                    assume ALL
                                                                    (\x.
                                                                         termsubst k x =
                                                                         termsubst (termsubst k o j) (termsubst (rename B (FVS A)) x))
                                                                    l [hyp28];
                                                                    ALL
                                                                    (\x.
                                                                         termsubst k x =
                                                                         (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) x)
                                                                    l [sufficient50] by ASM_REWRITE_TAC [o_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp28;
                                                                  qed by MATCH_MP_TAC MAP_EQ, sufficient50;
                                                                qed by SIMP_TAC [termsubst; term_INJ; o_THM; GSYM MAP_o], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, sufficient49;
                                                              end;
                                                              forall x.
                                                                  termsubst k x =
                                                                  (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) x [sufficient47] by MATCH_MP_TAC term_INDUCT, sufficient48;
                                                            qed by REWRITE_TAC [FUN_EQ_THM], sufficient47;
                                                            termsubst k =
                                                            termsubst (termsubst k o j) o termsubst (rename B (FVS A))
                                                            ==> IMAGE (formsubst k) B =
                                                                IMAGE (formsubst (termsubst k o j) o formsubst (rename B (FVS A)))
                                                                B [second6]
                                                            proof
                                                              (forall p.
                                                                   qfree p
                                                                   ==> formsubst k p =
                                                                       formsubst (termsubst k o j) (formsubst (rename B (FVS A)) p))
                                                              ==> IMAGE (formsubst k) B =
                                                                  IMAGE (formsubst (termsubst k o j) o formsubst (rename B (FVS A)))
                                                                  B [sufficient51] by (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM] THEN ASM_MESON_TAC [SRESPROOF_CLAUSE; clause; QFREE_LITERAL]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27;
                                                            qed by REWRITE_TAC [GSYM FORMSUBST_TERMSUBST_LEMMA], sufficient51;
                                                          qed by SUBGOAL_THEN
                                                            (parse_term
                                                               "termsubst k = termsubst (termsubst k o j) o termsubst (rename B (FVS A))")
                                                            MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, first8, second6;
                                                          exists i.
                                                              IMAGE (formsubst k) B =
                                                              IMAGE (formsubst i) (IMAGE (formsubst (rename B (FVS A))) B) [sufficient45] by REWRITE_TAC [GSYM IMAGE_o], sufficient46;
                                                        qed by EXPAND_TAC "C", hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, sufficient45;
                                                      end;
                                                      (exists i. B' = IMAGE (formsubst i) B)
                                                      ==> (exists i. B' = IMAGE (formsubst i) C) [sufficient43] by DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num->term") SUBST1_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, sufficient44;
                                                      B' instance_of B ==> B' instance_of C [sufficient42] by REWRITE_TAC [instance_of], sufficient43;
                                                    qed by MATCH_MP_TAC, sufficient42, hyp25;
                                                  qed by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, branch6, branch7, branch8, branch9;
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
                                                  ==> (exists cl.
                                                           sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [second7]
                                                  proof
                                                    now [sufficient52]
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
                                                      ==> (exists cl.
                                                               sresproof hyps sos cl /\ resolve p A' B' instance_of cl)
                                                      proof
                                                        now [sufficient53]
                                                          assume A1 SUBSET A [hyp29];
                                                          assume B1 SUBSET C [hyp30];
                                                          assume ~(A1 = {}) [hyp31];
                                                          assume ~(B1 = {}) [hyp32];
                                                          assume exists i. Unifies i (A1 UNION {~~ l | l IN B1}) [hyp33];
                                                          thus (forall j.
                                                               ismgu (A1 UNION {~~ l | l IN B1}) j
                                                               ==> resolve p A' B' instance_of
                                                                   IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))
                                                          ==> (exists cl.
                                                                   sresproof hyps sos cl /\ resolve p A' B' instance_of cl)
                                                          proof
                                                            ismgu (A1 UNION {~~ l | l IN B1}) (mgu (A1 UNION {~~ l | l IN B1})) [first9]
                                                            proof
                                                              FINITE A1 [branch10] by ASM_MESON_TAC [SRESPROOF_CLAUSE; clause; FINITE_SUBSET], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33;
                                                              FINITE {~~ l | l IN B1} [branch11]
                                                              proof
                                                                {~~ l | l IN B1} = IMAGE ~~ B1 [first10] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33;
                                                                FINITE (IMAGE ~~ B1) [second8] by ASM_MESON_TAC [SRESPROOF_CLAUSE; clause; FINITE_SUBSET; FINITE_IMAGE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33;
                                                              qed by SUBGOAL_THEN (parse_term "{~~l | l IN B1} = IMAGE (~~) B1") SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, first10, second8;
                                                              forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p [branch12]
                                                              proof
                                                                forall p. p IN A1 \/ (exists l. l IN B1 /\ p = ~~ l) ==> qfree p [sufficient57] by ASM_MESON_TAC
                                                                  [SRESPROOF_CLAUSE;
                                                                  clause;
                                                                  QFREE_LITERAL;
                                                                  SUBSET;
                                                                  IMAGE_FORMSUBST_CLAUSE;
                                                                  QFREE_NEGATE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33;
                                                              qed by REWRITE_TAC [IN_UNION; IN_ELIM_THM], sufficient57;
                                                              (FINITE A1 /\ FINITE {~~ l | l IN B1}) /\
                                                              (forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p) [sufficient56] by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, branch10, branch11, branch12;
                                                              FINITE (A1 UNION {~~ l | l IN B1}) /\
                                                              (forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p) /\
                                                              (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) [sufficient55] by ASM_REWRITE_TAC [FINITE_UNION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, sufficient56;
                                                            qed by MATCH_MP_TAC ISMGU_MGU, sufficient55;
                                                            resolve p A' B' instance_of
                                                            IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                            (A DIFF A1 UNION C DIFF B1)
                                                            ==> (exists cl.
                                                                     sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [second9]
                                                            proof
                                                              now [sufficient58]
                                                                assume resolve p A' B' instance_of
                                                                IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                (A DIFF A1 UNION C DIFF B1) [hyp34];
                                                                thus sresproof hyps sos
                                                                (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                (A DIFF A1 UNION C DIFF B1)) /\
                                                                resolve p A' B' instance_of
                                                                IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                (A DIFF A1 UNION C DIFF B1)
                                                                proof
                                                                  exists cl2.
                                                                      sresproof hyps sos A /\
                                                                      (sresproof hyps sos cl2 \/ cl2 IN hyps) /\
                                                                      IMAGE (formsubst (rename cl2 (FVS A))) cl2 = C /\
                                                                      A1 SUBSET A /\
                                                                      B1 SUBSET C /\
                                                                      ~(A1 = {}) /\
                                                                      ~(B1 = {}) /\
                                                                      (exists i. Unifies i (A1 UNION {~~ p | p IN B1})) /\
                                                                      mgu (A1 UNION {~~ p | p IN B1}) = mgu (A1 UNION {~~ l | l IN B1}) /\
                                                                      ~tautologous
                                                                       (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                       (A DIFF A1 UNION C DIFF B1)) [sufficient60]
                                                                  proof
                                                                    take B;
                                                                    forall i.
                                                                        resolve p A' B' =
                                                                        IMAGE (formsubst i)
                                                                        (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                        (A DIFF A1 UNION C DIFF B1))
                                                                        ==> ~tautologous
                                                                             (IMAGE (formsubst i)
                                                                             (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                             (A DIFF A1 UNION C DIFF B1))) [sufficient65]
                                                                    proof
                                                                      let i be num->term;
                                                                    qed by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33;
                                                                    (exists i.
                                                                         resolve p A' B' =
                                                                         IMAGE (formsubst i)
                                                                         (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                         (A DIFF A1 UNION C DIFF B1)))
                                                                    ==> (exists i.
                                                                             ~tautologous
                                                                              (IMAGE (formsubst i)
                                                                              (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                              (A DIFF A1 UNION C DIFF B1)))) [sufficient64] by MATCH_MP_TAC MONO_EXISTS, sufficient65;
                                                                    (exists i.
                                                                         resolve p A' B' =
                                                                         IMAGE (formsubst i)
                                                                         (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                         (A DIFF A1 UNION C DIFF B1)))
                                                                    ==> (forall i.
                                                                             tautologous
                                                                             (IMAGE (formsubst i)
                                                                             (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                             (A DIFF A1 UNION C DIFF B1))))
                                                                    ==> false [sufficient63] by REWRITE_TAC [NOT_IMP; NOT_FORALL_THM], sufficient64;
                                                                    (forall i.
                                                                         tautologous
                                                                         (IMAGE (formsubst i)
                                                                         (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                         (A DIFF A1 UNION C DIFF B1))))
                                                                    ==> false [sufficient62] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [instance_of])), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, sufficient63;
                                                                    ~tautologous
                                                                     (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                     (A DIFF A1 UNION C DIFF B1)) [sufficient61] by DISCH_THEN ((o) MP_TAC (MATCH_MP TAUTOLOGOUS_INSTANCE)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, sufficient62;
                                                                  qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, sufficient61;
                                                                  sresproof hyps sos
                                                                  (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                  (A DIFF A1 UNION C DIFF B1)) [sufficient59] by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL sresproof_RULES)), sufficient60;
                                                                qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, sufficient59;
                                                              end;
                                                            qed by DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (EXISTS_TAC (rand (concl th)))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, sufficient58;
                                                            (ismgu (A1 UNION {~~ l | l IN B1}) (mgu (A1 UNION {~~ l | l IN B1}))
                                                             ==> resolve p A' B' instance_of
                                                                 IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                                 (A DIFF A1 UNION C DIFF B1))
                                                            ==> (exists cl.
                                                                     sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient54] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, first9, second9;
                                                          qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "mgu (A1 UNION {~~ l | l IN B1})"))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, hyp29, hyp30, hyp31, hyp32, hyp33, sufficient54;
                                                        end;
                                                      qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, sufficient53;
                                                    end;
                                                  qed by DISCH_THEN
                                                    (X_CHOOSE_THEN (parse_term "A1:form->bool")
                                                       (X_CHOOSE_THEN (parse_term "B1:form->bool") MP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, sufficient52;
                                                qed by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, hyp27, first7, second7;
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
                                              ==> (exists cl.
                                                       sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient40] by DISCH_THEN
                                                (X_CHOOSE_THEN (parse_term "j:num->term") ((o) ASSUME_TAC CONJUNCT1)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, sufficient41;
                                            qed by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
                                              [FUN_EQ_THM; o_THM; I_DEF; BETA_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, hyp26, sufficient40;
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
                                          ==> (exists cl.
                                                   sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient38] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, sufficient39;
                                        qed by ASM_REWRITE_TAC [renaming], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, sufficient38;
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
                                        ==> (exists cl.
                                                 sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient37] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, first6, second5;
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
                                        ==> (exists cl.
                                                 sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [result] by MP_TAC (SPECL [parse_term "B:form->bool"; parse_term "FVS(A)"] rename), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, fold, sufficient37;
                                      qed by SUBS, definition, result;
                                    qed by MP_TAC
                                      (SPECL
                                         [parse_term "A:form->bool";
                                         parse_term "IMAGE (formsubst (rename B (FVS A))) B";
                                         parse_term "A':form->bool";
                                         parse_term "B':form->bool";
                                         parse_term "resolve p A' B'";
                                         parse_term "p:form"] LIFTING_LEMMA), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, sufficient36;
                                    sresproof hyps sos B /\ B' instance_of B \/
                                    B IN hyps /\ B' instance_of B
                                    ==> (exists cl.
                                             sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient34] by REWRITE_TAC [TAUT (parse_term "a /\\ c \\/ b /\\ c <=> (a \\/ b) /\\ c")], sufficient35;
                                    sresproof hyps sos B /\ B' instance_of B \/
                                    B IN hyps /\ (exists v. B' = IMAGE (formsubst v) B)
                                    ==> (exists cl.
                                             sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient33] by REWRITE_TAC [GSYM instance_of], sufficient34;
                                  qed by REWRITE_TAC [RIGHT_EXISTS_AND_THM], sufficient33;
                                end;
                                (exists cl.
                                     sresproof hyps sos cl /\ B' instance_of cl \/
                                     (exists v. cl IN hyps /\ B' = IMAGE (formsubst v) cl))
                                ==> (exists cl.
                                         sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient31] by DISCH_THEN (X_CHOOSE_THEN (parse_term "B:form->bool") MP_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, sufficient32;
                                (exists cl. sresproof hyps sos cl /\ B' instance_of cl) \/
                                (exists cl v. cl IN hyps /\ B' = IMAGE (formsubst v) cl)
                                ==> (exists cl.
                                         sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient30] by REWRITE_TAC [OR_EXISTS_THM], sufficient31;
                                (exists cl. sresproof hyps sos cl /\ B' instance_of cl) \/
                                (exists v cl. cl IN hyps /\ B' = IMAGE (formsubst v) cl)
                                ==> (exists cl.
                                         sresproof hyps sos cl /\ resolve p A' B' instance_of cl) [sufficient29] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [SWAP_EXISTS_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, hyp22, hyp23, hyp24, sufficient30;
                              qed by REWRITE_TAC [IN_ELIM_THM], sufficient29;
                            end;
                          qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, hyp20, hyp21, sufficient28;
                        end;
                      qed by DISCH_THEN
                        (CONJUNCTS_THEN2
                           (X_CHOOSE_THEN (parse_term "A:form->bool") STRIP_ASSUME_TAC) MP_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, sufficient27;
                    end;
                  qed by MAP_EVERY X_GEN_TAC
                    [parse_term "A':form->bool";
                    parse_term "B':form->bool";
                    parse_term "p:form"], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, sufficient26;
                end;
              qed by MATCH_MP_TAC spresproof_INDUCT, sufficient25;
              (forall cl0.
                   spresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
                   {IMAGE (formsubst v') cl | v',cl | cl IN sos}
                   cl0
                   ==> (exists cl. sresproof hyps sos cl /\ cl0 instance_of cl))
              ==> spresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
                  {IMAGE (formsubst v') cl | v',cl | cl IN sos}
                  {}
              ==> sresproof hyps sos {} [second10]
              proof
                (exists cl. sresproof hyps sos cl /\ {} instance_of cl)
                ==> sresproof hyps sos {} [sufficient67] by MESON_TAC [INSTANCE_OF_EMPTY], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14;
                (spresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
                 {IMAGE (formsubst v') cl | v',cl | cl IN sos}
                 {}
                 ==> (exists cl. sresproof hyps sos cl /\ {} instance_of cl))
                ==> spresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
                    {IMAGE (formsubst v') cl | v',cl | cl IN sos}
                    {}
                ==> sresproof hyps sos {} [sufficient66] by MATCH_MP_TAC (TAUT (parse_term "(b ==> c) ==> (a ==> b) ==> (a ==> c)")), sufficient67;
              qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "{}:form->bool"))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, sufficient66;
            qed by SUBGOAL_THEN
              (parse_term
                 "!cl0. spresproof {IMAGE (formsubst v) cl | v,cl | cl IN hyps}\n           {IMAGE (formsubst v) cl | v,cl | cl IN sos} cl0\n           ==> ?cl. sresproof hyps sos cl /\\ cl0 instance_of cl")
              MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, first5, second10;
          qed by SUBGOAL_THEN
            (parse_term
               "spresproof {IMAGE (formsubst v) cl | v,cl | cl IN hyps}\n               {IMAGE (formsubst v) cl | v,cl | cl IN sos} {}")
            MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, first4, second4;
          (exists d.
               d psatisfies
               {interp cl | cl IN
                            {IMAGE (formsubst v') c | (forall x.
                                                           v' x IN
                                                           herbase
                                                           (functions
                                                           (IMAGE interp hyps))) /\
                                                      c IN hyps /\
                                                      ~(c IN sos)}})
          ==> ~(exists d.
                    d psatisfies
                    {interp cl | cl IN
                                 {IMAGE (formsubst v') c | (forall x.
                                                                v' x IN
                                                                herbase
                                                                (functions
                                                                (IMAGE interp
                                                                hyps))) /\
                                                           c IN hyps}})
          ==> sresproof hyps sos {} [sufficient18] by REWRITE_TAC [GSYM IN_DIFF; psatisfies; GSYM psatisfiable], sufficient19;
        qed by ASM_SIMP_TAC [PSATISFIES_IMAGE_LEMMA; IMAGE_FORMSUBST_CLAUSE; IN_DIFF], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient18;
      qed by SUBGOAL_THEN
        (parse_term
           "?d. d psatisfies\n          {formsubst v p | v,p |\n               (!x. v x IN herbase (functions (IMAGE interp hyps))) /\\\n               p IN IMAGE interp (hyps DIFF sos)}")
        MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first2, second3;
      ((forall p. p IN IMAGE interp hyps ==> qfree p)
       ==> ~(exists d.
                 d psatisfies
                 {formsubst v' p | (forall x.
                                        v' x IN
                                        herbase
                                        (functions (IMAGE interp hyps))) /\
                                   p IN IMAGE interp hyps}))
      ==> sresproof hyps sos {} [sufficient4] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first, second;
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
      ==> sresproof hyps sos {} [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient4;
    qed by MP_TAC (SPEC (parse_term "IMAGE interp hyps") HERBRAND_THEOREM), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient3;
  end;
  (forall cl. cl IN hyps ==> clause cl) /\
  (forall x. x IN sos ==> x IN hyps) /\
  ~(exists M.
        interpretation (language (IMAGE interp hyps)) M /\
        ~(Dom M = ({} :term->bool)) /\
        M satisfies IMAGE interp hyps) /\
  (exists M.
       interpretation (language (IMAGE interp hyps)) M /\
       ~(Dom M = ({} :A->bool)) /\
       M satisfies IMAGE interp (hyps DIFF sos))
  ==> sresproof hyps sos {} [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [SUBSET], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence show that the given clause algorithm will find refutations.         *)
(* ------------------------------------------------------------------------- *)

let SOS_GIVEN_GENERAL = Miz3_inline.prove
 (`!used unused cl.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c) /\
        sresproof (set_of_list(used) UNION set_of_list(unused))
                  (set_of_list unused) cl
        ==> clause cl /\
            ?n cl'. cl' subsumes cl /\ cl' IN level(used,unused) n`,
  ("@binding:Logic/support.ml:830:4:SOS_GIVEN_GENERAL:0", {miz|!used unused cl.
    (!c. MEM c used ==> clause c) /\
    (!c. MEM c unused ==> clause c) /\
    sresproof (set_of_list used UNION set_of_list unused)
    (set_of_list unused)
    cl
    ==> clause cl /\
        (?n cl'. cl' subsumes cl /\ cl' IN level (used,unused) n) [1]
proof
  let used be (form->bool)list;
  !unused cl.
      (!c. MEM c used ==> clause c) /\
      (!c. MEM c unused ==> clause c) /\
      sresproof (set_of_list used UNION set_of_list unused)
      (set_of_list unused)
      cl
      ==> clause cl /\
          (?n cl'. cl' subsumes cl /\ cl' IN level (used,unused) n) [2]
  proof
    let unused be (form->bool)list;
    (!c. MEM c used ==> clause c) /\ (!c. MEM c unused ==> clause c)
    ==> (!cl.
    sresproof (set_of_list used UNION set_of_list unused)
    (set_of_list unused)
    cl
    ==> clause cl /\
       (?n cl'. cl' subsumes cl /\ cl' IN level (used,unused) n)) [3]
    proof
      assume (!c. MEM c used ==> clause c) /\
             (!c. MEM c unused ==> clause c) [4];
      !c.
          c IN set_of_list used UNION set_of_list unused /\
          c IN set_of_list unused /\
          ~tautologous c
          ==> clause c /\
              (?n cl'. cl' subsumes c /\ cl' IN level (used,unused) n) [5]
      proof
        let c be form->bool;
        ~tautologous c
        ==> c IN set_of_list unused
        ==> c IN set_of_list used UNION set_of_list unused
        ==> clause c /\
            (?n cl'. cl' subsumes c /\ cl' IN level (used,unused) n) [6]
        proof
          assume ~tautologous c [7];
          assume c IN set_of_list unused [8];
          assume c IN set_of_list used UNION set_of_list unused [9];
          clause c [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [IN_SET_OF_LIST]),4,9,8,7;
          (!cl'.
               cl' IN set_of_list unused
               ==> (?cl.
                        cl IN level (used,unused) 0 /\ cl subsumes cl'))
          ==> (?cl'. cl' subsumes c /\ cl' IN level (used,unused) 0) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,9,8,7;
          level (used,unused) 0 SUBSUMES set_of_list unused
          ==> (?cl'. cl' subsumes c /\ cl' IN level (used,unused) 0) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES; IN_UNION]),4,9,8,7,11;
          ?cl'. cl' subsumes c /\ cl' IN level (used,unused) 0 [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (Miz3_import_facts.get "@binding:Logic/given.ml:1370:4:LEVEL_0:0")))),4,9,8,7,12;
          ?n cl'. cl' subsumes c /\ cl' IN level (used,unused) n [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),4,9,8,7,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,9,8,7,10,14;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
      !c2 c1 ps1 c2' ps2 i.
          (clause c1 /\
           (?n cl'. cl' subsumes c1 /\ cl' IN level (used,unused) n)) /\
          (clause c2 /\
           (?n cl'. cl' subsumes c2 /\ cl' IN level (used,unused) n) \/
           c2 IN set_of_list used UNION set_of_list unused) /\
          IMAGE (formsubst (rename c2 (FVS c1))) c2 = c2' /\
          ps1 SUBSET c1 /\
          ps2 SUBSET c2' /\
          ~(ps1 = {}) /\
          ~(ps2 = {}) /\
          (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
          mgu (ps1 UNION {~~ p | p IN ps2}) = i /\
          ~tautologous
           (IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2))
          ==> clause
              (IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
              (?n cl'.
                   cl' subsumes
                   IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                   cl' IN level (used,unused) n) [15]
      proof
        let c2 c1 ps1 c2' ps2 be form->bool;
        let i be num->term;
        !n1.
            (?cl'. cl' subsumes c1 /\ cl' IN level (used,unused) n1)
            ==> clause c1
            ==> (clause c2 /\
                 (?n cl'.
                      cl' subsumes c2 /\ cl' IN level (used,unused) n) \/
                 c2 IN set_of_list used UNION set_of_list unused) /\
                IMAGE (formsubst (rename c2 (FVS c1))) c2 = c2' /\
                ps1 SUBSET c1 /\
                ps2 SUBSET c2' /\
                ~(ps1 = {}) /\
                ~(ps2 = {}) /\
                (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
                mgu (ps1 UNION {~~ p | p IN ps2}) = i /\
                ~tautologous
                 (IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2))
            ==> clause
                (IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
                (?n cl'.
                     cl' subsumes
                     IMAGE (formsubst i)
                     (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                     cl' IN level (used,unused) n) [16]
        proof
          let n1 be num;
          assume ?cl'. cl' subsumes c1 /\ cl' IN level (used,unused) n1 [17];
          assume clause c1 [18];
          ~tautologous
           (IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2))
          ==> mgu (ps1 UNION {~~ p | p IN ps2}) = i
          ==> (?i. Unifies i (ps1 UNION {~~ p | p IN ps2}))
          ==> ~(ps2 = {})
          ==> ~(ps1 = {})
          ==> ps2 SUBSET c2'
          ==> ps1 SUBSET c1
          ==> IMAGE (formsubst (rename c2 (FVS c1))) c2 = c2'
          ==> clause c2 /\
              (?n cl'. cl' subsumes c2 /\ cl' IN level (used,unused) n) \/
              c2 IN set_of_list used UNION set_of_list unused
          ==> clause
              (IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
              (?n cl'.
                   cl' subsumes
                   IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                   cl' IN level (used,unused) n) [19]
          proof
            assume ~tautologous
                    (IMAGE (formsubst i)
                    (c1 DIFF ps1 UNION c2' DIFF ps2)) [20];
            assume mgu (ps1 UNION {~~ p | p IN ps2}) = i [21];
            assume ?i. Unifies i (ps1 UNION {~~ p | p IN ps2}) [22];
            assume ~(ps2 = {}) [23];
            assume ~(ps1 = {}) [24];
            assume ps2 SUBSET c2' [25];
            assume ps1 SUBSET c1 [26];
            assume IMAGE (formsubst (rename c2 (FVS c1))) c2 = c2' [27];
            assume clause c2 /\
                   (?n cl'.
                        cl' subsumes c2 /\ cl' IN level (used,unused) n) \/
                   c2 IN set_of_list used UNION set_of_list unused [28];
            clause c2 /\
            (?n cl'. cl' subsumes c2 /\ cl' IN level (used,unused) n)
            ==> (?n2.
                     c2 IN set_of_list used \/
                     (?cl'.
                          cl' subsumes c2 /\
                          cl' IN level (used,unused) n2)) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,18,17,27,26,25,24,23,22,21,20;
            c2 IN set_of_list used
            ==> (?n2.
                     c2 IN set_of_list used \/
                     (?cl'.
                          cl' subsumes c2 /\
                          cl' IN level (used,unused) n2)) [30]
            proof
              assume c2 IN set_of_list used [31];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [subsumes_REFL]),4,18,17,27,26,25,24,23,22,21,20,31;
            c2 IN set_of_list unused
            ==> (?n2.
                     c2 IN set_of_list used \/
                     (?cl'.
                          cl' subsumes c2 /\
                          cl' IN level (used,unused) n2)) [32]
            proof
              assume c2 IN set_of_list unused [33];
              (!cl'.
                   cl' IN set_of_list unused
                   ==> (?cl.
                            cl IN level (used,unused) 0 /\
                            cl subsumes cl'))
              ==> c2 IN set_of_list used \/
                  (?cl'.
                       cl' subsumes c2 /\ cl' IN level (used,unused) 0) [34]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,18,17,27,26,25,24,23,22,21,20,33;
              level (used,unused) 0 SUBSUMES set_of_list unused
              ==> c2 IN set_of_list used \/
                  (?cl'.
                       cl' subsumes c2 /\ cl' IN level (used,unused) 0) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES]),4,18,17,27,26,25,24,23,22,21,20,33,34;
              c2 IN set_of_list used \/
              (?cl'. cl' subsumes c2 /\ cl' IN level (used,unused) 0) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (Miz3_import_facts.get "@binding:Logic/given.ml:1370:4:LEVEL_0:0")))),4,18,17,27,26,25,24,23,22,21,20,33,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),4,18,17,27,26,25,24,23,22,21,20,33,36;
            c2 IN set_of_list used \/ c2 IN set_of_list unused
            ==> (?n2.
                     c2 IN set_of_list used \/
                     (?cl'.
                          cl' subsumes c2 /\
                          cl' IN level (used,unused) n2)) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),4,18,17,27,26,25,24,23,22,21,20,30,32;
            c2 IN set_of_list used UNION set_of_list unused
            ==> (?n2.
                     c2 IN set_of_list used \/
                     (?cl'.
                          cl' subsumes c2 /\
                          cl' IN level (used,unused) n2)) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),4,18,17,27,26,25,24,23,22,21,20,37;
            ?n2.
                c2 IN set_of_list used \/
                (?cl'.
                     cl' subsumes c2 /\ cl' IN level (used,unused) n2) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM (DISJ_CASES_THEN MP_TAC)),4,18,17,28,27,26,25,24,23,22,21,20,29,38;
            !n2.
                c2 IN set_of_list used \/
                (?cl'.
                     cl' subsumes c2 /\ cl' IN level (used,unused) n2)
                ==> clause
                    (IMAGE (formsubst i)
                    (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
                    (?n cl'.
                         cl' subsumes
                         IMAGE (formsubst i)
                         (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                         cl' IN level (used,unused) n) [40]
            proof
              let n2 be num;
              assume c2 IN set_of_list used \/
                     (?cl'.
                          cl' subsumes c2 /\
                          cl' IN level (used,unused) n2) [41];
              ?cl1.
                  cl1 subsumes c1 /\
                  cl1 IN level (used,unused) (n1 + n2) [42] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/given.ml:1416:4:level_MONO_SUBSET:0";
  SUBSET;
  LE_ADD]),4,18,17,28,27,26,25,24,23,22,21,20,41;
              c2 IN set_of_list used
              ==> (?cl2.
                       cl2 subsumes c2 /\
                       (cl2 = c2 /\ c2 IN set_of_list used \/
                        cl2 IN level (used,unused) (n1 + n2))) [43]
              proof
                assume c2 IN set_of_list used [44];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [subsumes_REFL;
  Miz3_import_facts.get "@binding:Logic/given.ml:1416:4:level_MONO_SUBSET:0";
  SUBSET;
  ARITH_RULE (parse_term "n <= m + n:num")]),4,18,17,28,27,26,25,24,23,22,21,20,44;
              !cl'.
                  cl' IN level (used,unused) n2
                  ==> cl' subsumes c2
                  ==> (?cl2.
                           cl2 subsumes c2 /\
                           (cl2 = c2 /\ c2 IN set_of_list used \/
                            cl2 IN level (used,unused) (n1 + n2))) [45]
              proof
                let cl' be form->bool;
                assume cl' IN level (used,unused) n2 [46];
                assume cl' subsumes c2 [47];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [subsumes_REFL;
  Miz3_import_facts.get "@binding:Logic/given.ml:1416:4:level_MONO_SUBSET:0";
  SUBSET;
  ARITH_RULE (parse_term "n <= m + n:num")]),4,18,17,28,27,26,25,24,23,22,21,20,47,46;
              c2 IN set_of_list used \/
              (?cl'. cl' subsumes c2 /\ cl' IN level (used,unused) n2)
              ==> (?cl2.
                       cl2 subsumes c2 /\
                       (cl2 = c2 /\ c2 IN set_of_list used \/
                        cl2 IN level (used,unused) (n1 + n2))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,18,17,28,27,26,25,24,23,22,21,20,43,45;
              ?cl2.
                  cl2 subsumes c2 /\
                  (cl2 = c2 /\ c2 IN set_of_list used \/
                   cl2 IN level (used,unused) (n1 + n2)) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "c2 IN set_of_list used \\/\n      (?cl'. cl' subsumes c2 /\\ cl' IN level (used,unused) n2)")),4,18,17,28,27,26,25,24,23,22,21,20,41,48;
              (?cl1.
                   cl1 subsumes c1 /\
                   cl1 IN level (used,unused) (n1 + n2)) /\
              (?cl2.
                   cl2 subsumes c2 /\
                   (cl2 = c2 /\ c2 IN set_of_list used \/
                    cl2 IN level (used,unused) (n1 + n2))) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,42,49;
              ?cl1 cl2.
                  (cl1 subsumes c1 /\
                   cl1 IN level (used,unused) (n1 + n2)) /\
                  cl2 subsumes c2 /\
                  (cl2 = c2 /\ c2 IN set_of_list used \/
                   cl2 IN level (used,unused) (n1 + n2)) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM]),4,18,17,28,27,26,25,24,23,22,21,20,41,50;
              ?cl1 cl2.
                  cl1 subsumes c1 /\
                  cl2 subsumes c2 /\
                  cl1 IN level (used,unused) (n1 + n2) /\
                  (cl2 = c2 /\ c2 IN set_of_list used \/
                   cl2 IN level (used,unused) (n1 + n2)) [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> (a /\\ c) /\\ (b /\\ d)")]),4,18,17,28,27,26,25,24,23,22,21,20,41,51;
              ?n cl1 cl2.
                  cl1 subsumes c1 /\
                  cl2 subsumes c2 /\
                  cl1 IN level (used,unused) n /\
                  (cl2 = c2 /\ c2 IN set_of_list used \/
                   cl2 IN level (used,unused) n) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n1 + n2:num")),4,18,17,28,27,26,25,24,23,22,21,20,41,52;
              !cl1 cl2 n.
                  cl1 subsumes c1 /\
                  cl2 subsumes c2 /\
                  cl1 IN level (used,unused) n /\
                  (cl2 = c2 /\ c2 IN set_of_list used \/
                   cl2 IN level (used,unused) n)
                  ==> clause
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
                      (?n cl'.
                           cl' subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                           cl' IN level (used,unused) n) [54]
              proof
                let cl1 cl2 be form->bool;
                let n be num;
                clause c2 [55]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_SET_OF_LIST; IN_UNION]),4,18,17,28,27,26,25,24,23,22,21,20,41;
                clause c2
                ==> cl1 subsumes c1 /\
                    cl2 subsumes c2 /\
                    cl1 IN level (used,unused) n /\
                    (cl2 = c2 /\ c2 IN set_of_list used \/
                     cl2 IN level (used,unused) n)
                ==> clause
                    (IMAGE (formsubst i)
                    (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
                    (?n cl'.
                         cl' subsumes
                         IMAGE (formsubst i)
                         (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                         cl' IN level (used,unused) n) [56]
                proof
                  assume clause c2 [57];
                  clause
                  (IMAGE (formsubst i)
                  (c1 DIFF ps1 UNION c2' DIFF ps2)) [58]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE; CLAUSE_UNION; CLAUSE_DIFF]),4,18,17,28,27,26,25,24,23,22,21,20,41,57;
                  clause
                  (IMAGE (formsubst i)
                  (c1 DIFF ps1 UNION c2' DIFF ps2))
                  ==> cl1 subsumes c1 /\
                      cl2 subsumes c2 /\
                      cl1 IN level (used,unused) n /\
                      (cl2 = c2 /\ c2 IN set_of_list used \/
                       cl2 IN level (used,unused) n)
                  ==> (?n cl'.
                           cl' subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                           cl' IN level (used,unused) n) [59]
                  proof
                    assume clause
                           (IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2)) [60];
                    c2 IN set_of_list used
                    ==> cl2 = c2
                    ==> cl1 IN level (used,unused) n
                    ==> cl2 subsumes c2
                    ==> cl1 subsumes c1
                    ==> (?n cl'.
                             cl' subsumes
                             IMAGE (formsubst i)
                             (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                             cl' IN level (used,unused) n) [61]
                    proof
                      assume c2 IN set_of_list used [62];
                      assume cl2 = c2 [63];
                      assume cl1 IN level (used,unused) n [64];
                      assume cl2 subsumes c2 [65];
                      assume cl1 subsumes c1 [66];
                      clause cl1 [67]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/given.ml:1401:4:level_CLAUSE:0"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62;
                      ps1 SUBSET c1 /\
                      ps2 SUBSET c2' /\
                      ~(ps1 = {}) /\
                      ~(ps2 = {}) /\
                      (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2) =
                      IMAGE
                      (formsubst (mgu (ps1 UNION {~~ p | p IN ps2})))
                      (c1 DIFF ps1 UNION c2' DIFF ps2) [68]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62;
                      ps1 SUBSET c1 /\
                      ps2 SUBSET c2' /\
                      ~(ps1 = {}) /\
                      ~(ps2 = {}) /\
                      (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
                      (let i' = mgu (ps1 UNION {~~ p | p IN ps2}) in
                       IMAGE (formsubst i)
                       (c1 DIFF ps1 UNION c2' DIFF ps2) =
                       IMAGE (formsubst i')
                       (c1 DIFF ps1 UNION c2' DIFF ps2)) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,68;
                      ?ps1' ps2'.
                          ps1' SUBSET c1 /\
                          ps2' SUBSET c2' /\
                          ~(ps1' = {}) /\
                          ~(ps2' = {}) /\
                          (?i.
                               Unifies i
                               (ps1' UNION {~~ p | p IN ps2'})) /\
                          (let i' = mgu (ps1' UNION {~~ p | p IN ps2'}) in
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) =
                           IMAGE (formsubst i')
                           (c1 DIFF ps1' UNION c2' DIFF ps2')) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "ps1:form->bool"; parse_term "ps2:form->bool"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,69;
                      let cl2' = c2' in
                      ?ps1' ps2'.
                          ps1' SUBSET c1 /\
                          ps2' SUBSET cl2' /\
                          ~(ps1' = {}) /\
                          ~(ps2' = {}) /\
                          (?i.
                               Unifies i
                               (ps1' UNION {~~ p | p IN ps2'})) /\
                          (let i' = mgu (ps1' UNION {~~ p | p IN ps2'}) in
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) =
                           IMAGE (formsubst i')
                           (c1 DIFF ps1' UNION cl2' DIFF ps2')) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,70;
                      isaresolvent
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2))
                      (c1,c2) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [isaresolvent]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,71;
                      clause cl1 /\
                      isaresolvent
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2))
                      (c1,c2) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,67,72;
                      clause c1 /\
                      clause cl1 /\
                      clause c2 /\
                      cl1 subsumes c1 /\
                      isaresolvent
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2))
                      (c1,c2) [74]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,73;
                      cl1 subsumes
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2)
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [75]
                      proof
                        assume cl1 subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) [76];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,76;
                      !r.
                          r subsumes
                          IMAGE (formsubst i)
                          (c1 DIFF ps1 UNION c2' DIFF ps2)
                          ==> isaresolvent r (cl1,c2)
                          ==> (?n cl'.
                                   cl' subsumes
                                   IMAGE (formsubst i)
                                   (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                   cl' IN level (used,unused) n) [77]
                      proof
                        let r be form->bool;
                        assume r subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) [78];
                        assume isaresolvent r (cl1,c2) [79];
                        cl1 IN level (used,unused) n /\
                        c2 IN
                        set_of_list used UNION level (used,unused) n /\
                        isaresolvent r (cl1,c2) [80]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_UNION]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78;
                        ?c1 c2.
                            c1 IN level (used,unused) n /\
                            c2 IN
                            set_of_list used UNION
                            level (used,unused) n /\
                            isaresolvent r (c1,c2) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "cl1:form->bool"; parse_term "c2:form->bool"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78,80;
                        ~tautologous r [82]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [TAUTOLOGOUS_INSTANCE; SUBSET_TAUT; subsumes]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78;
                        (?c1 c2.
                             c1 IN level (used,unused) n /\
                             c2 IN
                             set_of_list used UNION
                             level (used,unused) n /\
                             isaresolvent r (c1,c2)) /\
                        ~tautologous r [83]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78,81,82;
                        (?cl.
                             cl IN level (used,unused) (SUC n) /\
                             cl subsumes r)
                        ==> (?cl'.
                                 cl' subsumes
                                 IMAGE (formsubst i)
                                 (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                 cl' IN level (used,unused) (SUC n)) [84]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [subsumes_TRANS;
  Miz3_import_facts.get "@binding:Logic/given.ml:1401:4:level_CLAUSE:0"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78;
                        ((?c1 c2.
                              c1 IN level (used,unused) n /\
                              c2 IN
                              set_of_list used UNION
                              level (used,unused) n /\
                              isaresolvent r (c1,c2)) /\
                         ~tautologous r
                         ==> (?cl.
                                  cl IN level (used,unused) (SUC n) /\
                                  cl subsumes r))
                        ==> (?cl'.
                                 cl' subsumes
                                 IMAGE (formsubst i)
                                 (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                 cl' IN level (used,unused) (SUC n)) [85]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78,83,84;
                        (!cl'.
                             (?c1 c2.
                                  c1 IN level (used,unused) n /\
                                  c2 IN
                                  set_of_list used UNION
                                  level (used,unused) n /\
                                  isaresolvent cl' (c1,c2)) /\
                             ~tautologous cl'
                             ==> (?cl.
                                      cl IN level (used,unused) (SUC n) /\
                                      cl subsumes cl'))
                        ==> (?cl'.
                                 cl' subsumes
                                 IMAGE (formsubst i)
                                 (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                 cl' IN level (used,unused) (SUC n)) [86]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "r:form->bool")))),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78,85;
                        level (used,unused) (SUC n) SUBSUMES
                        allntresolvents (level (used,unused) n)
                        (set_of_list used UNION level (used,unused) n)
                        ==> (?cl'.
                                 cl' subsumes
                                 IMAGE (formsubst i)
                                 (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                 cl' IN level (used,unused) (SUC n)) [87]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES; allntresolvents; IN_ELIM_THM; allresolvents]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78,86;
                        ?cl'.
                            cl' subsumes
                            IMAGE (formsubst i)
                            (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                            cl' IN level (used,unused) (SUC n) [88]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (MATCH_MP
        (Miz3_import_facts.get "@binding:Logic/given.ml:1381:4:LEVEL_STEP:0")))),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78,87;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC n")),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,79,78,88;
                      (?r'.
                           isaresolvent r' (cl1,c2) /\
                           r' subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2))
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [89]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:form->bool") STRIP_ASSUME_TAC)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,77;
                      cl1 subsumes
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2) \/
                      (?r'.
                           isaresolvent r' (cl1,c2) /\
                           r' subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2))
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [90]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,75,89;
                      (clause c1 /\
                       clause cl1 /\
                       clause c2 /\
                       cl1 subsumes c1 /\
                       isaresolvent
                       (IMAGE (formsubst i)
                       (c1 DIFF ps1 UNION c2' DIFF ps2))
                       (c1,c2)
                       ==> cl1 subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) \/
                           (?r'.
                                isaresolvent r' (cl1,c2) /\
                                r' subsumes
                                IMAGE (formsubst i)
                                (c1 DIFF ps1 UNION c2' DIFF ps2)))
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [91]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,74,90;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "c1:form->bool";
     parse_term "cl1:form->bool";
     parse_term "c2:form->bool";
     parse_term "IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2)"]
     ISARESOLVENT_SUBSUME_L)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,66,65,64,63,62,91;
                    cl2 IN level (used,unused) n
                    ==> cl1 IN level (used,unused) n
                    ==> cl2 subsumes c2
                    ==> cl1 subsumes c1
                    ==> (?n cl'.
                             cl' subsumes
                             IMAGE (formsubst i)
                             (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                             cl' IN level (used,unused) n) [92]
                    proof
                      assume cl2 IN level (used,unused) n [93];
                      assume cl1 IN level (used,unused) n [94];
                      assume cl2 subsumes c2 [95];
                      assume cl1 subsumes c1 [96];
                      clause cl1 [97]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/given.ml:1401:4:level_CLAUSE:0"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93;
                      clause cl2 [98]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [Miz3_import_facts.get "@binding:Logic/given.ml:1401:4:level_CLAUSE:0"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93;
                      ps1 SUBSET c1 /\
                      ps2 SUBSET c2' /\
                      ~(ps1 = {}) /\
                      ~(ps2 = {}) /\
                      (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2) =
                      IMAGE
                      (formsubst (mgu (ps1 UNION {~~ p | p IN ps2})))
                      (c1 DIFF ps1 UNION c2' DIFF ps2) [99]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93;
                      ps1 SUBSET c1 /\
                      ps2 SUBSET c2' /\
                      ~(ps1 = {}) /\
                      ~(ps2 = {}) /\
                      (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
                      (let i' = mgu (ps1 UNION {~~ p | p IN ps2}) in
                       IMAGE (formsubst i)
                       (c1 DIFF ps1 UNION c2' DIFF ps2) =
                       IMAGE (formsubst i')
                       (c1 DIFF ps1 UNION c2' DIFF ps2)) [100]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,99;
                      ?ps1' ps2'.
                          ps1' SUBSET c1 /\
                          ps2' SUBSET c2' /\
                          ~(ps1' = {}) /\
                          ~(ps2' = {}) /\
                          (?i.
                               Unifies i
                               (ps1' UNION {~~ p | p IN ps2'})) /\
                          (let i' = mgu (ps1' UNION {~~ p | p IN ps2'}) in
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) =
                           IMAGE (formsubst i')
                           (c1 DIFF ps1' UNION c2' DIFF ps2')) [101]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "ps1:form->bool"; parse_term "ps2:form->bool"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,100;
                      let cl2' = c2' in
                      ?ps1' ps2'.
                          ps1' SUBSET c1 /\
                          ps2' SUBSET cl2' /\
                          ~(ps1' = {}) /\
                          ~(ps2' = {}) /\
                          (?i.
                               Unifies i
                               (ps1' UNION {~~ p | p IN ps2'})) /\
                          (let i' = mgu (ps1' UNION {~~ p | p IN ps2'}) in
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) =
                           IMAGE (formsubst i')
                           (c1 DIFF ps1' UNION cl2' DIFF ps2')) [102]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,101;
                      isaresolvent
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2))
                      (c1,c2) [103]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [isaresolvent]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,102;
                      clause cl2 /\
                      isaresolvent
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2))
                      (c1,c2) [104]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,98,103;
                      clause cl1 /\
                      clause cl2 /\
                      isaresolvent
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2))
                      (c1,c2) [105]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,97,104;
                      clause c1 /\
                      clause cl1 /\
                      clause c2 /\
                      clause cl2 /\
                      cl1 subsumes c1 /\
                      cl2 subsumes c2 /\
                      isaresolvent
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2))
                      (c1,c2) [106]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,105;
                      cl1 subsumes
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2)
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [107]
                      proof
                        assume cl1 subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) [108];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,108;
                      cl2 subsumes
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2)
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [109]
                      proof
                        assume cl2 subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) [110];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,110;
                      !r.
                          r subsumes
                          IMAGE (formsubst i)
                          (c1 DIFF ps1 UNION c2' DIFF ps2)
                          ==> isaresolvent r (cl1,cl2)
                          ==> (?n cl'.
                                   cl' subsumes
                                   IMAGE (formsubst i)
                                   (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                   cl' IN level (used,unused) n) [111]
                      proof
                        let r be form->bool;
                        assume r subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) [112];
                        assume isaresolvent r (cl1,cl2) [113];
                        cl1 IN level (used,unused) n /\
                        cl2 IN
                        set_of_list used UNION level (used,unused) n /\
                        isaresolvent r (cl1,cl2) [114]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_UNION]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112;
                        ?c1 c2.
                            c1 IN level (used,unused) n /\
                            c2 IN
                            set_of_list used UNION
                            level (used,unused) n /\
                            isaresolvent r (c1,c2) [115]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "cl1:form->bool"; parse_term "cl2:form->bool"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112,114;
                        ~tautologous r [116]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [TAUTOLOGOUS_INSTANCE; SUBSET_TAUT; subsumes]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112;
                        (?c1 c2.
                             c1 IN level (used,unused) n /\
                             c2 IN
                             set_of_list used UNION
                             level (used,unused) n /\
                             isaresolvent r (c1,c2)) /\
                        ~tautologous r [117]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112,115,116;
                        (?cl.
                             cl IN level (used,unused) (SUC n) /\
                             cl subsumes r)
                        ==> (?cl'.
                                 cl' subsumes
                                 IMAGE (formsubst i)
                                 (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                 cl' IN level (used,unused) (SUC n)) [118]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [subsumes_TRANS;
  Miz3_import_facts.get "@binding:Logic/given.ml:1401:4:level_CLAUSE:0"]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112;
                        ((?c1 c2.
                              c1 IN level (used,unused) n /\
                              c2 IN
                              set_of_list used UNION
                              level (used,unused) n /\
                              isaresolvent r (c1,c2)) /\
                         ~tautologous r
                         ==> (?cl.
                                  cl IN level (used,unused) (SUC n) /\
                                  cl subsumes r))
                        ==> (?cl'.
                                 cl' subsumes
                                 IMAGE (formsubst i)
                                 (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                 cl' IN level (used,unused) (SUC n)) [119]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112,117,118;
                        (!cl'.
                             (?c1 c2.
                                  c1 IN level (used,unused) n /\
                                  c2 IN
                                  set_of_list used UNION
                                  level (used,unused) n /\
                                  isaresolvent cl' (c1,c2)) /\
                             ~tautologous cl'
                             ==> (?cl.
                                      cl IN level (used,unused) (SUC n) /\
                                      cl subsumes cl'))
                        ==> (?cl'.
                                 cl' subsumes
                                 IMAGE (formsubst i)
                                 (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                 cl' IN level (used,unused) (SUC n)) [120]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "r:form->bool")))),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112,119;
                        level (used,unused) (SUC n) SUBSUMES
                        allntresolvents (level (used,unused) n)
                        (set_of_list used UNION level (used,unused) n)
                        ==> (?cl'.
                                 cl' subsumes
                                 IMAGE (formsubst i)
                                 (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                                 cl' IN level (used,unused) (SUC n)) [121]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES; allntresolvents; IN_ELIM_THM; allresolvents]),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112,120;
                        ?cl'.
                            cl' subsumes
                            IMAGE (formsubst i)
                            (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                            cl' IN level (used,unused) (SUC n) [122]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (MATCH_MP
        (Miz3_import_facts.get "@binding:Logic/given.ml:1381:4:LEVEL_STEP:0")))),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112,121;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC n")),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,113,112,122;
                      (?r'.
                           isaresolvent r' (cl1,cl2) /\
                           r' subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2))
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [123]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:form->bool") STRIP_ASSUME_TAC)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,111;
                      cl2 subsumes
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2) \/
                      (?r'.
                           isaresolvent r' (cl1,cl2) /\
                           r' subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2))
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [124]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,109,123;
                      cl1 subsumes
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2) \/
                      cl2 subsumes
                      IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2) \/
                      (?r'.
                           isaresolvent r' (cl1,cl2) /\
                           r' subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2))
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [125]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,107,124;
                      (clause c1 /\
                       clause cl1 /\
                       clause c2 /\
                       clause cl2 /\
                       cl1 subsumes c1 /\
                       cl2 subsumes c2 /\
                       isaresolvent
                       (IMAGE (formsubst i)
                       (c1 DIFF ps1 UNION c2' DIFF ps2))
                       (c1,c2)
                       ==> cl1 subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) \/
                           cl2 subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) \/
                           (?r'.
                                isaresolvent r' (cl1,cl2) /\
                                r' subsumes
                                IMAGE (formsubst i)
                                (c1 DIFF ps1 UNION c2' DIFF ps2)))
                      ==> (?n cl'.
                               cl' subsumes
                               IMAGE (formsubst i)
                               (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                               cl' IN level (used,unused) n) [126]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,106,125;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "c1:form->bool";
     parse_term "cl1:form->bool";
     parse_term "c2:form->bool";
     parse_term "cl2:form->bool";
     parse_term "IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2)"]
     ISARESOLVENT_SUBSUME)),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,96,95,94,93,126;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,60,61,92;
                  clause
                  (IMAGE (formsubst i)
                  (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
                  (clause
                   (IMAGE (formsubst i)
                   (c1 DIFF ps1 UNION c2' DIFF ps2))
                   ==> cl1 subsumes c1 /\
                       cl2 subsumes c2 /\
                       cl1 IN level (used,unused) n /\
                       (cl2 = c2 /\ c2 IN set_of_list used \/
                        cl2 IN level (used,unused) n)
                   ==> (?n cl'.
                            cl' subsumes
                            IMAGE (formsubst i)
                            (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                            cl' IN level (used,unused) n)) [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,57,58,59;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> c ==> b) ==> c ==> a /\\ b"))),4,18,17,28,27,26,25,24,23,22,21,20,41,57,127;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause c2") ASSUME_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,55,56;
              !n cl1 cl2.
                  cl1 subsumes c1 /\
                  cl2 subsumes c2 /\
                  cl1 IN level (used,unused) n /\
                  (cl2 = c2 /\ c2 IN set_of_list used \/
                   cl2 IN level (used,unused) n)
                  ==> clause
                      (IMAGE (formsubst i)
                      (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
                      (?n cl'.
                           cl' subsumes
                           IMAGE (formsubst i)
                           (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                           cl' IN level (used,unused) n) [128] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "n:num";
  parse_term "cl1:form->bool";
  parse_term "cl2:form->bool"]),4,18,17,28,27,26,25,24,23,22,21,20,41,54;
              (?n cl1 cl2.
                   cl1 subsumes c1 /\
                   cl2 subsumes c2 /\
                   cl1 IN level (used,unused) n /\
                   (cl2 = c2 /\ c2 IN set_of_list used \/
                    cl2 IN level (used,unused) n))
              ==> clause
                  (IMAGE (formsubst i)
                  (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
                  (?n cl'.
                       cl' subsumes
                       IMAGE (formsubst i)
                       (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                       cl' IN level (used,unused) n) [129]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,18,17,28,27,26,25,24,23,22,21,20,41,128;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?n cl1 cl2. cl1 subsumes c1 /\\ cl2 subsumes c2 /\\\n                cl1 IN level(used,unused) n /\\\n                ((cl2 = c2) /\\ c2 IN set_of_list(used) \\/\n                 cl2 IN level(used,unused) n)")
  MP_TAC),4,18,17,28,27,26,25,24,23,22,21,20,41,53,129;
            (?n2.
                 c2 IN set_of_list used \/
                 (?cl'.
                      cl' subsumes c2 /\ cl' IN level (used,unused) n2))
            ==> clause
                (IMAGE (formsubst i) (c1 DIFF ps1 UNION c2' DIFF ps2)) /\
                (?n cl'.
                     cl' subsumes
                     IMAGE (formsubst i)
                     (c1 DIFF ps1 UNION c2' DIFF ps2) /\
                     cl' IN level (used,unused) n) [130]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "n2:num"))),4,18,17,28,27,26,25,24,23,22,21,20,40;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?n2. c2 IN set_of_list(used) \\/\n         ?cl'. cl' subsumes c2 /\\ (cl' IN level (used,unused) n2)")
  MP_TAC),4,18,17,28,27,26,25,24,23,22,21,20,39,130;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),4,18,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC (parse_term "n1:num"))) MP_TAC)),4,16;
      !cl1 cl2 cl2' ps1 ps2 i.
          (clause cl1 /\
           (?n cl'. cl' subsumes cl1 /\ cl' IN level (used,unused) n)) /\
          (clause cl2 /\
           (?n cl'. cl' subsumes cl2 /\ cl' IN level (used,unused) n) \/
           cl2 IN set_of_list used UNION set_of_list unused) /\
          IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
          ps1 SUBSET cl1 /\
          ps2 SUBSET cl2' /\
          ~(ps1 = {}) /\
          ~(ps2 = {}) /\
          (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
          mgu (ps1 UNION {~~ p | p IN ps2}) = i /\
          ~tautologous
           (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2))
          ==> clause
              (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)) /\
              (?n cl'.
                   cl' subsumes
                   IMAGE (formsubst i)
                   (cl1 DIFF ps1 UNION cl2' DIFF ps2) /\
                   cl' IN level (used,unused) n) [131] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "c1:form->bool";
  parse_term "c2:form->bool";
  parse_term "c2':form->bool";
  parse_term "ps1:form->bool";
  parse_term "ps2:form->bool";
  parse_term "i:num->term"]),4,15;
      (!c.
           c IN set_of_list used UNION set_of_list unused /\
           c IN set_of_list unused /\
           ~tautologous c
           ==> clause c /\
               (?n cl'. cl' subsumes c /\ cl' IN level (used,unused) n)) /\
      (!cl1 cl2 cl2' ps1 ps2 i.
           (clause cl1 /\
            (?n cl'. cl' subsumes cl1 /\ cl' IN level (used,unused) n)) /\
           (clause cl2 /\
            (?n cl'. cl' subsumes cl2 /\ cl' IN level (used,unused) n) \/
            cl2 IN set_of_list used UNION set_of_list unused) /\
           IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
           ps1 SUBSET cl1 /\
           ps2 SUBSET cl2' /\
           ~(ps1 = {}) /\
           ~(ps2 = {}) /\
           (?i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
           mgu (ps1 UNION {~~ p | p IN ps2}) = i /\
           ~tautologous
            (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2))
           ==> clause
               (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)) /\
               (?n cl'.
                    cl' subsumes
                    IMAGE (formsubst i)
                    (cl1 DIFF ps1 UNION cl2' DIFF ps2) /\
                    cl' IN level (used,unused) n)) [132]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,5,131;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC sresproof_INDUCT),4,132;
    !cl.
    (!c. MEM c used ==> clause c) /\ (!c. MEM c unused ==> clause c)
    ==> sresproof (set_of_list used UNION set_of_list unused)
    (set_of_list unused)
    cl
    ==> clause cl /\
    (?n cl'. cl' subsumes cl /\ cl' IN level (used,unused) n) [133]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c ==> d <=> a /\\ b ==> c ==> d")]),133;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let SUBSUMES_EMPTY = Miz3_inline.prove
 (`!c. (c subsumes {}) = (c = {})`,
  ("@binding:Logic/support.ml:943:4:SUBSUMES_EMPTY:0", {miz|!(c:form->bool). ((c:form->bool) subsumes {}) = (c:form->bool) = {} [1]
proof
  !(c:form->bool).
      (?(i:num->term).
           !(x:form).
               ~(?(x':form).
                     (x:form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (x':form) /\
                     (x':form) IN (c:form->bool))) =
      (!(x:form). ~((x:form) IN (c:form->bool))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [subsumes; IN_IMAGE; NOT_IN_EMPTY; EXTENSION; SUBSET]),2;
|miz}));;

let SOS_GIVEN = Miz3_inline.prove
 (`!used unused.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c) /\
        sresproof (set_of_list(used) UNION set_of_list(unused))
                  (set_of_list unused) {}
        ==> ?n. {} IN level(used,unused) n`,
  ("@binding:Logic/support.ml:948:4:SOS_GIVEN:0", {miz|forall used unused.
    (forall c. MEM c used ==> clause c) /\
    (forall c. MEM c unused ==> clause c) /\
    sresproof (set_of_list used UNION set_of_list unused)
    (set_of_list unused)
    {}
    ==> (exists n. {} IN level (used,unused) n)
proof
  let used unused be (form->bool)list;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP SOS_GIVEN_GENERAL)) THEN SIMP_TAC [SUBSUMES_EMPTY; UNWIND_THM2]);
|miz}));;

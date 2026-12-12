(* ========================================================================= *)
(* Prolog-style backchaining for definite and Horn clauses.                  *)
(* ========================================================================= *)

let SATISFIES_IMAGE = Miz3_inline.prove
 (`M satisfies (IMAGE f s) <=>
   !x v. valuation(M) v /\ x IN s ==> holds M v (f x)`,
  ("@binding:Logic/prolog.ml:5:4:SATISFIES_IMAGE:0", {miz|parameter s be ?241207->bool;
parameter M be (?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool);
parameter f be ?241207->form;
((M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)) satisfies
 (IMAGE:(?241207->form)->(?241207->bool)->form->bool) (f:?241207->form)
 (s:?241207->bool)) =
(!(x:?241207) (v:num->?241180).
     (valuation:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->bool)
     (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
     (v:num->?241180) /\
     (x:?241207) IN (s:?241207->bool)
     ==> (holds:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->form->bool)
         (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
         (v:num->?241180)
         ((f:?241207->form) (x:?241207))) [1]
proof
  (!(v:num->?241180) (p:form).
       (valuation:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->bool)
       (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
       (v:num->?241180) /\
       (?(x:?241207).
            (p:form) = (f:?241207->form) (x:?241207) /\
            (x:?241207) IN (s:?241207->bool))
       ==> (holds:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->form->bool)
           (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
           (v:num->?241180)
           (p:form)) =
  (!(x:?241207) (v:num->?241180).
       (valuation:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->bool)
       (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
       (v:num->?241180) /\
       (x:?241207) IN (s:?241207->bool)
       ==> (holds:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->form->bool)
           (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
           (v:num->?241180)
           ((f:?241207->form) (x:?241207))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; IN_IMAGE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definitions of definite and Horn clauses.                                 *)
(* ------------------------------------------------------------------------- *)

let definite = new_definition
  `definite(cl) <=> clause(cl) /\ (CARD {p | p IN cl /\ positive p} = 1)`;;

let horn = new_definition
  `horn(cl) <=> clause(cl) /\ CARD {p | p IN cl /\ positive p} <= 1`;;

(* ------------------------------------------------------------------------- *)
(* Trivially, definite is a special case of Horn.                            *)
(* ------------------------------------------------------------------------- *)

let DEFINITE_IMP_HORN = Miz3_inline.prove
 (`!cl. definite(cl) ==> horn(cl)`,
  ("@binding:Logic/prolog.ml:24:4:DEFINITE_IMP_HORN:0", {miz|forall cl. definite cl ==> horn cl by SIMP_TAC [definite; horn; LE_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show first how to reduce the Horn case to the definite case.              *)
(* ------------------------------------------------------------------------- *)

let falsify = new_definition
  `falsify ff cl = if definite(cl) then cl else ff INSERT cl`;;

let FALSIFY_FINITE = Miz3_inline.prove
 (`FINITE(cl) ==> FINITE(falsify ff cl)`,
  ("@binding:Logic/prolog.ml:35:4:FALSIFY_FINITE:0", {miz|parameter ff be form;
parameter cl be form->bool;
FINITE cl ==> FINITE (falsify ff cl) [1]
proof
  definite cl ==> FINITE cl ==> FINITE cl [2]
  proof
    assume definite cl [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [FINITE_RULES]),3;
  ~definite cl ==> FINITE cl ==> FINITE (ff INSERT cl) [4]
  proof
    assume ~definite cl [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [FINITE_RULES]),5;
  FINITE cl ==> FINITE (if definite cl then cl else ff INSERT cl) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [falsify]),6;
|miz}));;

let FALSIFY_DEFINITE = Miz3_inline.prove
 (`horn(cl) ==> definite(falsify (Atom P args) cl)`,
  ("@binding:Logic/prolog.ml:40:4:FALSIFY_DEFINITE:0", {miz|parameter P be num;
parameter args be (term)list;
parameter cl be form->bool;
horn cl ==> definite (falsify (Atom P args) cl) [1]
proof
  definite cl ==> horn cl ==> T [2]
  proof
    assume definite cl [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~definite cl ==> horn cl ==> definite (Atom P args INSERT cl) [4]
  proof
    assume ~definite cl [5];
    clause cl
    ==> ~(clause cl /\ CARD {p | p IN cl /\ positive p} = 1)
    ==> clause cl /\ CARD {p | p IN cl /\ positive p} <= 1
    ==> clause (Atom P args INSERT cl) /\
    CARD {p | p IN Atom P args INSERT cl /\ positive p} = 1 [6]
    proof
      assume clause cl [7];
      ~(CARD {p | p IN cl /\ positive p} = 1)
      ==> CARD {p | p IN cl /\ positive p} <= 1
      ==> clause (Atom P args INSERT cl) /\
          CARD {p | p IN Atom P args INSERT cl /\ positive p} = 1 [8]
      proof
        assume ~(CARD {p | p IN cl /\ positive p} = 1) [9];
        ~(?q. Atom P args = Not q) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [Not_DEF; form_DISTINCT]),7,9;
        positive (Atom P args) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [positive; negative; ATOM]),7,9,10;
        !x.
            ((x = Atom P args \/ x IN cl) /\ positive x) =
            (x = Atom P args \/ x IN cl /\ positive x) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "positive(Atom P args)") (fun th -> MESON_TAC [th])),7,9,11;
        {p | p IN Atom P args INSERT cl /\ positive p} =
        Atom P args INSERT {p | p IN cl /\ positive p} [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT]),7,9,12;
        CARD {p | p IN cl /\ positive p} <= 1
        ==> clause (Atom P args INSERT cl) /\
            CARD (Atom P args INSERT {p | p IN cl /\ positive p}) = 1 [14]
        proof
          assume CARD {p | p IN cl /\ positive p} <= 1 [15];
          FINITE cl /\ (!p. p = Atom P args \/ p IN cl ==> literal p) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [clause; literal; ATOM]),7,9,15;
          clause (Atom P args INSERT cl) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [clause; IN_INSERT; FINITE_INSERT]),7,9,15,16;
          FINITE cl [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [clause]),7,9,15;
          FINITE cl /\ {p | p IN cl /\ positive p} SUBSET cl [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM]),7,9,15,18;
          ?t. FINITE t /\ {p | p IN cl /\ positive p} SUBSET t [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "cl:form->bool")),7,9,15,19;
          FINITE {p | p IN cl /\ positive p} [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),7,9,15,20;
          FINITE {p | p IN cl /\ positive p}
          ==> CARD (Atom P args INSERT {p | p IN cl /\ positive p}) = 1 [22]
          proof
            assume FINITE {p | p IN cl /\ positive p} [23];
            Atom P args IN {p | p IN cl /\ positive p}
            ==> CARD {p | p IN cl /\ positive p} = 1 [24]
            proof
              assume Atom P args IN {p | p IN cl /\ positive p} [25];
              CARD {p | p IN cl /\ positive p} <= 1 /\
              ~(CARD {p | p IN cl /\ positive p} = 1) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),7,9,15,23;
              CARD {p | p IN cl /\ positive p} = 0 [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x <= 1 /\\ ~(x = 1) ==> (x = 0)"))),7,9,15,23,26;
              {p | p IN cl /\ positive p} HAS_SIZE 0 [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE]),7,9,15,23,27;
              {p | p IN cl /\ positive p} = {} [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM HAS_SIZE_0]),7,9,15,23,28;
              Atom P args IN {p | p IN cl /\ positive p}
              ==> CARD {p | p IN cl /\ positive p} = 1 [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "{p | p IN cl /\\ positive p} = {}")
  (fun th -> REWRITE_TAC [th; NOT_IN_EMPTY])),7,9,15,23,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Atom P args IN {p | p IN cl /\\ positive p}")),7,9,15,23,25,30;
            ~(Atom P args IN {p | p IN cl /\ positive p})
            ==> SUC (CARD {p | p IN cl /\ positive p}) = 1 [31]
            proof
              assume ~(Atom P args IN {p | p IN cl /\ positive p}) [32];
              CARD {p | p IN cl /\ positive p} <= 1 /\
              ~(CARD {p | p IN cl /\ positive p} = 1) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,9,15,23,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x <= 1 /\\ ~(x = 1) ==> (SUC x = 1)"))),7,9,15,23,32,33;
            (if Atom P args IN {p | p IN cl /\ positive p}
             then CARD {p | p IN cl /\ positive p}
             else SUC (CARD {p | p IN cl /\ positive p})) =
            1 [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),7,9,15,23,24,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES]),7,9,15,23,34;
          CARD (Atom P args INSERT {p | p IN cl /\ positive p}) = 1 [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {p | p IN cl /\\ positive p}") ASSUME_TAC),7,9,15,21,22;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),7,9,15,17,35;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{p | p IN Atom P args INSERT cl /\\ positive p} =\n                (Atom P args) INSERT {p | p IN cl /\\ positive p}")
  SUBST1_TAC),7,9,13,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,8;
    ~clause cl
    ==> ~(clause cl /\ CARD {p | p IN cl /\ positive p} = 1)
    ==> clause cl /\ CARD {p | p IN cl /\ positive p} <= 1
    ==> clause (Atom P args INSERT cl) /\
    CARD {p | p IN Atom P args INSERT cl /\ positive p} = 1 [36]
    proof
      assume ~clause cl [37];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),37;
    ~(clause cl /\ CARD {p | p IN cl /\ positive p} = 1)
    ==> clause cl /\ CARD {p | p IN cl /\ positive p} <= 1
    ==> clause (Atom P args INSERT cl) /\
    CARD {p | p IN Atom P args INSERT cl /\ positive p} = 1 [38]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "clause cl")),6,36;
    ~definite cl ==> horn cl ==> definite (Atom P args INSERT cl) [39]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [horn; definite]),38;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "~(definite cl)")),5,39;
  horn cl
  ==> definite (if definite cl then cl else Atom P args INSERT cl) [40]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [falsify]),40;
|miz}));;

let HOLDS_FALSIFY = Miz3_inline.prove
 (`FINITE(cl) /\ holds M v (interp cl)
   ==> holds M v (interp(falsify ff cl))`,
  ("@binding:Logic/prolog.ml:71:4:HOLDS_FALSIFY:0", {miz|parameter M be (?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool);
parameter v be num->?241478;
parameter ff be form;
parameter cl be form->bool;
FINITE cl /\ holds M v (interp cl)
==> holds M v (interp (falsify ff cl)) [1]
proof
  FINITE cl
  ==> holds M v (interp cl)
  ==> holds M v (interp (falsify ff cl)) [2]
  proof
    assume FINITE cl [3];
    definite cl ==> (?p. p IN cl /\ holds M v p) ==> (?p. p IN cl /\ holds M v p) [4]
    proof
      assume definite cl [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [IN_INSERT]),3,5;
    ~definite cl
    ==> (?p. p IN cl /\ holds M v p)
    ==> (?p. p IN ff INSERT cl /\ holds M v p) [6]
    proof
      assume ~definite cl [7];
      (?p. p IN cl /\ holds M v p)
      ==> (?p. (p = ff \/ p IN cl) /\ holds M v p) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),3,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [IN_INSERT]),3,7,8;
    (?p. p IN cl /\ holds M v p)
    ==> (?p. p IN (if definite cl then cl else ff INSERT cl) /\ holds M v p) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,6;
    (?p. p IN cl /\ holds M v p) ==> (?p. p IN falsify ff cl /\ holds M v p) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [falsify]),3,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [FALSIFY_FINITE; HOLDS_INTERP]),3,10;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let REDUCE_HORN_DEFINITE = Miz3_inline.prove
 (`(!c. c IN s ==> clause c) /\
   ~((Atom ff []) IN UNIONS s) /\ ~(Not(Atom ff []) IN UNIONS s)
   ==> (~(satisfiable (U:A->bool) (IMAGE interp s)) <=>
        !M. ~(Dom M = {}) /\
            M satisfies (IMAGE interp (IMAGE (falsify (Atom ff [])) s))
            ==> !v:num->A. valuation(M) v ==> holds M v (Atom ff []))`,
  ("@binding:Logic/prolog.ml:79:4:REDUCE_HORN_DEFINITE:0", {miz|parameter U be A->bool;
parameter s be (form->bool)->bool;
parameter ff be num;
(!c. c IN s ==> clause c) /\
~(Atom ff [] IN UNIONS s) /\
~(Not (Atom ff []) IN UNIONS s)
==> ~satisfiable U (IMAGE interp s) =
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     ~(Dom M = {}) /\
     M satisfies IMAGE interp (IMAGE (falsify (Atom ff [])) s)
     ==> (!v. valuation M v ==> holds M v (Atom ff []))) [1]
proof
  ~(Not (Atom ff []) IN UNIONS s)
  ==> ~(Atom ff [] IN UNIONS s)
  ==> (!c. c IN s ==> clause c)
  ==> ~(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        ~(Dom M = {}) /\ M satisfies IMAGE interp s) =
      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       ~(Dom M = {}) /\
       M satisfies IMAGE interp (IMAGE (falsify (Atom ff [])) s)
       ==> (!v. valuation M v ==> holds M v (Atom ff []))) [2]
  proof
    assume ~(Not (Atom ff []) IN UNIONS s) [3];
    assume ~(Atom ff [] IN UNIONS s) [4];
    assume !c. c IN s ==> clause c [5];
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(~(Dom M = {}) /\ (!x v. valuation M v /\ x IN s ==> holds M v (interp x)))
    ==> ~(Dom M = {}) /\
    (!x v.
    valuation M v /\ x IN s
    ==> holds M v ((interp o falsify (Atom ff [])) x))
    ==> (!v. valuation M v ==> holds M v (Atom ff []))) [6]
    proof
      let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
      Dom M = {}
      ==> ~(~(Dom M = {}) /\
            (!x v. valuation M v /\ x IN s ==> holds M v (interp x)))
      ==> ~(Dom M = {}) /\
          (!x v.
               valuation M v /\ x IN s
               ==> holds M v ((interp o falsify (Atom ff [])) x))
      ==> (!v. valuation M v ==> holds M v (Atom ff [])) [7]
      proof
        assume Dom M = {} [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8;
      ~(Dom M = {})
      ==> ~(~(Dom M = {}) /\
            (!x v. valuation M v /\ x IN s ==> holds M v (interp x)))
      ==> ~(Dom M = {}) /\
          (!x v.
               valuation M v /\ x IN s
               ==> holds M v ((interp o falsify (Atom ff [])) x))
      ==> (!v. valuation M v ==> holds M v (Atom ff [])) [9]
      proof
        assume ~(Dom M = {}) [10];
        !v cl.
            ~(valuation M v /\ cl IN s ==> holds M v (interp cl))
            ==> (!x v.
                     valuation M v /\ x IN s
                     ==> holds M v ((interp o falsify (Atom ff [])) x))
            ==> (!v. valuation M v ==> holds M v (Atom ff [])) [11]
        proof
          let v be num->A;
          let cl be form->bool;
          ~holds M v (interp cl)
          ==> cl IN s
          ==> valuation M v
          ==> (!x v.
                   valuation M v /\ x IN s
                   ==> holds M v ((interp o falsify (Atom ff [])) x))
          ==> (!v. valuation M v ==> holds M v (Atom ff [])) [12]
          proof
            assume ~holds M v (interp cl) [13];
            assume cl IN s [14];
            assume valuation M v [15];
            definite cl
            ==> holds M v (interp cl)
            ==> (!v. valuation M v ==> holds M v (Atom ff [])) [16]
            proof
              assume definite cl [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,15,14,13,17;
            ~definite cl
            ==> holds M v (interp (Atom ff [] INSERT cl))
            ==> (!v. valuation M v ==> holds M v (Atom ff [])) [18]
            proof
              assume ~definite cl [19];
              FINITE cl [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),5,4,3,10,15,14,13,19;
              FINITE cl
              ==> holds M v (interp (Atom ff [] INSERT cl)) =
                  (holds M v (Atom ff []) \/ holds M v (interp cl)) [21]
              proof
                assume FINITE cl [22];
                ~(?p. p IN cl /\ holds M v p)
                ==> (?p. (p = Atom ff [] \/ p IN cl) /\ holds M v p) =
                    holds M v (Atom ff []) [23]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,10,15,14,19,22;
                ~holds M v (interp cl)
                ==> holds M v (interp (Atom ff [] INSERT cl)) =
                    (holds M v (Atom ff []) \/ holds M v (interp cl)) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HOLDS_INTERP; FINITE_INSERT; IN_INSERT]),5,4,3,10,15,14,19,22,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(holds M (v:num->A) (interp cl))")),5,4,3,10,15,14,13,19,22,24;
              holds M v (interp (Atom ff [] INSERT cl)) =
              (holds M v (Atom ff []) \/ holds M v (interp cl)) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE (cl:form->bool)") ASSUME_TAC),5,4,3,10,15,14,13,19,20,21;
              !v'.
                  valuation M v'
                  ==> holds M v (Atom ff [])
                  ==> holds M v' (Atom ff []) [26]
              proof
                let v' be num->A;
                assume valuation M v' [27];
                !x. x IN FV (Atom ff []) ==> v x = v' x [28]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FV; NOT_IN_EMPTY; MAP; LIST_UNION]),5,4,3,10,15,14,13,19,27;
                holds M v (Atom ff []) = holds M v' (Atom ff []) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),5,4,3,10,15,14,13,19,27,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),5,4,3,10,15,14,13,19,27,29;
              holds M v (Atom ff [])
              ==> (!v. valuation M v ==> holds M v (Atom ff [])) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th))),5,4,3,10,15,14,13,19,26;
              holds M v (Atom ff []) \/ holds M v (interp cl)
              ==> (!v. valuation M v ==> holds M v (Atom ff [])) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,15,14,13,19,30;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "holds M (v:num->A) (interp (Atom ff [] INSERT cl)) <=>\n                  holds M v (Atom ff []) \\/ holds M v (interp cl)")
  SUBST1_TAC),5,4,3,10,15,14,13,19,25,31;
            holds M v
            (interp (if definite cl then cl else Atom ff [] INSERT cl))
            ==> (!v. valuation M v ==> holds M v (Atom ff [])) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,10,15,14,13,16,18;
            holds M v ((interp o falsify (Atom ff [])) cl)
            ==> (!v. valuation M v ==> holds M v (Atom ff [])) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; falsify]),5,4,3,10,15,14,13,32;
            (valuation M v /\ cl IN s
             ==> holds M v ((interp o falsify (Atom ff [])) cl))
            ==> (!v. valuation M v ==> holds M v (Atom ff [])) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,15,14,13,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "cl:form->bool"; parse_term "v:num->A"]))),5,4,3,10,15,14,13,34;
          (valuation M v /\ cl IN s) /\ ~holds M v (interp cl)
          ==> (!x v.
                   valuation M v /\ x IN s
                   ==> holds M v ((interp o falsify (Atom ff [])) x))
          ==> (!v. valuation M v ==> holds M v (Atom ff [])) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),5,4,3,10,35;
        !x v.
            ~(valuation M v /\ x IN s ==> holds M v (interp x))
            ==> (!x v.
                     valuation M v /\ x IN s
                     ==> holds M v ((interp o falsify (Atom ff [])) x))
            ==> (!v. valuation M v ==> holds M v (Atom ff [])) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "cl:form->bool"; parse_term "v:num->A"]),5,4,3,10,11;
        (?x v. ~(valuation M v /\ x IN s ==> holds M v (interp x)))
        ==> (!x v.
                 valuation M v /\ x IN s
                 ==> holds M v ((interp o falsify (Atom ff [])) x))
        ==> (!v. valuation M v ==> holds M v (Atom ff [])) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,10,36;
        ~(!x v. valuation M v /\ x IN s ==> holds M v (interp x))
        ==> (!x v.
                 valuation M v /\ x IN s
                 ==> holds M v ((interp o falsify (Atom ff [])) x))
        ==> (!v. valuation M v ==> holds M v (Atom ff [])) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM]),5,4,3,10,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,38;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(Dom M):A->bool = {}")),5,4,3,7,9;
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(~(Dom M = {}) /\ (!x v. valuation M v /\ x IN s ==> holds M v (interp x))))
    ==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(Dom M = {}) /\
    (!x v.
    valuation M v /\ x IN s
    ==> holds M v ((interp o falsify (Atom ff [])) x))
    ==> (!v. valuation M v ==> holds M v (Atom ff []))) [39]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,4,3,6;
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(Dom M = {}) /\ (!x v. valuation M v /\ x IN s ==> holds M v (interp x))
    ==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(Dom M = {}) /\
    (!x v.
     valuation M v /\ x IN s
     ==> holds M v ((interp o falsify (Atom ff [])) x))
    ==> (!v. valuation M v ==> holds M v (Atom ff [])))
    ==> F) [40]
    proof
      let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
      assume ~(Dom M = {}) /\
             (!x v. valuation M v /\ x IN s ==> holds M v (interp x)) [41];
      !v cl.
          valuation
          (Dom M,
           Fun M,
           (\p args. if p = ff /\ args = [] then F else Pred M p args))
          v /\
          cl IN s
          ==> holds
              (Dom M,
               Fun M,
               (\p args.
                    if p = ff /\ args = [] then F else Pred M p args))
              v
              ((interp o falsify (Atom ff [])) cl) [42]
      proof
        let v be num->A;
        let cl be form->bool;
        valuation
        (Dom M,
         Fun M,
         (\p args. if p = ff /\ args = [] then F else Pred M p args))
        v =
        valuation M v [43]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [valuation; Dom_DEF]),5,4,3,41;
        cl IN s
        ==> valuation M v
        ==> holds
            (Dom M,
             Fun M,
             (\p args.
                  if p = ff /\ args = [] then F else Pred M p args))
            v
            ((interp o falsify (Atom ff [])) cl) [44]
        proof
          assume cl IN s [45];
          assume valuation M v [46];
          ~(Dom M = {})
          ==> (valuation M v /\ cl IN s ==> holds M v (interp cl))
          ==> holds
              (Dom M,
               Fun M,
               (\p args.
                    if p = ff /\ args = [] then F else Pred M p args))
              v
              ((interp o falsify (Atom ff [])) cl) [47]
          proof
            assume ~(Dom M = {}) [48];
            FINITE cl [49]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),5,4,3,46,45,48;
            FINITE cl
            ==> (valuation M v /\ cl IN s ==> holds M v (interp cl))
            ==> holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                ((interp o falsify (Atom ff [])) cl) [50]
            proof
              assume FINITE cl [51];
              !p.
                  holds M v p
                  ==> p IN cl
                  ==> holds
                      (Dom M,
                       Fun M,
                       (\p args.
                            if p = ff /\ args = []
                            then F
                            else Pred M p args))
                      v
                      (interp (falsify (Atom ff []) cl)) [52]
              proof
                let p be form;
                assume holds M v p [53];
                assume p IN cl [54];
                !r zs.
                    r,LENGTH zs IN predicates_form p
                    ==> Pred M r zs =
                        (if r = ff /\ zs = [] then F else Pred M r zs) [55]
                proof
                  let r be num;
                  let zs be (A)list;
                  r = ff /\ zs = []
                  ==> r,LENGTH zs IN predicates_form p
                  ==> Pred M r zs = F [56]
                  proof
                    assume (r = ff /\ zs = []) [57];
                    ~(?t. t IN s /\ Not (Atom ff []) IN t)
                    ==> ~(?t. t IN s /\ Atom ff [] IN t)
                    ==> ~(Atom ff [] IN cl) /\
                        ~(Not (Atom ff []) IN cl) [58]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,46,45,48,51,54,57;
                    ~(Not (Atom ff []) IN UNIONS s)
                    ==> ~(Atom ff [] IN UNIONS s)
                    ==> ~(Atom ff [] IN cl) /\
                        ~(Not (Atom ff []) IN cl) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS]),5,46,45,48,51,54,57,58;
                    ~(Atom ff [] IN UNIONS s)
                    ==> ~(Atom ff [] IN cl) /\
                        ~(Not (Atom ff []) IN cl) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(Not(Atom ff []) IN UNIONS s)")),5,3,46,45,48,51,54,57,59;
                    ~(Atom ff [] IN cl) /\ ~(Not (Atom ff []) IN cl) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~((Atom ff []) IN UNIONS s)")),5,4,3,46,45,48,51,54,57,60;
                    literal p [62]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),5,4,3,46,45,48,51,54,57;
                    !q l.
                        p = Atom q l
                        ==> ff,0 IN predicates_form p
                        ==> Atom ff [] IN cl \/ Not (Atom ff []) IN cl [63]
                    proof
                      let q be num;
                      let l be (term)list;
                      assume p = Atom q l [64];
                      Atom q l IN cl
                      ==> ff = q /\ 0 = LENGTH l
                      ==> Atom ff [] IN cl \/
                          Atom ff [] --> False IN cl [65]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LENGTH_EQ_NIL]),5,4,3,46,45,48,51,57,64;
                      p IN cl
                      ==> ff,0 IN predicates_form p
                      ==> Atom ff [] IN cl \/ Not (Atom ff []) IN cl [66] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [predicates_form;
  IN_INSERT;
  NOT_IN_EMPTY;
  PAIR_EQ;
  Not_DEF;
  IN_UNION;
  NOT_IN_EMPTY]),5,4,3,46,45,48,51,57,64,65;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form IN cl")),5,4,3,46,45,48,51,54,57,64,66;
                    !q q' l.
                        p = Not q
                        ==> q = Atom q' l
                        ==> ff,0 IN predicates_form p
                        ==> Atom ff [] IN cl \/ Not (Atom ff []) IN cl [67]
                    proof
                      let q be form;
                      let q' be num;
                      let l be (term)list;
                      assume p = Not q [68];
                      assume q = Atom q' l [69];
                      Atom q' l --> False IN cl
                      ==> ff = q' /\ 0 = LENGTH l
                      ==> Atom ff [] IN cl \/
                          Atom ff [] --> False IN cl [70]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LENGTH_EQ_NIL]),5,4,3,46,45,48,51,57,69,68;
                      p IN cl
                      ==> ff,0 IN predicates_form p
                      ==> Atom ff [] IN cl \/ Not (Atom ff []) IN cl [71] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [predicates_form;
  IN_INSERT;
  NOT_IN_EMPTY;
  PAIR_EQ;
  Not_DEF;
  IN_UNION;
  NOT_IN_EMPTY]),5,4,3,46,45,48,51,57,69,68,70;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form IN cl")),5,4,3,46,45,48,51,54,57,69,68,71;
                    (?q l. p = Atom q l) \/
                    (?q. (?q' l. q = Atom q' l) /\ p = Not q)
                    ==> ff,0 IN predicates_form p
                    ==> Atom ff [] IN cl \/ Not (Atom ff []) IN cl [72]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),5,4,3,46,45,48,51,54,57,63,67;
                    literal p
                    ==> ff,0 IN predicates_form p
                    ==> Atom ff [] IN cl \/ Not (Atom ff []) IN cl [73]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal; ATOM]),5,4,3,46,45,48,51,54,57,72;
                    ff,0 IN predicates_form p
                    ==> Atom ff [] IN cl \/ Not (Atom ff []) IN cl [74]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal p") MP_TAC),5,4,3,46,45,48,51,54,57,62,73;
                    ~(Atom ff [] IN cl) /\ ~(Not (Atom ff []) IN cl)
                    ==> ~(ff,0 IN predicates_form p) [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~a /\\ ~b ==> ~c <=> c ==> a \\/ b")]),5,4,3,46,45,48,51,54,57,74;
                    ~(ff,0 IN predicates_form p) [76]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "~((Atom ff []) IN cl) /\\ ~(Not(Atom ff []) IN cl)") MP_TAC),5,4,3,46,45,48,51,54,57,61,75;
                    (ff,0 IN predicates_form p ==> ~Pred M ff []) [77]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> a ==> b"))),5,4,3,46,45,48,51,54,57,76;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH]),5,4,3,46,45,48,51,54,57,77;
                  ~(r = ff /\ zs = [])
                  ==> r,LENGTH zs IN predicates_form p
                  ==> Pred M r zs = Pred M r zs [78]
                  proof
                    assume ~(r = ff /\ zs = []) [79];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH]),5,4,3,46,45,48,51,54,79;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,46,45,48,51,54,56,78;
                !P zs.
                    P,LENGTH zs IN predicates_form p
                    ==> Pred M P zs =
                        (if P = ff /\ zs = [] then F else Pred M P zs) [80]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "r:num"; parse_term "zs:(A)list"]),5,4,3,46,45,48,51,54,55;
                Dom M =
                Dom
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args)) /\
                (!f zs.
                     Fun M f zs =
                     Fun
                     (Dom M,
                      Fun M,
                      (\p args.
                           if p = ff /\ args = []
                           then F
                           else Pred M p args))
                     f
                     zs) /\
                (!P zs.
                     P,LENGTH zs IN predicates_form p
                     ==> Pred M P zs =
                         Pred
                         (Dom M,
                          Fun M,
                          (\p args.
                               if p = ff /\ args = []
                               then F
                               else Pred M p args))
                         P
                         zs) [81]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Fun_DEF; Dom_DEF; Pred_DEF]),5,4,3,46,45,48,51,54,80;
                !v.
                    holds M v p =
                    holds
                    (Dom M,
                     Fun M,
                     (\p args.
                          if p = ff /\ args = []
                          then F
                          else Pred M p args))
                    v
                    p [82]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_PREDICATES),5,4,3,46,45,48,51,54,81;
                holds M v p =
                holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                p [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),5,4,3,46,45,48,51,54,82;
                holds M v p
                ==> holds
                    (Dom M,
                     Fun M,
                     (\p args.
                          if p = ff /\ args = []
                          then F
                          else Pred M p args))
                    v
                    p [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),5,4,3,46,45,48,51,54,83;
                holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                p [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "holds M (v:num->A) p")),5,4,3,46,45,48,51,54,53,84;
                p IN cl /\
                holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                p [86]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,46,45,48,51,54,53,85;
                ?p.
                    p IN cl /\
                    holds
                    (Dom M,
                     Fun M,
                     (\p args.
                          if p = ff /\ args = []
                          then F
                          else Pred M p args))
                    v
                    p [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:form")),5,4,3,46,45,48,51,54,53,86;
                holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                (interp cl) [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HOLDS_INTERP]),5,4,3,46,45,48,51,54,53,87;
                FINITE cl /\
                holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                (interp cl) [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,46,45,48,51,54,53,88;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_FALSIFY),5,4,3,46,45,48,51,54,53,89;
              (?p. p IN cl /\ holds M v p)
              ==> holds
                  (Dom M,
                   Fun M,
                   (\p args.
                        if p = ff /\ args = []
                        then F
                        else Pred M p args))
                  v
                  (interp (falsify (Atom ff []) cl)) [90]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:form") STRIP_ASSUME_TAC)),5,4,3,46,45,48,51,52;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [o_THM; HOLDS_INTERP; FINITE_INSERT; IN_INSERT]),5,4,3,46,45,48,51,90;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE (cl:form->bool)") ASSUME_TAC),5,4,3,46,45,48,49,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (CONJUNCTS_THEN2 ASSUME_TAC
     ((o) MP_TAC (SPECL [parse_term "cl:form->bool"; parse_term "v:num->A"])))),5,4,3,41,46,45,47;
        valuation M v /\ cl IN s
        ==> holds
            (Dom M,
             Fun M,
             (\p args.
                  if p = ff /\ args = [] then F else Pred M p args))
            v
            ((interp o falsify (Atom ff [])) cl) [91]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,41,44;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "valuation(Dom M,Fun M,\n         (\\p args. if (p = ff) /\\ (args = []) then F else Pred M p args)) v =\n    valuation M (v:num->A)")
  SUBST1_TAC),5,4,3,41,43,91;
      !x v.
          valuation
          (Dom M,
           Fun M,
           (\p args. if p = ff /\ args = [] then F else Pred M p args))
          v /\
          x IN s
          ==> holds
              (Dom M,
               Fun M,
               (\p args.
                    if p = ff /\ args = [] then F else Pred M p args))
              v
              ((interp o falsify (Atom ff [])) x) [92]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "cl:form->bool"; parse_term "v:num->A"]),5,4,3,41,42;
      ~(Dom
        (Dom M,
         Fun M,
         (\p args. if p = ff /\ args = [] then F else Pred M p args)) =
        {}) /\
      (!x v.
           valuation
           (Dom M,
            Fun M,
            (\p args. if p = ff /\ args = [] then F else Pred M p args))
           v /\
           x IN s
           ==> holds
               (Dom M,
                Fun M,
                (\p args.
                     if p = ff /\ args = [] then F else Pred M p args))
               v
               ((interp o falsify (Atom ff [])) x)) [93]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [Dom_DEF]),5,4,3,41,92;
      ~(Dom
        (Dom M,
         Fun M,
         (\p args. if p = ff /\ args = [] then F else Pred M p args)) =
        {}) [94]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [Dom_DEF]),5,4,3,41;
      ?v.
          valuation
          (Dom M,
           Fun M,
           (\p args. if p = ff /\ args = [] then F else Pred M p args))
          v [95]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC VALUATION_EXISTS),5,4,3,41,94;
      ~(!v.
            valuation
            (Dom M,
             Fun M,
             (\p args.
                  if p = ff /\ args = [] then F else Pred M p args))
            v
            ==> holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                (Atom ff [])) [96]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [holds; Pred_DEF; MAP; NOT_FORALL_THM]),5,4,3,41,95;
      (~(Dom
         (Dom M,
          Fun M,
          (\p args. if p = ff /\ args = [] then F else Pred M p args)) =
         {}) /\
       (!x v.
            valuation
            (Dom M,
             Fun M,
             (\p args.
                  if p = ff /\ args = [] then F else Pred M p args))
            v /\
            x IN s
            ==> holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                ((interp o falsify (Atom ff [])) x))) /\
      ~(!v.
            valuation
            (Dom M,
             Fun M,
             (\p args.
                  if p = ff /\ args = [] then F else Pred M p args))
            v
            ==> holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                (Atom ff [])) [97]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,41,93,96;
      (~(Dom
         (Dom M,
          Fun M,
          (\p args. if p = ff /\ args = [] then F else Pred M p args)) =
         {}) /\
       (!x v.
            valuation
            (Dom M,
             Fun M,
             (\p args.
                  if p = ff /\ args = [] then F else Pred M p args))
            v /\
            x IN s
            ==> holds
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                ((interp o falsify (Atom ff [])) x))
       ==> (!v.
                valuation
                (Dom M,
                 Fun M,
                 (\p args.
                      if p = ff /\ args = [] then F else Pred M p args))
                v
                ==> holds
                    (Dom M,
                     Fun M,
                     (\p args.
                          if p = ff /\ args = []
                          then F
                          else Pred M p args))
                    v
                    (Atom ff [])))
      ==> F [98]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),5,4,3,41,97;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "((Dom M):A->bool),Fun M,\n    (\\p args. if (p = ff) /\\ (args = []) then F else Pred M p args)")))),5,4,3,41,98;
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(Dom M = {}) /\
    (!x v.
    valuation M v /\ x IN s
    ==> holds M v ((interp o falsify (Atom ff [])) x))
    ==> (!v. valuation M v ==> holds M v (Atom ff [])))
    ==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(~(Dom M = {}) /\
    (!x v. valuation M v /\ x IN s ==> holds M v (interp x)))) [99]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (then_ GEN_TAC DISCH_TAC) (MP_TAC th))),5,4,3,40;
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(~(Dom M = {}) /\ (!x v. valuation M v /\ x IN s ==> holds M v (interp x)))) =
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(Dom M = {}) /\
    (!x v.
    valuation M v /\ x IN s
    ==> holds M v ((interp o falsify (Atom ff [])) x))
    ==> (!v. valuation M v ==> holds M v (Atom ff []))) [100]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,39,99;
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(~(Dom M = {}) /\ M satisfies IMAGE interp s)) =
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~(Dom M = {}) /\ M satisfies IMAGE (interp o falsify (Atom ff [])) s
    ==> (!v. valuation M v ==> holds M v (Atom ff []))) [101]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SATISFIES_IMAGE]),5,4,3,100;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; GSYM IMAGE_o]),5,4,3,101;
  (!c. c IN s ==> clause c) /\
  ~(Atom ff [] IN UNIONS s) /\
  ~(Not (Atom ff []) IN UNIONS s)
  ==> ~(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        ~(Dom M = {}) /\ M satisfies IMAGE interp s) =
      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       ~(Dom M = {}) /\
       M satisfies IMAGE interp (IMAGE (falsify (Atom ff [])) s)
       ==> (!v. valuation M v ==> holds M v (Atom ff []))) [102]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfiable]),102;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Minimal model.                                                            *)
(* ------------------------------------------------------------------------- *)

let minmodel = new_definition
  `minmodel s =
     herbase(functions s),
     Fn,
     (\p zs. !H. (Dom(H) = herbase(functions s)) /\
                 (Fun(H) = Fn) /\
                 H satisfies s
                 ==> Pred(H) p zs)`;;

(* ------------------------------------------------------------------------- *)
(* Is minimal w.r.t. deduction of atomic formulas.                           *)
(* ------------------------------------------------------------------------- *)

let MINMODEL_MINIMAL = Miz3_inline.prove
 (`!p v s.
        atom p
        ==> (holds (minmodel s) v p <=>
             !H. (Dom(H) = herbase(functions s)) /\
                 (Fun(H) = Fn) /\ H satisfies s
                 ==> holds H v p)`,
  ("@binding:Logic/prolog.ml:174:4:MINMODEL_MINIMAL:0", {miz|!p v s. (atom p
==> (holds (minmodel s) v p <=>
     (forall H.
          Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
          ==> holds H v p)))
proof
  let p be form;
  let v be num->term;
  let s be form->bool;
  now [sufficient2]
    let p be num;
    let args be (term)list;
    thus ((((==>) :bool->bool->bool)
      ((((=) :form->form->bool) (p :form))
       (((Atom :num->(term)list->form) (p :num)) (args :(term)list))))
     ((((=) :bool->bool->bool)
       ((((holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel :(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (s :form->bool))) (v :num->term)) (p :form)))
      (((!) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
       (\(H :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :(term->bool)->(term->bool)->bool)
              ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (H :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
             ((herbase :(num#num->bool)->term->bool)
              ((functions :(form->bool)->num#num->bool) (s :form->bool)))))
           ((((/\) :bool->bool->bool)
             ((((=) :(num->(term)list->term)->(num->(term)list->term)->bool)
               ((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                (H :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
              (Fn :num->(term)list->term)))
            ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
              (H :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (s :form->bool)))))
         ((((holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            (H :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v :num->term)) (p :form)))))))
    proof
      now [sufficient7]
        let H be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
        thus (\H.
             Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
             ==> Pred H p
                 (MAP
                  (termval
                   (herbase (functions s),
                    Fn,
                    (\p zs.
                         forall H.
                             Dom H = herbase (functions s) /\
                             Fun H = Fn /\
                             H satisfies s
                             ==> Pred H p zs))
                  v)
                 args))
        H <=>
        (\H.
             Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
             ==> Pred H p (MAP (termval H v) args))
        H
        proof
          Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
          ==> (Pred H p
               (MAP
                (termval
                 (herbase (functions s),
                  Fn,
                  (\p zs.
                       forall H.
                           Dom H = herbase (functions s) /\
                           Fun H = Fn /\
                           H satisfies s
                           ==> Pred H p zs))
                v)
               args) <=>
               Pred H p (MAP (termval H v) args)) [sufficient9]
          proof
            assume Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s [hyp];
            now [sufficient12]
              let v be num->term;
              thus termval
              (herbase (functions s),
               Fn,
               (\p zs.
                    forall H.
                        Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
                        ==> Pred H p zs))
              v =
              termval H v
              proof
                now [sufficient14]
                  let t be term;
                  thus termval
                  (herbase (functions s),
                   Fn,
                   (\p zs.
                        forall H.
                            Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
                            ==> Pred H p zs))
                  v
                  t =
                  termval H v t
                  proof
                    forall f zs.
                        f,LENGTH zs IN functions_term t
                        ==> Fun
                            (herbase (functions s),
                             Fn,
                             (\p zs.
                                  forall H.
                                      Dom H = herbase (functions s) /\
                                      Fun H = Fn /\
                                      H satisfies s
                                      ==> Pred H p zs))
                            f
                            zs =
                            Fun H f zs [sufficient16] by ASM_REWRITE_TAC [Fun_DEF], hyp;
                    forall v.
                        termval
                        (herbase (functions s),
                         Fn,
                         (\p zs.
                              forall H.
                                  Dom H = herbase (functions s) /\
                                  Fun H = Fn /\
                                  H satisfies s
                                  ==> Pred H p zs))
                        v
                        t =
                        termval H v t [sufficient15] by MATCH_MP_TAC TERMVAL_FUNCTIONS, sufficient16;
                  qed by SPEC_TAC (`v:num->term`, `v:num->term`), hyp, sufficient15;
                end;
                forall x.
                    termval
                    (herbase (functions s),
                     Fn,
                     (\p zs.
                          forall H.
                              Dom H = herbase (functions s) /\
                              Fun H = Fn /\
                              H satisfies s
                              ==> Pred H p zs))
                    v
                    x =
                    termval H v x [sufficient13] by X_GEN_TAC `t:term`, hyp, sufficient14;
              qed by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient13;
            end;
            forall x.
                termval
                (herbase (functions s),
                 Fn,
                 (\p zs.
                      forall H.
                          Dom H = herbase (functions s) /\
                          Fun H = Fn /\
                          H satisfies s
                          ==> Pred H p zs))
                x =
                termval H x [sufficient11] by X_GEN_TAC `v:num->term`, hyp, sufficient12;
            termval
            (herbase (functions s),
             Fn,
             (\p zs.
                  forall H.
                      Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
                      ==> Pred H p zs)) =
            termval H [sufficient10] by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient11;
          qed by SUBGOAL_THEN
            `termval
              (herbase (functions s),
               Fn,
               (\p zs.
                    !H. (Dom H = herbase (functions s)) /\ (Fun H = Fn) /\ H satisfies s
                        ==> Pred H p zs)) =
              termval H`
            (fun th -> REWRITE_TAC [th]), hyp, sufficient10;
          Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
          ==> Pred H p
              (MAP
               (termval
                (herbase (functions s),
                 Fn,
                 (\p zs.
                      forall H.
                          Dom H = herbase (functions s) /\
                          Fun H = Fn /\
                          H satisfies s
                          ==> Pred H p zs))
               v)
              args) <=>
          Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
          ==> Pred H p (MAP (termval H v) args) [sufficient8] by MATCH_MP_TAC
            (TAUT `(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))`), sufficient9;
        qed by REWRITE_TAC [], sufficient8;
      end;
      forall x.
          (\H.
               Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
               ==> Pred H p
                   (MAP
                    (termval
                     (herbase (functions s),
                      Fn,
                      (\p zs.
                           forall H.
                               Dom H = herbase (functions s) /\
                               Fun H = Fn /\
                               H satisfies s
                               ==> Pred H p zs))
                    v)
                   args))
          x <=>
          (\H.
               Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
               ==> Pred H p (MAP (termval H v) args))
          x [sufficient6] by X_GEN_TAC
        `H:(term->bool)#((num->((term)list->term))#(num->((term)list->bool)))`, sufficient7;
      (\H.
           Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
           ==> Pred H p
               (MAP
                (termval
                 (herbase (functions s),
                  Fn,
                  (\p zs.
                       forall H.
                           Dom H = herbase (functions s) /\
                           Fun H = Fn /\
                           H satisfies s
                           ==> Pred H p zs))
                v)
               args)) =
      (\H.
           Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
           ==> Pred H p (MAP (termval H v) args)) [sufficient5] by GEN_REWRITE_TAC I [FUN_EQ_THM], sufficient6;
      (forall H.
           Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
           ==> Pred H p
               (MAP
                (termval
                 (herbase (functions s),
                  Fn,
                  (\p zs.
                       forall H.
                           Dom H = herbase (functions s) /\
                           Fun H = Fn /\
                           H satisfies s
                           ==> Pred H p zs))
                v)
               args)) <=>
      (forall H.
           Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
           ==> Pred H p (MAP (termval H v) args)) [sufficient4] by AP_TERM_TAC, sufficient5;
      holds (minmodel s) v (Atom p args) <=>
      (forall H.
           Dom H = herbase (functions s) /\ Fun H = Fn /\ H satisfies s
           ==> holds H v (Atom p args)) [sufficient3] by REWRITE_TAC [holds; minmodel; Pred_DEF; Fun_DEF], sufficient4;
    qed by DISCH_THEN SUBST_ALL_TAC, sufficient3;
  end;
  forall q l.
      p = Atom q l
      ==> (holds (minmodel s) v p <=>
           (forall H.
                Dom H = herbase (functions s) /\
                Fun H = Fn /\
                H satisfies s
                ==> holds H v p)) [sufficient] by MAP_EVERY X_GEN_TAC [`p:num`; `args:term list`], sufficient2;
qed by REWRITE_TAC [ATOM; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And_DEF is indeed a model of the original clauses.                            *)
(* ------------------------------------------------------------------------- *)

let HOLDS_ITLIST_IMP = Miz3_inline.prove
 (`!M v asm c.
        holds M v (ITLIST (-->) asm c) <=>
        (?p. MEM p asm /\ ~(holds M v p)) \/ holds M v c`,
  ("@binding:Logic/prolog.ml:208:4:HOLDS_ITLIST_IMP:0", {miz|(!(M :(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)).
 !v asm c.
     holds M v (ITLIST (-->) asm c) =
     ((?p. MEM p asm /\ ~holds M v p) \/ holds M v c)) [1]
proof
  let M be (?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool);
  !v asm c.
      holds M v (ITLIST (-->) asm c) =
      ((?p. MEM p asm /\ ~holds M v p) \/ holds M v c) [2]
  proof
    let v be num->?241981;
    !c asm.
    holds M v (ITLIST (-->) asm c) =
    ((?p. MEM p asm /\ ~holds M v p) \/ holds M v c) [3]
    proof
      let c be form;
      holds M v (ITLIST (-->) [] c) =
      ((?p. MEM p [] /\ ~holds M v p) \/ holds M v c) [4]
        by ASM_REWRITE_TAC [MEM; ITLIST; HOLDS];
      !h t.
          holds M v (ITLIST (-->) t c) =
          ((?p. MEM p t /\ ~holds M v p) \/ holds M v c)
          ==> holds M v (ITLIST (-->) (CONS h t) c) =
              ((?p. MEM p (CONS h t) /\ ~holds M v p) \/ holds M v c) [5]
      proof
        let h be form;
        let t be (form)list;
        assume holds M v (ITLIST (-->) t c) =
               ((?p. MEM p t /\ ~holds M v p) \/ holds M v c) [6];
        (holds M v h ==> (?p. MEM p t /\ ~holds M v p) \/ holds M v c) =
        ((?p. (p = h \/ MEM p t) /\ ~holds M v p) \/ holds M v c) [7]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),6;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MEM; ITLIST; HOLDS]),6,7;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let breakhorn = new_definition
  `breakhorn(cl) =
        if definite cl then
          let p = @p. p IN cl /\ positive p in
          MAP (~~) (list_of_set(cl DELETE p)),p
        else MAP (~~) (list_of_set cl),False`;;

let hypotheses = new_definition
  `hypotheses cl = FST(breakhorn cl)`;;

let conclusion = new_definition
  `conclusion cl = SND(breakhorn cl)`;;

let HOLDS_HORN = Miz3_inline.prove
 (`!cl. horn(cl)
        ==> ALL atom (hypotheses cl) /\
            (if definite(cl) then atom(conclusion cl)
             else (conclusion cl = False)) /\
            !M (v:num->A).
                holds M v (interp cl) <=>
                holds M v (ITLIST (-->) (hypotheses cl) (conclusion cl))`,
  ("@binding:Logic/prolog.ml:229:4:HOLDS_HORN:0", {miz|!(cl:form->bool).
    (horn:(form->bool)->bool) (cl:form->bool)
    ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
        (if (definite:(form->bool)->bool) (cl:form->bool)
         then (atom:form->bool)
              ((conclusion:(form->bool)->form) (cl:form->bool))
         else (conclusion:(form->bool)->form) (cl:form->bool) =
              (False:form)) /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
             (v:num->A).
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((interp:(form->bool)->form) (cl:form->bool)) =
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((-->):form->form->form)
              ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
             ((conclusion:(form->bool)->form) (cl:form->bool)))) [1]
proof
  let cl be form->bool;
  (CARD:(form->bool)->num)
  {(p:form) | (p:form) IN (cl:form->bool) /\
              (positive:form->bool) (p:form)} <=
  1
  ==> (clause:(form->bool)->bool) (cl:form->bool)
  ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
      (if (definite:(form->bool)->bool) (cl:form->bool)
       then (atom:form->bool)
            ((conclusion:(form->bool)->form) (cl:form->bool))
       else (conclusion:(form->bool)->form) (cl:form->bool) =
            (False:form)) /\
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
           (v:num->A).
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((interp:(form->bool)->form) (cl:form->bool)) =
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((-->):form->form->form)
            ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
           ((conclusion:(form->bool)->form) (cl:form->bool)))) [2]
  proof
    assume (CARD:(form->bool)->num)
           {(p:form) | (p:form) IN (cl:form->bool) /\
                       (positive:form->bool) (p:form)} <=
           1 [3];
    assume (clause:(form->bool)->bool) (cl:form->bool) [4];
    (CARD:(form->bool)->num)
    {(p:form) | (p:form) IN (cl:form->bool) /\
                (positive:form->bool) (p:form)} =
    0
    ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
        (if (definite:(form->bool)->bool) (cl:form->bool)
         then (atom:form->bool)
              ((conclusion:(form->bool)->form) (cl:form->bool))
         else (conclusion:(form->bool)->form) (cl:form->bool) =
              (False:form)) /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
             (v:num->A).
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((interp:(form->bool)->form) (cl:form->bool)) =
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((-->):form->form->form)
              ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
             ((conclusion:(form->bool)->form) (cl:form->bool)))) [5]
    proof
      assume (CARD:(form->bool)->num)
             {(p:form) | (p:form) IN (cl:form->bool) /\
                         (positive:form->bool) (p:form)} =
             0 [6];
      (CARD:(form->bool)->num)
      {(p:form) | (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)} =
      0
      ==> (FINITE:(form->bool)->bool) (cl:form->bool) /\
          (!(p:form).
               (p:form) IN (cl:form->bool)
               ==> (literal:form->bool) (p:form))
      ==> (ALL:(form->bool)->(form)list->bool)
          (\(p:form).
               (literal:form->bool) (p:form) /\
               (negative:form->bool) (p:form))
          ((list_of_set:(form->bool)->(form)list) (cl:form->bool)) [7]
      proof
        assume (CARD:(form->bool)->num)
               {(p:form) | (p:form) IN (cl:form->bool) /\
                           (positive:form->bool) (p:form)} =
               0 [8];
        assume (FINITE:(form->bool)->bool) (cl:form->bool) /\
               (!(p:form).
                  (p:form) IN (cl:form->bool)
                  ==> (literal:form->bool) (p:form)) [9];
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} SUBSET
        (cl:form->bool) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),9,8;
        (FINITE:(form->bool)->bool) (cl:form->bool) /\
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} SUBSET
        (cl:form->bool) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),9,8,10;
        ?(t:form->bool).
            (FINITE:(form->bool)->bool) (t:form->bool) /\
            {(p:form) | (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)} SUBSET
            (t:form->bool) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "cl:form->bool")),9,8,11;
        (FINITE:(form->bool)->bool)
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),9,8,12;
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} HAS_SIZE
        0 [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE]),9,8,13;
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} =
        {} [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM HAS_SIZE_0]),9,8,14;
        (!(x:form).
             ~((x:form) IN (cl:form->bool) /\
               (positive:form->bool) (x:form)))
        ==> (!(x:form).
                 (x:form) IN (cl:form->bool)
                 ==> (negative:form->bool) (x:form)) [16]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [positive]),9,8;
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} =
        {}
        ==> (!(x:form).
                 (x:form) IN (cl:form->bool)
                 ==> (negative:form->bool) (x:form)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),9,8,16;
        !(x:form).
            (x:form) IN (cl:form->bool)
            ==> (negative:form->bool) (x:form) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "{p | p IN cl /\\ positive p} = {}") MP_TAC),9,8,15,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [GSYM ALL_MEM; MEM_LIST_OF_SET]),9,8,18;
      (ALL:(form->bool)->(form)list->bool)
      (\(p:form).
           (literal:form->bool) (p:form) /\
           (negative:form->bool) (p:form))
      ((list_of_set:(form->bool)->(form)list) (cl:form->bool)) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [clause])),4,6,7;
      !(p:form).
          (MEM:form->(form)list->bool) (p:form)
          ((list_of_set:(form->bool)->(form)list) (cl:form->bool)) /\
          (literal:form->bool) (p:form) /\
          (negative:form->bool) (p:form)
          ==> (atom:form->bool)
              (@(q:form). (Not:form->form) (q:form) = (p:form)) [20]
      proof
        let p be form;
        (negative:form->bool) (p:form)
        ==> (literal:form->bool) (p:form)
        ==> (MEM:form->(form)list->bool) (p:form)
            ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
        ==> (atom:form->bool)
            (@(q:form). (Not:form->form) (q:form) = (p:form)) [21]
        proof
          assume (negative:form->bool) (p:form) [22];
          assume (literal:form->bool) (p:form) [23];
          assume (MEM:form->(form)list->bool) (p:form)
                 ((list_of_set:(form->bool)->(form)list)
                 (cl:form->bool)) [24];
          !(q:form).
              (literal:form->bool) ((Not:form->form) (q:form))
              ==> (MEM:form->(form)list->bool)
                  ((Not:form->form) (q:form))
                  ((list_of_set:(form->bool)->(form)list)
                  (cl:form->bool))
              ==> (atom:form->bool)
                  (@(q':form).
                       (Not:form->form) (q':form) =
                       (Not:form->form) (q:form)) [25]
          proof
            let q be form;
            assume (literal:form->bool) ((Not:form->form) (q:form)) [26];
            assume (MEM:form->(form)list->bool)
                   ((Not:form->form) (q:form))
                   ((list_of_set:(form->bool)->(form)list)
                   (cl:form->bool)) [27];
            (?(q':form).
                 (?(q:num) (l:(term)list).
                      (q':form) =
                      (Atom:num->(term)list->form) (q:num)
                      (l:(term)list)) /\
                 (q:form) = (q':form))
            ==> (?(q':num) (l:(term)list).
                     (q:form) =
                     (Atom:num->(term)list->form) (q':num)
                     (l:(term)list)) [28]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),4,6,27;
            (literal:form->bool) ((Not:form->form) (q:form))
            ==> (atom:form->bool) (q:form) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [literal; ATOM; Not_DEF; form_DISTINCT; form_INJ]),4,6,27,28;
            (atom:form->bool) (q:form) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "literal (Not q)")),4,6,27,26,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Not_DEF; form_INJ]),4,6,27,26,30;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "q:form") SUBST_ALL_TAC)
     (GEN_REWRITE_RULE I [negative]))),4,6,24,23,22,25;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,6,21;
      !(x:form).
          (MEM:form->(form)list->bool) (x:form)
          ((list_of_set:(form->bool)->(form)list) (cl:form->bool)) /\
          (literal:form->bool) (x:form) /\
          (negative:form->bool) (x:form)
          ==> (atom:form->bool)
              (@(q:form). (Not:form->form) (q:form) = (x:form)) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "p:form")),4,6,20;
      !(x:form).
          (MEM:form->(form)list->bool) (x:form)
          ((list_of_set:(form->bool)->(form)list) (cl:form->bool)) /\
          (\(p:form).
               (literal:form->bool) (p:form) /\
               (negative:form->bool) (p:form))
          (x:form)
          ==> ((atom:form->bool) o (~~ :form->form)) (x:form) [32]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [o_THM; negate])),4,6,31;
      (ALL:(form->bool)->(form)list->bool)
      (\(p:form).
           (literal:form->bool) (p:form) /\
           (negative:form->bool) (p:form))
      ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
      ==> (ALL:(form->bool)->(form)list->bool)
          ((atom:form->bool) o (~~ :form->form))
          ((list_of_set:(form->bool)->(form)list) (cl:form->bool)) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] ALL_IMP)),4,6,32;
      (ALL:(form->bool)->(form)list->bool)
      (\(p:form).
           (literal:form->bool) (p:form) /\
           (negative:form->bool) (p:form))
      ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
      ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
          ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
          ((list_of_set:(form->bool)->(form)list) (cl:form->bool))) [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL_MAP]),4,6,33;
      (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
      ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
      ((list_of_set:(form->bool)->(form)list) (cl:form->bool))) [35]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "ALL (\\p. literal p /\\ negative p) (list_of_set cl)") MP_TAC),4,6,19,34;
      !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
          (v:num->A).
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((interp:(form->bool)->form) (cl:form->bool)) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((-->):form->form->form)
           ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
           ((list_of_set:(form->bool)->(form)list) (cl:form->bool)))
          (False:form)) [36]
      proof
        let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
        let v be num->A;
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((||):form->form->form)
         []
        (False:form)) =
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((-->):form->form->form)
         ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
         [])
        (False:form)) [37]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ITLIST; HOLDS; MAP; HOLDS_NEGATE]),4,6;
        !(h:form) (t:(form)list).
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((ITLIST:(form->form->form)->(form)list->form->form)
             ((||):form->form->form)
             (t:(form)list)
            (False:form)) =
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((ITLIST:(form->form->form)->(form)list->form->form)
             ((-->):form->form->form)
             ((MAP:(form->form)->(form)list->(form)list)
              (~~ :form->form)
             (t:(form)list))
            (False:form))
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((ITLIST:(form->form->form)->(form)list->form->form)
                 ((||):form->form->form)
                 ((CONS:form->(form)list->(form)list) (h:form)
                 (t:(form)list))
                (False:form)) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((ITLIST:(form->form->form)->(form)list->form->form)
                 ((-->):form->form->form)
                 ((MAP:(form->form)->(form)list->(form)list)
                  (~~ :form->form)
                 ((CONS:form->(form)list->(form)list) (h:form)
                 (t:(form)list)))
                (False:form)) [38]
        proof
          let h be form;
          let t be (form)list;
          assume (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((||):form->form->form)
                  (t:(form)list)
                 (False:form)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  ((MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                  (t:(form)list))
                 (False:form)) [39];
          ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (h:form) \/
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((-->):form->form->form)
            ((MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
            (t:(form)list))
           (False:form))) =
          (~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (h:form)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((ITLIST:(form->form->form)->(form)list->form->form)
                ((-->):form->form->form)
                ((MAP:(form->form)->(form)list->(form)list)
                 (~~ :form->form)
                (t:(form)list))
               (False:form))) [40]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC TAUT),4,6,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ITLIST; HOLDS; MAP; HOLDS_NEGATE]),4,6,39,40;
        !(l:(form)list).
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((ITLIST:(form->form->form)->(form)list->form->form)
             ((||):form->form->form)
             (l:(form)list)
            (False:form)) =
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((ITLIST:(form->form->form)->(form)list->form->form)
             ((-->):form->form->form)
             ((MAP:(form->form)->(form)list->(form)list)
              (~~ :form->form)
             (l:(form)list))
            (False:form)) [41]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,6,37,38;
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((||):form->form->form)
         ((list_of_set:(form->bool)->(form)list) (cl:form->bool))
        (False:form)) =
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((-->):form->form->form)
         ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
         ((list_of_set:(form->bool)->(form)list) (cl:form->bool)))
        (False:form)) [42]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC
  ((parse_term "list_of_set(cl:form->bool)"), (parse_term "l:form list"))),4,6,41;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [interp]),4,6,42;
      (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
      ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
      ((list_of_set:(form->bool)->(form)list) (cl:form->bool))) /\
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
           (v:num->A).
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((interp:(form->bool)->form) (cl:form->bool)) =
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((-->):form->form->form)
            ((MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
            ((list_of_set:(form->bool)->(form)list) (cl:form->bool)))
           (False:form))) [43]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,6,35,36;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [definite; ARITH; conclusion; hypotheses; breakhorn]),4,6,43;
    (CARD:(form->bool)->num)
    {(p:form) | (p:form) IN (cl:form->bool) /\
                (positive:form->bool) (p:form)} =
    1
    ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
        (if (definite:(form->bool)->bool) (cl:form->bool)
         then (atom:form->bool)
              ((conclusion:(form->bool)->form) (cl:form->bool))
         else (conclusion:(form->bool)->form) (cl:form->bool) =
              (False:form)) /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
             (v:num->A).
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((interp:(form->bool)->form) (cl:form->bool)) =
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((-->):form->form->form)
              ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
             ((conclusion:(form->bool)->form) (cl:form->bool)))) [44]
    proof
      assume (CARD:(form->bool)->num)
             {(p:form) | (p:form) IN (cl:form->bool) /\
                         (positive:form->bool) (p:form)} =
             1 [45];
      (FINITE:(form->bool)->bool) (cl:form->bool) [46]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [clause]),4,45;
      (FINITE:(form->bool)->bool) (cl:form->bool) /\
      {(p:form) | (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)} SUBSET
      (cl:form->bool) [47]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM]),4,45,46;
      ?(t:form->bool).
          (FINITE:(form->bool)->bool) (t:form->bool) /\
          {(p:form) | (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)} SUBSET
          (t:form->bool) [48]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "cl:form->bool")),4,45,47;
      (FINITE:(form->bool)->bool)
      {(p:form) | (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)} [49]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,45,48;
      (FINITE:(form->bool)->bool)
      {(p:form) | (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)}
      ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
          ((FST:(form)list#form->(form)list)
          (let (p:form) =
               (@(p:form).
                    (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)) in
           (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
           ((list_of_set:(form->bool)->(form)list)
           ((cl:form->bool) DELETE (p:form))),
           (p:form))) /\
          (atom:form->bool)
          ((SND:(form)list#form->form)
          (let (p:form) =
               (@(p:form).
                    (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)) in
           (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
           ((list_of_set:(form->bool)->(form)list)
           ((cl:form->bool) DELETE (p:form))),
           (p:form))) /\
          (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
               (v:num->A).
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((interp:(form->bool)->form) (cl:form->bool)) =
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((ITLIST:(form->form->form)->(form)list->form->form)
                ((-->):form->form->form)
                ((FST:(form)list#form->(form)list)
                (let (p:form) =
                     (@(p:form).
                          (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)) in
                 (MAP:(form->form)->(form)list->(form)list)
                 (~~ :form->form)
                 ((list_of_set:(form->bool)->(form)list)
                 ((cl:form->bool) DELETE (p:form))),
                 (p:form)))
               ((SND:(form)list#form->form)
               (let (p:form) =
                    (@(p:form).
                         (p:form) IN (cl:form->bool) /\
                         (positive:form->bool) (p:form)) in
                (MAP:(form->form)->(form)list->(form)list)
                (~~ :form->form)
                ((list_of_set:(form->bool)->(form)list)
                ((cl:form->bool) DELETE (p:form))),
                (p:form))))) [50]
      proof
        assume (FINITE:(form->bool)->bool)
               {(p:form) | (p:form) IN (cl:form->bool) /\
                           (positive:form->bool) (p:form)} [51];
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} HAS_SIZE
        (SUC:num->num) 0 [52]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ARITH; HAS_SIZE]),4,45,51;
        (!(a:form).
             (a:form) IN
             {(p:form) | (p:form) IN (cl:form->bool) /\
                         (positive:form->bool) (p:form)}
             ==> {(p:form) | (p:form) IN (cl:form->bool) /\
                             (positive:form->bool) (p:form)} DELETE
                 (a:form) HAS_SIZE
                 0)
        ==> ~({(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} =
              {})
        ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
            ((FST:(form)list#form->(form)list)
            (let (p:form) =
                 (@(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)) in
             (MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form))) /\
            (atom:form->bool)
            ((SND:(form)list#form->form)
            (let (p:form) =
                 (@(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)) in
             (MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form))) /\
            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                 (v:num->A).
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((interp:(form->bool)->form) (cl:form->bool)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  ((FST:(form)list#form->(form)list)
                  (let (p:form) =
                       (@(p:form).
                            (p:form) IN (cl:form->bool) /\
                            (positive:form->bool) (p:form)) in
                   (MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                   ((list_of_set:(form->bool)->(form)list)
                   ((cl:form->bool) DELETE (p:form))),
                   (p:form)))
                 ((SND:(form)list#form->form)
                 (let (p:form) =
                      (@(p:form).
                           (p:form) IN (cl:form->bool) /\
                           (positive:form->bool) (p:form)) in
                  (MAP:(form->form)->(form)list->(form)list)
                  (~~ :form->form)
                  ((list_of_set:(form->bool)->(form)list)
                  ((cl:form->bool) DELETE (p:form))),
                  (p:form))))) [53]
        proof
          assume !(a:form).
                     (a:form) IN
                     {(p:form) | (p:form) IN (cl:form->bool) /\
                                 (positive:form->bool) (p:form)}
                     ==> {(p:form) | (p:form) IN (cl:form->bool) /\
                                     (positive:form->bool) (p:form)} DELETE
                         (a:form) HAS_SIZE
                         0 [54];
          assume ~({(p:form) | (p:form) IN (cl:form->bool) /\
                               (positive:form->bool) (p:form)} =
                   {}) [55];
          !(p:form).
              (@(p:form).
                   (p:form) IN (cl:form->bool) /\
                   (positive:form->bool) (p:form)) =
              (p:form)
              ==> (ALL:(form->bool)->(form)list->bool)
                  (atom:form->bool)
                  ((FST:(form)list#form->(form)list)
                  (let (p:form) = (p:form) in
                   (MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                   ((list_of_set:(form->bool)->(form)list)
                   ((cl:form->bool) DELETE (p:form))),
                   (p:form))) /\
                  (atom:form->bool)
                  ((SND:(form)list#form->form)
                  (let (p:form) = (p:form) in
                   (MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                   ((list_of_set:(form->bool)->(form)list)
                   ((cl:form->bool) DELETE (p:form))),
                   (p:form))) /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((interp:(form->bool)->form) (cl:form->bool)) =
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((ITLIST:(form->form->form)->(form)list->form->form)
                        ((-->):form->form->form)
                        ((FST:(form)list#form->(form)list)
                        (let (p:form) = (p:form) in
                         (MAP:(form->form)->(form)list->(form)list)
                         (~~ :form->form)
                         ((list_of_set:(form->bool)->(form)list)
                         ((cl:form->bool) DELETE (p:form))),
                         (p:form)))
                       ((SND:(form)list#form->form)
                       ((MAP:(form->form)->(form)list->(form)list)
                        (~~ :form->form)
                        ((list_of_set:(form->bool)->(form)list)
                        ((cl:form->bool) DELETE (p:form))),
                        (p:form))))) [56]
          proof
            let p be form;
            assume (@(p:form).
                        (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)) =
                   (p:form) [57];
            ~(!(x:form).
                  ~((x:form) IN (cl:form->bool) /\
                    (positive:form->bool) (x:form)))
            ==> (?(p:form).
                     (p:form) IN (cl:form->bool) /\
                     (positive:form->bool) (p:form)) [58]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),4,45,51,54,57;
            ~({(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} =
              {})
            ==> (?(p:form).
                     (p:form) IN (cl:form->bool) /\
                     (positive:form->bool) (p:form)) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),4,45,51,54,57,58;
            ?(p:form).
                (p:form) IN (cl:form->bool) /\
                (positive:form->bool) (p:form) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~({p | p IN cl /\\ positive p} = {})")),4,45,51,55,54,57,59;
            (@(p:form).
                 (p:form) IN (cl:form->bool) /\
                 (positive:form->bool) (p:form)) IN
            (cl:form->bool) /\
            (positive:form->bool)
            (@(p:form).
                 (p:form) IN (cl:form->bool) /\
                 (positive:form->bool) (p:form)) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),4,45,51,55,54,57,60;
            (p:form) IN (cl:form->bool) /\
            (positive:form->bool) (p:form) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "p"),4,45,51,55,54,57,61;
            (positive:form->bool) (p:form)
            ==> (p:form) IN (cl:form->bool)
            ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
                ((FST:(form)list#form->(form)list)
                ((MAP:(form->form)->(form)list->(form)list)
                 (~~ :form->form)
                 ((list_of_set:(form->bool)->(form)list)
                 ((cl:form->bool) DELETE (p:form))),
                 (p:form))) /\
                (atom:form->bool)
                ((SND:(form)list#form->form)
                ((MAP:(form->form)->(form)list->(form)list)
                 (~~ :form->form)
                 ((list_of_set:(form->bool)->(form)list)
                 ((cl:form->bool) DELETE (p:form))),
                 (p:form))) /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((interp:(form->bool)->form) (cl:form->bool)) =
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((ITLIST:(form->form->form)->(form)list->form->form)
                      ((-->):form->form->form)
                      ((FST:(form)list#form->(form)list)
                      ((MAP:(form->form)->(form)list->(form)list)
                       (~~ :form->form)
                       ((list_of_set:(form->bool)->(form)list)
                       ((cl:form->bool) DELETE (p:form))),
                       (p:form)))
                     ((SND:(form)list#form->form)
                     ((MAP:(form->form)->(form)list->(form)list)
                      (~~ :form->form)
                      ((list_of_set:(form->bool)->(form)list)
                      ((cl:form->bool) DELETE (p:form))),
                      (p:form))))) [63]
            proof
              assume (positive:form->bool) (p:form) [64];
              assume (p:form) IN (cl:form->bool) [65];
              (p:form) IN
              {(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} [66]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_ELIM_THM]),4,45,51,55,57,65,64;
              (!(x:form).
                   ~(((x:form) IN (cl:form->bool) /\
                      (positive:form->bool) (x:form)) /\
                     ~((x:form) = (p:form))))
              ==> (ALL:(form->bool)->(form)list->bool)
                  (atom:form->bool)
                  ((MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                  ((list_of_set:(form->bool)->(form)list)
                  ((cl:form->bool) DELETE (p:form)))) /\
                  (atom:form->bool) (p:form) /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((interp:(form->bool)->form) (cl:form->bool)) =
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((ITLIST:(form->form->form)->(form)list->form->form)
                        ((-->):form->form->form)
                        ((MAP:(form->form)->(form)list->(form)list)
                         (~~ :form->form)
                        ((list_of_set:(form->bool)->(form)list)
                        ((cl:form->bool) DELETE (p:form))))
                       (p:form))) [67]
              proof
                assume !(x:form).
                           ~(((x:form) IN (cl:form->bool) /\
                              (positive:form->bool) (x:form)) /\
                             ~((x:form) = (p:form))) [68];
                (!(x:form).
                     ~(((x:form) IN (cl:form->bool) /\
                        (positive:form->bool) (x:form)) /\
                       ~((x:form) = (p:form))))
                ==> (positive:form->bool) (p:form)
                ==> (p:form) IN (cl:form->bool)
                ==> (@(p:form).
                         (p:form) IN (cl:form->bool) /\
                         (positive:form->bool) (p:form)) =
                    (p:form)
                ==> ~({(p:form) | (p:form) IN (cl:form->bool) /\
                                  (positive:form->bool) (p:form)} =
                      {})
                ==> (FINITE:(form->bool)->bool)
                    {(p:form) | (p:form) IN (cl:form->bool) /\
                                (positive:form->bool) (p:form)}
                ==> (CARD:(form->bool)->num)
                    {(p:form) | (p:form) IN (cl:form->bool) /\
                                (positive:form->bool) (p:form)} =
                    1
                ==> (FINITE:(form->bool)->bool) (cl:form->bool) /\
                    (!(p:form).
                         (p:form) IN (cl:form->bool)
                         ==> (literal:form->bool) (p:form))
                ==> (ALL:(form->bool)->(form)list->bool)
                    (\(p:form).
                         (literal:form->bool) (p:form) /\
                         (negative:form->bool) (p:form))
                    ((list_of_set:(form->bool)->(form)list)
                    ((cl:form->bool) DELETE (p:form))) [69]
                proof
                  assume !(x:form).
                             ~(((x:form) IN (cl:form->bool) /\
                                (positive:form->bool) (x:form)) /\
                               ~((x:form) = (p:form))) [70];
                  assume (positive:form->bool) (p:form) [71];
                  assume (p:form) IN (cl:form->bool) [72];
                  assume (@(p:form).
                              (p:form) IN (cl:form->bool) /\
                              (positive:form->bool) (p:form)) =
                         (p:form) [73];
                  assume ~({(p:form) | (p:form) IN (cl:form->bool) /\
                                       (positive:form->bool) (p:form)} =
                           {}) [74];
                  assume (FINITE:(form->bool)->bool)
                         {(p:form) | (p:form) IN (cl:form->bool) /\
                                     (positive:form->bool) (p:form)} [75];
                  assume (CARD:(form->bool)->num)
                         {(p:form) | (p:form) IN (cl:form->bool) /\
                                     (positive:form->bool) (p:form)} =
                         1 [76];
                  assume (FINITE:(form->bool)->bool) (cl:form->bool) /\
                         (!(p:form).
                              (p:form) IN (cl:form->bool)
                              ==> (literal:form->bool) (p:form)) [77];
                  !(q:form).
                      (q:form) IN (cl:form->bool) /\
                      ~((q:form) = (p:form))
                      ==> (literal:form->bool) (q:form) /\
                          ~(positive:form->bool) (q:form) [78]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),77,76,75,74,73,72,71,70;
                  !(q:form).
                      (q:form) IN (cl:form->bool) DELETE (p:form)
                      ==> (literal:form->bool) (q:form) /\
                          ~(positive:form->bool) (q:form) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),77,76,75,74,73,72,71,70,78;
                  !(x:form).
                      (x:form) IN (cl:form->bool) DELETE (p:form)
                      ==> (literal:form->bool) (x:form) /\
                          (negative:form->bool) (x:form) [80] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term "!q. q IN (cl DELETE p) ==> literal q /\\ ~(positive q)")
  (fun th -> MESON_TAC [th; positive])),77,76,75,74,73,72,71,70,79;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM ALL_MEM; MEM_LIST_OF_SET; FINITE_DELETE]),77,76,75,74,73,72,71,70,80;
                (ALL:(form->bool)->(form)list->bool)
                (\(p:form).
                     (literal:form->bool) (p:form) /\
                     (negative:form->bool) (p:form))
                ((list_of_set:(form->bool)->(form)list)
                ((cl:form->bool) DELETE (p:form))) [81]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [clause])),4,45,51,55,57,65,64,68,69;
                !(r:form).
                    (MEM:form->(form)list->bool) (r:form)
                    ((list_of_set:(form->bool)->(form)list)
                    ((cl:form->bool) DELETE (p:form))) /\
                    (literal:form->bool) (r:form) /\
                    (negative:form->bool) (r:form)
                    ==> (atom:form->bool)
                        (@(q:form).
                             (Not:form->form) (q:form) = (r:form)) [82]
                proof
                  let r be form;
                  (negative:form->bool) (r:form)
                  ==> (literal:form->bool) (r:form)
                  ==> (MEM:form->(form)list->bool) (r:form)
                      ((list_of_set:(form->bool)->(form)list)
                      ((cl:form->bool) DELETE (p:form)))
                  ==> (atom:form->bool)
                      (@(q:form). (Not:form->form) (q:form) = (r:form)) [83]
                  proof
                    assume (negative:form->bool) (r:form) [84];
                    assume (literal:form->bool) (r:form) [85];
                    assume (MEM:form->(form)list->bool) (r:form)
                           ((list_of_set:(form->bool)->(form)list)
                           ((cl:form->bool) DELETE (p:form))) [86];
                    !(q:form).
                        (literal:form->bool)
                        ((Not:form->form) (q:form))
                        ==> (MEM:form->(form)list->bool)
                            ((Not:form->form) (q:form))
                            ((list_of_set:(form->bool)->(form)list)
                            ((cl:form->bool) DELETE (p:form)))
                        ==> (atom:form->bool)
                            (@(q':form).
                                 (Not:form->form) (q':form) =
                                 (Not:form->form) (q:form)) [87]
                    proof
                      let q be form;
                      assume (literal:form->bool)
                             ((Not:form->form) (q:form)) [88];
                      assume (MEM:form->(form)list->bool)
                             ((Not:form->form) (q:form))
                             ((list_of_set:(form->bool)->(form)list)
                             ((cl:form->bool) DELETE (p:form))) [89];
                      (?(q':form).
                           (?(q:num) (l:(term)list).
                                (q':form) =
                                (Atom:num->(term)list->form) (q:num)
                                (l:(term)list)) /\
                           (q:form) = (q':form))
                      ==> (?(q':num) (l:(term)list).
                               (q:form) =
                               (Atom:num->(term)list->form) (q':num)
                               (l:(term)list)) [90]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,45,51,55,57,65,64,68,89;
                      (literal:form->bool) ((Not:form->form) (q:form))
                      ==> (atom:form->bool) (q:form) [91]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [literal; ATOM; Not_DEF; form_DISTINCT; form_INJ]),4,45,51,55,57,65,64,68,89,90;
                      (atom:form->bool) (q:form) [92]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "literal (Not q)")),4,45,51,55,57,65,64,68,89,88,91;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Not_DEF; form_INJ]),4,45,51,55,57,65,64,68,89,88,92;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "q:form") SUBST_ALL_TAC)
     (GEN_REWRITE_RULE I [negative]))),4,45,51,55,57,65,64,68,86,85,84,87;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,45,51,55,57,65,64,68,83;
                !(x:form).
                    (MEM:form->(form)list->bool) (x:form)
                    ((list_of_set:(form->bool)->(form)list)
                    ((cl:form->bool) DELETE (p:form))) /\
                    (literal:form->bool) (x:form) /\
                    (negative:form->bool) (x:form)
                    ==> (atom:form->bool)
                        (@(q:form).
                             (Not:form->form) (q:form) = (x:form)) [93]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:form")),4,45,51,55,57,65,64,68,82;
                !(x:form).
                    (MEM:form->(form)list->bool) (x:form)
                    ((list_of_set:(form->bool)->(form)list)
                    ((cl:form->bool) DELETE (p:form))) /\
                    (\(p:form).
                         (literal:form->bool) (p:form) /\
                         (negative:form->bool) (p:form))
                    (x:form)
                    ==> ((atom:form->bool) o (~~ :form->form)) (x:form) [94]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [o_THM; negate])),4,45,51,55,57,65,64,68,93;
                (ALL:(form->bool)->(form)list->bool)
                (\(p:form).
                     (literal:form->bool) (p:form) /\
                     (negative:form->bool) (p:form))
                ((list_of_set:(form->bool)->(form)list)
                ((cl:form->bool) DELETE (p:form)))
                ==> (ALL:(form->bool)->(form)list->bool)
                    ((atom:form->bool) o (~~ :form->form))
                    ((list_of_set:(form->bool)->(form)list)
                    ((cl:form->bool) DELETE (p:form))) [95]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] ALL_IMP)),4,45,51,55,57,65,64,68,94;
                (ALL:(form->bool)->(form)list->bool)
                (\(p:form).
                     (literal:form->bool) (p:form) /\
                     (negative:form->bool) (p:form))
                ((list_of_set:(form->bool)->(form)list)
                ((cl:form->bool) DELETE (p:form)))
                ==> (ALL:(form->bool)->(form)list->bool)
                    (atom:form->bool)
                    ((MAP:(form->form)->(form)list->(form)list)
                     (~~ :form->form)
                    ((list_of_set:(form->bool)->(form)list)
                    ((cl:form->bool) DELETE (p:form)))) [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),4,45,51,55,57,65,64,68,95;
                (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
                ((MAP:(form->form)->(form)list->(form)list)
                 (~~ :form->form)
                ((list_of_set:(form->bool)->(form)list)
                ((cl:form->bool) DELETE (p:form)))) [97] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ALL (\\p. literal p /\\ negative p)\n                      (list_of_set(cl DELETE p))")
  MP_TAC),4,45,51,55,57,65,64,68,81,96;
                (literal:form->bool) (p:form) [98]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),4,45,51,55,57,65,64,68;
                !(q:form).
                    (p:form) = (Not:form->form) (q:form)
                    ==> (atom:form->bool) (q:form)
                    ==> (atom:form->bool) (p:form) [99]
                proof
                  let q be form;
                  assume (p:form) = (Not:form->form) (q:form) [100];
                  assume (atom:form->bool) (q:form) [101];
                  ~(?(q':form).
                        (Not:form->form) (q:form) =
                        (Not:form->form) (q':form))
                  ==> (atom:form->bool) ((Not:form->form) (q:form)) [102]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Not_DEF; form_INJ; GSYM EXISTS_REFL]),4,45,51,55,57,65,68,101,100;
                  (positive:form->bool) (p:form)
                  ==> (atom:form->bool) (p:form) [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [positive; negative]),4,45,51,55,57,65,68,101,100,102;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "positive p")),4,45,51,55,57,65,64,68,101,100,103;
                (atom:form->bool) (p:form) \/
                (?(q:form).
                     (atom:form->bool) (q:form) /\
                     (p:form) = (Not:form->form) (q:form))
                ==> (atom:form->bool) (p:form) [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,45,51,55,57,65,64,68,99;
                (literal:form->bool) (p:form)
                ==> (atom:form->bool) (p:form) [105]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal]),4,45,51,55,57,65,64,68,104;
                (atom:form->bool) (p:form) [106]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal p") MP_TAC),4,45,51,55,57,65,64,68,98,105;
                !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                    (v:num->A).
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((interp:(form->bool)->form) (cl:form->bool)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((ITLIST:(form->form->form)->(form)list->form->form)
                     ((-->):form->form->form)
                     ((MAP:(form->form)->(form)list->(form)list)
                      (~~ :form->form)
                     ((list_of_set:(form->bool)->(form)list)
                     ((cl:form->bool) DELETE (p:form))))
                    (p:form)) [107]
                proof
                  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                  let v be num->A;
                  (!(x:form).
                       ~(((x:form) IN (cl:form->bool) /\
                          (positive:form->bool) (x:form)) /\
                         ~((x:form) = (p:form))))
                  ==> (positive:form->bool) (p:form)
                  ==> (p:form) IN (cl:form->bool)
                  ==> (@(p:form).
                           (p:form) IN (cl:form->bool) /\
                           (positive:form->bool) (p:form)) =
                      (p:form)
                  ==> ~({(p:form) | (p:form) IN (cl:form->bool) /\
                                    (positive:form->bool) (p:form)} =
                        {})
                  ==> (FINITE:(form->bool)->bool)
                      {(p:form) | (p:form) IN (cl:form->bool) /\
                                  (positive:form->bool) (p:form)}
                  ==> (CARD:(form->bool)->num)
                      {(p:form) | (p:form) IN (cl:form->bool) /\
                                  (positive:form->bool) (p:form)} =
                      1
                  ==> (FINITE:(form->bool)->bool) (cl:form->bool) /\
                      (!(p:form).
                           (p:form) IN (cl:form->bool)
                           ==> (literal:form->bool) (p:form))
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((interp:(form->bool)->form) (cl:form->bool)) =
                      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((ITLIST:(form->form->form)->(form)list->form->form)
                       ((-->):form->form->form)
                       ((MAP:(form->form)->(form)list->(form)list)
                        (~~ :form->form)
                       ((list_of_set:(form->bool)->(form)list)
                       ((cl:form->bool) DELETE (p:form))))
                      (p:form)) [108]
                  proof
                    assume !(x:form).
                               ~(((x:form) IN (cl:form->bool) /\
                                  (positive:form->bool) (x:form)) /\
                                 ~((x:form) = (p:form))) [109];
                    assume (positive:form->bool) (p:form) [110];
                    assume (p:form) IN (cl:form->bool) [111];
                    assume (@(p:form).
                                (p:form) IN (cl:form->bool) /\
                                (positive:form->bool) (p:form)) =
                           (p:form) [112];
                    assume ~({(p:form) | (p:form) IN (cl:form->bool) /\
                                         (positive:form->bool) (p:form)} =
                             {}) [113];
                    assume (FINITE:(form->bool)->bool)
                           {(p:form) | (p:form) IN (cl:form->bool) /\
                                       (positive:form->bool) (p:form)} [114];
                    assume (CARD:(form->bool)->num)
                           {(p:form) | (p:form) IN (cl:form->bool) /\
                                       (positive:form->bool) (p:form)} =
                           1 [115];
                    assume (FINITE:(form->bool)->bool) (cl:form->bool) /\
                           (!(p:form).
                                (p:form) IN (cl:form->bool)
                                ==> (literal:form->bool) (p:form)) [116];
                    (?(p:form).
                         (p:form) IN (cl:form->bool) /\
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (p:form)) =
                    ((?(p':form).
                          (?(x:form).
                               ((x:form) IN (cl:form->bool) /\
                                ~((x:form) = (p:form))) /\
                               (p':form) = (~~ :form->form) (x:form)) /\
                          ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           (p':form)) \/
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form)) [117]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HOLDS_NEGATE]),116,115,114,113,112,111,110,109;
                    (?(p:form).
                         (p:form) IN (cl:form->bool) /\
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (p:form)) =
                    ((?(p':form).
                          (?(x:form).
                               (x:form) IN
                               (cl:form->bool) DELETE (p:form) /\
                               (p':form) = (~~ :form->form) (x:form)) /\
                          ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           (p':form)) \/
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form)) [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),116,115,114,113,112,111,110,109,117;
                    (?(p:form).
                         (p:form) IN (cl:form->bool) /\
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (p:form)) =
                    ((?(p':form).
                          (?(x:form).
                               (MEM:form->(form)list->bool) (x:form)
                               ((list_of_set:(form->bool)->(form)list)
                               ((cl:form->bool) DELETE (p:form))) /\
                               (p':form) = (~~ :form->form) (x:form)) /\
                          ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           (p':form)) \/
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form)) [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MEM_LIST_OF_SET; FINITE_DELETE]),116,115,114,113,112,111,110,109,118;
                    (?(p:form).
                         (p:form) IN (cl:form->bool) /\
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (p:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((ITLIST:(form->form->form)->(form)list->form->form)
                     ((-->):form->form->form)
                     ((MAP:(form->form)->(form)list->(form)list)
                      (~~ :form->form)
                     ((list_of_set:(form->bool)->(form)list)
                     ((cl:form->bool) DELETE (p:form))))
                    (p:form)) [120]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP; MEM_MAP]),116,115,114,113,112,111,110,109,119;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HOLDS_INTERP]),116,115,114,113,112,111,110,109,120;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [clause])),4,45,51,55,57,65,64,68,108;
                (atom:form->bool) (p:form) /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((interp:(form->bool)->form) (cl:form->bool)) =
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((ITLIST:(form->form->form)->(form)list->form->form)
                      ((-->):form->form->form)
                      ((MAP:(form->form)->(form)list->(form)list)
                       (~~ :form->form)
                      ((list_of_set:(form->bool)->(form)list)
                      ((cl:form->bool) DELETE (p:form))))
                     (p:form))) [121]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,45,51,55,57,65,64,68,106,107;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,45,51,55,57,65,64,68,97,121;
              {(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} DELETE
              (p:form) =
              {}
              ==> (ALL:(form->bool)->(form)list->bool)
                  (atom:form->bool)
                  ((MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                  ((list_of_set:(form->bool)->(form)list)
                  ((cl:form->bool) DELETE (p:form)))) /\
                  (atom:form->bool) (p:form) /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((interp:(form->bool)->form) (cl:form->bool)) =
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((ITLIST:(form->form->form)->(form)list->form->form)
                        ((-->):form->form->form)
                        ((MAP:(form->form)->(form)list->(form)list)
                         (~~ :form->form)
                        ((list_of_set:(form->bool)->(form)list)
                        ((cl:form->bool) DELETE (p:form))))
                       (p:form))) [122]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_DELETE; IN_ELIM_THM; NOT_IN_EMPTY]),4,45,51,55,57,65,64,67;
              {(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} DELETE
              (p:form) HAS_SIZE
              0
              ==> (ALL:(form->bool)->(form)list->bool)
                  (atom:form->bool)
                  ((MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                  ((list_of_set:(form->bool)->(form)list)
                  ((cl:form->bool) DELETE (p:form)))) /\
                  (atom:form->bool) (p:form) /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((interp:(form->bool)->form) (cl:form->bool)) =
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((ITLIST:(form->form->form)->(form)list->form->form)
                        ((-->):form->form->form)
                        ((MAP:(form->form)->(form)list->(form)list)
                         (~~ :form->form)
                        ((list_of_set:(form->bool)->(form)list)
                        ((cl:form->bool) DELETE (p:form))))
                       (p:form))) [123]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE_0]),4,45,51,55,57,65,64,122;
              ((p:form) IN
               {(p:form) | (p:form) IN (cl:form->bool) /\
                           (positive:form->bool) (p:form)}
               ==> {(p:form) | (p:form) IN (cl:form->bool) /\
                               (positive:form->bool) (p:form)} DELETE
                   (p:form) HAS_SIZE
                   0)
              ==> (ALL:(form->bool)->(form)list->bool)
                  (atom:form->bool)
                  ((MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                  ((list_of_set:(form->bool)->(form)list)
                  ((cl:form->bool) DELETE (p:form)))) /\
                  (atom:form->bool) (p:form) /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((interp:(form->bool)->form) (cl:form->bool)) =
                       (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((ITLIST:(form->form->form)->(form)list->form->form)
                        ((-->):form->form->form)
                        ((MAP:(form->form)->(form)list->(form)list)
                         (~~ :form->form)
                        ((list_of_set:(form->bool)->(form)list)
                        ((cl:form->bool) DELETE (p:form))))
                       (p:form))) [124]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,45,51,55,57,65,64,66,123;
              (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
              ((MAP:(form->form)->(form)list->(form)list)
               (~~ :form->form)
              ((list_of_set:(form->bool)->(form)list)
              ((cl:form->bool) DELETE (p:form)))) /\
              (atom:form->bool) (p:form) /\
              (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                   (v:num->A).
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((interp:(form->bool)->form) (cl:form->bool)) =
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((ITLIST:(form->form->form)->(form)list->form->form)
                    ((-->):form->form->form)
                    ((MAP:(form->form)->(form)list->(form)list)
                     (~~ :form->form)
                    ((list_of_set:(form->bool)->(form)list)
                    ((cl:form->bool) DELETE (p:form))))
                   (p:form))) [125]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:form")))),4,45,51,55,54,57,65,64,124;
              (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
              ((FST:(form)list#form->(form)list)
              ((MAP:(form->form)->(form)list->(form)list)
               (~~ :form->form)
               ((list_of_set:(form->bool)->(form)list)
               ((cl:form->bool) DELETE (p:form))),
               (p:form))) /\
              (atom:form->bool)
              ((SND:(form)list#form->form)
              ((MAP:(form->form)->(form)list->(form)list)
               (~~ :form->form)
               ((list_of_set:(form->bool)->(form)list)
               ((cl:form->bool) DELETE (p:form))),
               (p:form))) /\
              (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                   (v:num->A).
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((interp:(form->bool)->form) (cl:form->bool)) =
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((ITLIST:(form->form->form)->(form)list->form->form)
                    ((-->):form->form->form)
                    ((FST:(form)list#form->(form)list)
                    ((MAP:(form->form)->(form)list->(form)list)
                     (~~ :form->form)
                     ((list_of_set:(form->bool)->(form)list)
                     ((cl:form->bool) DELETE (p:form))),
                     (p:form)))
                   ((SND:(form)list#form->form)
                   ((MAP:(form->form)->(form)list->(form)list)
                    (~~ :form->form)
                    ((list_of_set:(form->bool)->(form)list)
                    ((cl:form->bool) DELETE (p:form))),
                    (p:form))))) [126]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,45,51,55,54,57,65,64,125;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,45,51,55,54,57,65,64,126;
            (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
            ((FST:(form)list#form->(form)list)
            ((MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form))) /\
            (atom:form->bool)
            ((SND:(form)list#form->form)
            ((MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form))) /\
            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                 (v:num->A).
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((interp:(form->bool)->form) (cl:form->bool)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  ((FST:(form)list#form->(form)list)
                  ((MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                   ((list_of_set:(form->bool)->(form)list)
                   ((cl:form->bool) DELETE (p:form))),
                   (p:form)))
                 ((SND:(form)list#form->form)
                 ((MAP:(form->form)->(form)list->(form)list)
                  (~~ :form->form)
                  ((list_of_set:(form->bool)->(form)list)
                  ((cl:form->bool) DELETE (p:form))),
                  (p:form))))) [127]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p IN cl /\\ positive p") STRIP_ASSUME_TAC),4,45,51,55,54,57,62,63;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,45,51,55,54,57,127;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (LET_TAC),4,45,51,55,54,56;
        ~({(p:form) | (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)} =
          {}) /\
        (!(a:form).
             (a:form) IN
             {(p:form) | (p:form) IN (cl:form->bool) /\
                         (positive:form->bool) (p:form)}
             ==> {(p:form) | (p:form) IN (cl:form->bool) /\
                             (positive:form->bool) (p:form)} DELETE
                 (a:form) HAS_SIZE
                 0)
        ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
            ((FST:(form)list#form->(form)list)
            (let (p:form) =
                 (@(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)) in
             (MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form))) /\
            (atom:form->bool)
            ((SND:(form)list#form->form)
            (let (p:form) =
                 (@(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)) in
             (MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form))) /\
            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                 (v:num->A).
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((interp:(form->bool)->form) (cl:form->bool)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  ((FST:(form)list#form->(form)list)
                  (let (p:form) =
                       (@(p:form).
                            (p:form) IN (cl:form->bool) /\
                            (positive:form->bool) (p:form)) in
                   (MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                   ((list_of_set:(form->bool)->(form)list)
                   ((cl:form->bool) DELETE (p:form))),
                   (p:form)))
                 ((SND:(form)list#form->form)
                 (let (p:form) =
                      (@(p:form).
                           (p:form) IN (cl:form->bool) /\
                           (positive:form->bool) (p:form)) in
                  (MAP:(form->form)->(form)list->(form)list)
                  (~~ :form->form)
                  ((list_of_set:(form->bool)->(form)list)
                  ((cl:form->bool) DELETE (p:form))),
                  (p:form))))) [128]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,45,51,53;
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} HAS_SIZE
        (SUC:num->num) 0
        ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
            ((FST:(form)list#form->(form)list)
            (let (p:form) =
                 (@(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)) in
             (MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form))) /\
            (atom:form->bool)
            ((SND:(form)list#form->form)
            (let (p:form) =
                 (@(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)) in
             (MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form))) /\
            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                 (v:num->A).
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((interp:(form->bool)->form) (cl:form->bool)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  ((FST:(form)list#form->(form)list)
                  (let (p:form) =
                       (@(p:form).
                            (p:form) IN (cl:form->bool) /\
                            (positive:form->bool) (p:form)) in
                   (MAP:(form->form)->(form)list->(form)list)
                   (~~ :form->form)
                   ((list_of_set:(form->bool)->(form)list)
                   ((cl:form->bool) DELETE (p:form))),
                   (p:form)))
                 ((SND:(form)list#form->form)
                 (let (p:form) =
                      (@(p:form).
                           (p:form) IN (cl:form->bool) /\
                           (positive:form->bool) (p:form)) in
                  (MAP:(form->form)->(form)list->(form)list)
                  (~~ :form->form)
                  ((list_of_set:(form->bool)->(form)list)
                  ((cl:form->bool) DELETE (p:form))),
                  (p:form))))) [129]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE_SUC]),4,45,51,128;
        (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
        ((FST:(form)list#form->(form)list)
        (let (p:form) =
             (@(p:form).
                  (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)) in
         (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
         ((list_of_set:(form->bool)->(form)list)
         ((cl:form->bool) DELETE (p:form))),
         (p:form))) /\
        (atom:form->bool)
        ((SND:(form)list#form->form)
        (let (p:form) =
             (@(p:form).
                  (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)) in
         (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
         ((list_of_set:(form->bool)->(form)list)
         ((cl:form->bool) DELETE (p:form))),
         (p:form))) /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
             (v:num->A).
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((interp:(form->bool)->form) (cl:form->bool)) =
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((-->):form->form->form)
              ((FST:(form)list#form->(form)list)
              (let (p:form) =
                   (@(p:form).
                        (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)) in
               (MAP:(form->form)->(form)list->(form)list)
               (~~ :form->form)
               ((list_of_set:(form->bool)->(form)list)
               ((cl:form->bool) DELETE (p:form))),
               (p:form)))
             ((SND:(form)list#form->form)
             (let (p:form) =
                  (@(p:form).
                       (p:form) IN (cl:form->bool) /\
                       (positive:form->bool) (p:form)) in
              (MAP:(form->form)->(form)list->(form)list)
              (~~ :form->form)
              ((list_of_set:(form->bool)->(form)list)
              ((cl:form->bool) DELETE (p:form))),
              (p:form))))) [130] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{p | p IN cl /\\ positive p} HAS_SIZE (SUC 0)")
  MP_TAC),4,45,51,52,129;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,45,51,130;
      (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
      ((FST:(form)list#form->(form)list)
      (let (p:form) =
           (@(p:form).
                (p:form) IN (cl:form->bool) /\
                (positive:form->bool) (p:form)) in
       (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
       ((list_of_set:(form->bool)->(form)list)
       ((cl:form->bool) DELETE (p:form))),
       (p:form))) /\
      (atom:form->bool)
      ((SND:(form)list#form->form)
      (let (p:form) =
           (@(p:form).
                (p:form) IN (cl:form->bool) /\
                (positive:form->bool) (p:form)) in
       (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
       ((list_of_set:(form->bool)->(form)list)
       ((cl:form->bool) DELETE (p:form))),
       (p:form))) /\
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
           (v:num->A).
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((interp:(form->bool)->form) (cl:form->bool)) =
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((-->):form->form->form)
            ((FST:(form)list#form->(form)list)
            (let (p:form) =
                 (@(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)) in
             (MAP:(form->form)->(form)list->(form)list)
             (~~ :form->form)
             ((list_of_set:(form->bool)->(form)list)
             ((cl:form->bool) DELETE (p:form))),
             (p:form)))
           ((SND:(form)list#form->form)
           (let (p:form) =
                (@(p:form).
                     (p:form) IN (cl:form->bool) /\
                     (positive:form->bool) (p:form)) in
            (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
            ((list_of_set:(form->bool)->(form)list)
            ((cl:form->bool) DELETE (p:form))),
            (p:form))))) [131]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {p | p IN cl /\\ positive p}") ASSUME_TAC),4,45,49,50;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [definite; ARITH; conclusion; hypotheses; breakhorn]),4,45,131;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (FIRST_X_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE (parse_term "x <= 1 ==> (x = 0) \\/ (x = 1)"))))),4,3,5,44;
  (clause:(form->bool)->bool) (cl:form->bool) /\
  (CARD:(form->bool)->num)
  {(p:form) | (p:form) IN (cl:form->bool) /\
              (positive:form->bool) (p:form)} <=
  1
  ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
      (if (definite:(form->bool)->bool) (cl:form->bool)
       then (atom:form->bool)
            ((conclusion:(form->bool)->form) (cl:form->bool))
       else (conclusion:(form->bool)->form) (cl:form->bool) =
            (False:form)) /\
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
           (v:num->A).
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((interp:(form->bool)->form) (cl:form->bool)) =
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((-->):form->form->form)
            ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
           ((conclusion:(form->bool)->form) (cl:form->bool)))) [132]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [horn]),132;
|miz}));;

let MINMODEL_MODEL = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl))
   ==> minmodel(IMAGE interp s) satisfies (IMAGE interp s)`,
  ("@binding:Logic/prolog.ml:313:4:MINMODEL_MODEL:0", {miz|parameter s be (form->bool)->bool;
(!cl. cl IN s ==> definite cl)
==> minmodel (IMAGE interp s) satisfies IMAGE interp s [1]
proof
  assume !cl. cl IN s ==> definite cl [2];
  !p.
      p IN IMAGE interp s
      ==> (!v.
               valuation (minmodel (IMAGE interp s)) v
               ==> holds (minmodel (IMAGE interp s)) v p) [3]
  proof
    let p be form;
    !cl.
    p = interp cl /\ cl IN s
    ==> (!v.
       valuation (minmodel (IMAGE interp s)) v
       ==> holds (minmodel (IMAGE interp s)) v p) [4]
    proof
      let cl be form->bool;
      cl IN s
      ==> (!v.
               valuation (minmodel (IMAGE interp s)) v
               ==> holds (minmodel (IMAGE interp s)) v (interp cl)) [5]
      proof
        assume cl IN s [6];
        definite cl [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),2,6;
        definite cl
        ==> (!v.
                 valuation (minmodel (IMAGE interp s)) v
                 ==> holds (minmodel (IMAGE interp s)) v (interp cl)) [8]
        proof
          assume definite cl [9];
          horn cl [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),2,6,9;
          horn cl
          ==> (!v.
                   valuation (minmodel (IMAGE interp s)) v
                   ==> holds (minmodel (IMAGE interp s)) v (interp cl)) [11]
          proof
            assume horn cl [12];
            !asm c.
                conclusion cl = c
                ==> hypotheses cl = asm
                ==> ALL atom asm /\
                    (if definite cl then atom c else c = False) /\
                    (!M (v :num->term).
                         holds M (v :num->term) (interp cl) =
                         holds M (v :num->term) (ITLIST (-->) asm c))
                ==> (!(v :num->term).
                         valuation (minmodel (IMAGE interp s))
                         (v :num->term)
                         ==> holds (minmodel (IMAGE interp s))
                             (v :num->term)
                             (interp cl)) [13]
            proof
              let asm be (form)list;
              let c be form;
              assume conclusion cl = c [14];
              assume hypotheses cl = asm [15];
              (!M v.
                   (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   M
                   v
                   (interp cl) =
                   (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   M
                   v
                   (ITLIST (-->) asm c))
              ==> atom c
              ==> ALL atom asm
              ==> (!v.
                       valuation (minmodel (IMAGE interp s)) v
                       ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (minmodel (IMAGE interp s))
                           v
                           (interp cl)) [16]
              proof
                assume !M v.
                           (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           M
                           v
                           (interp cl) =
                           (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           M
                           v
                           (ITLIST (-->) asm c) [17];
                assume atom c [18];
                assume ALL atom asm [19];
                !v.
                    valuation (minmodel (IMAGE interp s)) v
                    ==> holds (minmodel (IMAGE interp s)) v
                        (ITLIST (-->) asm c) [20]
                proof
                  let v be num->term;
                  valuation (minmodel (IMAGE interp s)) v
                  ==> holds (minmodel (IMAGE interp s)) v
                      (ITLIST (-->) asm c) [21]
                  proof
                    assume valuation (minmodel (IMAGE interp s)) v [22];
                    ALL (holds (minmodel (IMAGE interp s)) v) asm
                    ==> (!H.
                             Dom H =
                             herbase (functions (IMAGE interp s)) /\
                             Fun H = Fn /\
                             H satisfies IMAGE interp s
                             ==> holds H v c) [23]
                    proof
                      assume ALL (holds (minmodel (IMAGE interp s)) v)
                             asm [24];
                      !x.
                          MEM x asm /\
                          holds (minmodel (IMAGE interp s)) v x
                          ==> (!H.
                                   Dom H =
                                   herbase (functions (IMAGE interp s)) /\
                                   Fun H = Fn /\
                                   H satisfies IMAGE interp s
                                   ==> holds H v x) [25]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ALL_MEM; MINMODEL_MINIMAL]),2,6,9,12,15,14,19,18,17,22,24;
                      (!x.
                           MEM x asm /\
                           holds (minmodel (IMAGE interp s)) v x
                           ==> (\c.
                                    !H.
                                        Dom H =
                                        herbase
                                        (functions (IMAGE interp s)) /\
                                        Fun H = Fn /\
                                        H satisfies IMAGE interp s
                                        ==> holds H v c)
                               x) /\
                      ALL (holds (minmodel (IMAGE interp s)) v) asm [26]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),2,6,9,12,15,14,19,18,17,22,24,25;
                      ?P.
                          (!x.
                               MEM x asm /\ P x
                               ==> (\c.
                                        !H.
                                            Dom H =
                                            herbase
                                            (functions
                                            (IMAGE interp s)) /\
                                            Fun H = Fn /\
                                            H satisfies IMAGE interp s
                                            ==> holds H v c)
                                   x) /\
                          ALL P asm [27]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "holds (minmodel (IMAGE interp s)) v"))),2,6,9,12,15,14,19,18,17,22,24,26;
                      ALL
                      (\c.
                           !H.
                               Dom H =
                               herbase (functions (IMAGE interp s)) /\
                               Fun H = Fn /\
                               H satisfies IMAGE interp s
                               ==> holds H v c)
                      asm [28]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),2,6,9,12,15,14,19,18,17,22,24,27;
                      !H.
                          ALL
                          (\c.
                               Dom H =
                               herbase (functions (IMAGE interp s)) /\
                               Fun H = Fn /\
                               H satisfies IMAGE interp s
                               ==> holds H v c)
                          asm
                          ==> Dom H =
                              herbase (functions (IMAGE interp s)) /\
                              Fun H = Fn /\
                              H satisfies IMAGE interp s
                          ==> holds H v c [29]
                      proof
                        let H be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                        H satisfies IMAGE interp s
                        ==> Fun H = Fn
                        ==> Dom H =
                            herbase (functions (IMAGE interp s))
                        ==> ALL
                            (\c.
                                 Dom H =
                                 herbase (functions (IMAGE interp s)) /\
                                 Fun H = Fn /\
                                 H satisfies IMAGE interp s
                                 ==> holds H v c)
                            asm
                        ==> holds H v c [30]
                        proof
                          assume H satisfies IMAGE interp s [31];
                          assume Fun H = Fn [32];
                          assume Dom H =
                                 herbase (functions (IMAGE interp s)) [33];
                          (!v p.
                               valuation H v /\
                               (?x. p = interp x /\ x IN s)
                               ==> holds H v p)
                          ==> holds H v (interp cl) [34]
                          proof
                            assume !v p.
                                       valuation H v /\
                                       (?x. p = interp x /\ x IN s)
                                       ==> holds H v p [35];
                            valuation (minmodel (IMAGE interp s)) v
                            ==> valuation H v [36]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valuation; Dom_DEF; minmodel]),2,6,9,12,15,14,19,18,17,24,33,32,35;
                            valuation H v [37]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation (minmodel (IMAGE interp s)) v")),2,6,9,12,15,14,19,18,17,22,24,33,32,35,36;
                            ?x. interp cl = interp x /\ x IN s [38]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,6,9,12,15,14,19,18,17,22,24,33,32,35;
                            valuation H v /\
                            (?x. interp cl = interp x /\ x IN s) [39]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,6,9,12,15,14,19,18,17,22,24,33,32,35,37,38;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,6,9,12,15,14,19,18,17,22,24,33,32,35,39;
                          holds H v (interp cl) [40]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [satisfies; IN_IMAGE])),2,6,9,12,15,14,19,18,17,22,24,33,32,31,34;
                          holds H v (ITLIST (-->) asm c) [41]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th])),2,6,9,12,15,14,19,18,17,22,24,33,32,31,40;
                          (?p. MEM p asm /\ ~holds H v p) \/
                          holds H v c
                          ==> (!x. MEM x asm ==> holds H v x)
                          ==> holds H v c [42]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),2,6,9,12,15,14,19,18,17,22,24,33,32,31;
                          (?p. MEM p asm /\ ~holds H v p) \/
                          holds H v c
                          ==> ALL (\c. holds H v c) asm
                          ==> holds H v c [43]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),2,6,9,12,15,14,19,18,17,22,24,33,32,31,42;
                          holds H v (ITLIST (-->) asm c)
                          ==> ALL (\c. holds H v c) asm
                          ==> holds H v c [44]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),2,6,9,12,15,14,19,18,17,22,24,33,32,31,43;
                          ALL (\c. holds H v c) asm ==> holds H v c [45]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "holds H (v:num->term) (ITLIST (-->) asm c)") MP_TAC),2,6,9,12,15,14,19,18,17,22,24,33,32,31,41,44;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,9,12,15,14,19,18,17,22,24,33,32,31,45;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),2,6,9,12,15,14,19,18,17,22,24,30;
                      (!H.
                           ALL
                           (\c.
                                Dom H =
                                herbase (functions (IMAGE interp s)) /\
                                Fun H = Fn /\
                                H satisfies IMAGE interp s
                                ==> holds H v c)
                           asm)
                      ==> (!H.
                               Dom H =
                               herbase (functions (IMAGE interp s)) /\
                               Fun H = Fn /\
                               H satisfies IMAGE interp s
                               ==> holds H v c) [46]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),2,6,9,12,15,14,19,18,17,22,24,29;
                      ALL
                      (\c.
                           !H.
                               Dom H =
                               herbase (functions (IMAGE interp s)) /\
                               Fun H = Fn /\
                               H satisfies IMAGE interp s
                               ==> holds H v c)
                      asm
                      ==> (!H.
                               Dom H =
                               herbase (functions (IMAGE interp s)) /\
                               Fun H = Fn /\
                               H satisfies IMAGE interp s
                               ==> holds H v c) [47]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FORALL_ALL]),2,6,9,12,15,14,19,18,17,22,24,46;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ALL (\\c. !H. (Dom H = herbase (functions (IMAGE interp s))) /\\\n                 (Fun H = Fn) /\\\n                 H satisfies IMAGE interp s\n                 ==> holds H v c) asm")
  MP_TAC),2,6,9,12,15,14,19,18,17,22,24,28,47;
                    ALL (holds (minmodel (IMAGE interp s)) v) asm
                    ==> holds (minmodel (IMAGE interp s)) v c [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MINMODEL_MINIMAL]),2,6,9,12,15,14,19,18,17,22,23;
                    ALL (\p. holds (minmodel (IMAGE interp s)) v p) asm
                    ==> holds (minmodel (IMAGE interp s)) v c [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),2,6,9,12,15,14,19,18,17,22,48;
                    (!p.
                         MEM p asm
                         ==> holds (minmodel (IMAGE interp s)) v p)
                    ==> holds (minmodel (IMAGE interp s)) v c [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MEM]),2,6,9,12,15,14,19,18,17,22,49;
                    (!p.
                         ~(MEM p asm /\
                           ~holds (minmodel (IMAGE interp s)) v p))
                    ==> holds (minmodel (IMAGE interp s)) v c [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ ~b) <=> a ==> b")]),2,6,9,12,15,14,19,18,17,22,50;
                    ~(?p.
                          MEM p asm /\
                          ~holds (minmodel (IMAGE interp s)) v p)
                    ==> holds (minmodel (IMAGE interp s)) v c [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),2,6,9,12,15,14,19,18,17,22,51;
                    (?p.
                         MEM p asm /\
                         ~holds (minmodel (IMAGE interp s)) v p) \/
                    holds (minmodel (IMAGE interp s)) v c [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a \\/ b <=> ~a ==> b")]),2,6,9,12,15,14,19,18,17,22,52;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),2,6,9,12,15,14,19,18,17,22,53;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,6,9,12,15,14,19,18,17,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,9,12,15,14,19,18,17,20;
              ALL atom asm /\
              atom c /\
              (!M v.
                   (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   M
                   v
                   (interp cl) =
                   (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   M
                   v
                   (ITLIST (-->) asm c))
              ==> (!v.
                       valuation (minmodel (IMAGE interp s)) v
                       ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (minmodel (IMAGE interp s))
                           v
                           (interp cl)) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,6,9,12,15,14,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,9,12,15,14,54;
            ALL atom (hypotheses cl) /\
            (if definite cl
             then atom (conclusion cl)
             else conclusion cl = False) /\
            (!M v.
                 (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 M
                 v
                 (interp cl) =
                 (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 M
                 v
                 (ITLIST (-->) (hypotheses cl) (conclusion cl)))
            ==> (!v.
                     valuation (minmodel (IMAGE interp s)) v
                     ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (minmodel (IMAGE interp s))
                         v
                         (interp cl)) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY ABBREV_TAC
  [parse_term "asm = hypotheses cl"; parse_term "c = conclusion cl"]),2,6,9,12,13;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),2,6,9,12,55;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") ASSUME_TAC),2,6,9,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "definite cl") ASSUME_TAC),2,6,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)),2,5;
    (?x. p = interp x /\ x IN s)
    ==> (!v.
    valuation (minmodel (IMAGE interp s)) v
    ==> holds (minmodel (IMAGE interp s)) v p) [56]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "cl:form->bool") MP_TAC)),2,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_IMAGE]),2,56;
  !p v.
      valuation (minmodel (IMAGE interp s)) v /\ p IN IMAGE interp s
      ==> holds (minmodel (IMAGE interp s)) v p [57]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_CONJ_ALT; RIGHT_FORALL_IMP_THM]),2,3;
  !v p.
      valuation (minmodel (IMAGE interp s)) v /\ p IN IMAGE interp s
      ==> holds (minmodel (IMAGE interp s)) v p [58]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),2,57;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [satisfies]),2,58;
|miz}));;

let CONCLUSION_DEFINITE = Miz3_inline.prove
 (`!cl p. definite cl /\ p IN cl /\ positive p
          ==> (conclusion cl = p)`,
  ("@binding:Logic/prolog.ml:361:4:CONCLUSION_DEFINITE:0", {miz|!cl p. definite cl /\ p IN cl /\ positive p ==> conclusion cl = p [1]
proof
  !cl p. positive p ==> p IN cl ==> definite cl ==> conclusion cl = p [2]
  proof
    let cl be form->bool;
    let p be form;
    assume positive p [3];
    assume p IN cl [4];
    assume definite cl [5];
    !q. (\p. p IN cl /\ positive p) q = q = p [6]
    proof
      let q be form;
      positive q ==> q IN cl ==> q = p [7]
      proof
        assume positive q [8];
        assume q IN cl [9];
        clause cl ==> CARD {p | p IN cl /\ positive p} = 1 ==> q = p [10]
        proof
          assume clause cl [11];
          ~(q = p) ==> ~(CARD {p | p IN cl /\ positive p} = 1) [12]
          proof
            assume ~(q = p) [13];
            2 <= CARD {p, q} [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES; IN_SING; NOT_IN_EMPTY; ARITH]),4,3,9,8,11,13;
            !x. x = p \/ x = q ==> x IN cl /\ positive x [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,8,11,13;
            {p, q} SUBSET {p | p IN cl /\ positive p} [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),4,3,9,8,11,13,15;
            FINITE cl [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),4,3,9,8,11,13;
            FINITE cl /\ {p | p IN cl /\ positive p} SUBSET cl [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM]),4,3,9,8,11,13,17;
            ?t. FINITE t /\ {p | p IN cl /\ positive p} SUBSET t [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "cl:form->bool")),4,3,9,8,11,13,18;
            FINITE {p | p IN cl /\ positive p} [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,3,9,8,11,13,19;
            {p, q} SUBSET {p | p IN cl /\ positive p} /\
            FINITE {p | p IN cl /\ positive p} [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,8,11,13,16,20;
            CARD {p, q} <= CARD {p | p IN cl /\ positive p} [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),4,3,9,8,11,13,21;
            2 <= CARD {p, q} /\
            CARD {p, q} <= CARD {p | p IN cl /\ positive p} [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,8,11,13,14,22;
            ?n. 2 <= n /\ n <= CARD {p | p IN cl /\ positive p} [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD {p, (q:form)}")),4,3,9,8,11,13,23;
            2 <= CARD {p | p IN cl /\ positive p} [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,9,8,11,13,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "2 <= a ==> ~(a = 1)"))),4,3,9,8,11,13,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b <=> ~b ==> ~a")]),4,3,9,8,11,12;
        clause cl /\ CARD {p | p IN cl /\ positive p} = 1 ==> q = p [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,3,9,8,10;
        definite cl ==> q = p [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [definite]),4,3,9,8,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "definite cl")),5,4,3,9,8,27;
      q IN cl /\ positive q ==> q = p [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,7;
      q = p ==> q IN cl /\ positive q [29]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),5,4,3;
      (q IN cl /\ positive q) = q = p [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,28,29;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,30;
    !y. (\p. p IN cl /\ positive p) y = y = p [31]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form"))),5,4,3,6;
    (@p. p IN cl /\ positive p) = p [32]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),5,4,3,31;
    SND
    (MAP ~~ (list_of_set (cl DELETE (@p. p IN cl /\ positive p))),
    (@p. p IN cl /\ positive p)) =
    p [33]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SND]),5,4,3,32;
    SND
    (let p = (@p. p IN cl /\ positive p) in MAP ~~ (list_of_set (cl DELETE p)),p) =
    p [34]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),5,4,3,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [conclusion; breakhorn]),5,4,3,34;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CONCLUSION_DEFINITE_ALT = Miz3_inline.prove
 (`!cl p. clause cl /\ p IN cl /\ positive p /\
          (!q. q IN cl /\ ~(q = p) ==> negative q)
          ==> (conclusion cl = p)`,
  ("@binding:Logic/prolog.ml:382:4:CONCLUSION_DEFINITE_ALT:0", {miz|!cl p. (clause cl /\
p IN cl /\
positive p /\
(forall q. q IN cl /\ ~(q = p) ==> negative q)
==> conclusion cl = p)
proof
  let cl be form->bool;
  let p be form;
  assume clause cl /\
  p IN cl /\
  positive p /\
  (forall q. q IN cl /\ ~(q = p) ==> negative q) [hyp];
  {p | p IN cl /\ positive p} = {p} [first] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC [positive]), hyp;
  CARD {p} = 1 [second] by SIMP_TAC [CARD_CLAUSES; NOT_IN_EMPTY; FINITE_RULES; ARITH];
  CARD {p | p IN cl /\ positive p} = 1 [sufficient2] by SUBGOAL_THEN `{p | p IN cl /\ positive p} = {p}` SUBST1_TAC, hyp, first, second;
  definite cl /\ p IN cl /\ positive p [sufficient] by ASM_REWRITE_TAC [definite], hyp, sufficient2;
qed by MATCH_MP_TAC CONCLUSION_DEFINITE, sufficient;
|miz}));;

let HYPOTHESES_CONCLUSION = Miz3_inline.prove
 (`!cl. definite cl
        ==> (set_of_list(hypotheses cl) =
             IMAGE (~~) (cl DELETE (conclusion cl)))`,
  ("@binding:Logic/prolog.ml:393:4:HYPOTHESES_CONCLUSION:0", {miz|!cl. (definite cl
==> set_of_list (hypotheses cl) = IMAGE ~~ (cl DELETE conclusion cl))
proof
  let cl be form->bool;
  assume definite cl [hyp];
  now [sufficient6]
    assume (FINITE cl /\ (forall p. p IN cl ==> literal p)) /\
    CARD {p | p IN cl /\ positive p} = 1 [hyp2];
    thus forall x.
        (exists x'.
             MEM x' (list_of_set (cl DELETE (@p. p IN cl /\ positive p))) /\
             x = ~~ x') <=>
        (exists x'.
             x = ~~ x' /\ x' IN cl /\ ~(x' = (@p. p IN cl /\ positive p)))
    proof
      forall x.
          (exists x'.
               x' IN cl DELETE (@p. p IN cl /\ positive p) /\ x = ~~ x') <=>
          (exists x'.
               x = ~~ x' /\ x' IN cl /\ ~(x' = (@p. p IN cl /\ positive p))) [sufficient7] by REWRITE_TAC [IN_DELETE; CONJ_ACI];
    qed by ASM_SIMP_TAC [MEM_LIST_OF_SET; FINITE_DELETE], hyp2, sufficient7;
  end;
  forall x.
      (exists x'.
           MEM x' (list_of_set (cl DELETE (@p. p IN cl /\ positive p))) /\
           x = ~~ x') <=>
      (exists x'.
           x = ~~ x' /\ x' IN cl /\ ~(x' = (@p. p IN cl /\ positive p))) [sufficient5] by RULE_ASSUM_TAC (REWRITE_RULE [definite; clause]), hyp, sufficient6;
  forall x.
      MEM x
      (MAP ~~ (list_of_set (cl DELETE (@p. p IN cl /\ positive p)))) <=>
      (exists x'.
           x = ~~ x' /\ x' IN cl /\ ~(x' = (@p. p IN cl /\ positive p))) [sufficient4] by REWRITE_TAC [MEM_MAP], sufficient5;
  set_of_list
  (MAP ~~ (list_of_set (cl DELETE (@p. p IN cl /\ positive p)))) =
  IMAGE ~~ (cl DELETE (@p. p IN cl /\ positive p)) [sufficient3] by REWRITE_TAC [IN_IMAGE; EXTENSION; IN_SET_OF_LIST; IN_DELETE], sufficient4;
  set_of_list
  (FST
  (MAP ~~ (list_of_set (cl DELETE (@p. p IN cl /\ positive p))),
   (@p. p IN cl /\ positive p))) =
  IMAGE ~~
  (cl DELETE
   SND
   (MAP ~~ (list_of_set (cl DELETE (@p. p IN cl /\ positive p))),
    (@p. p IN cl /\ positive p))) [sufficient2] by REWRITE_TAC [FST; SND], sufficient3;
  set_of_list
  (FST
  (let p = (@p. p IN cl /\ positive p) in
   MAP ~~ (list_of_set (cl DELETE p)),p)) =
  IMAGE ~~
  (cl DELETE
   SND
   (let p = (@p. p IN cl /\ positive p) in
    MAP ~~ (list_of_set (cl DELETE p)),p)) [sufficient] by CONV_TAC (ONCE_DEPTH_CONV let_CONV), hyp, sufficient2;
qed by ASM_SIMP_TAC [hypotheses; breakhorn; conclusion], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Backchaining.                                                             *)
(* ------------------------------------------------------------------------- *)

let gbackchain_RULES,gbackchain_INDUCT,gbackchain_CASES =
   new_inductive_definition
    `!cl i ns. cl IN s /\
               (!x. i(x) IN herbase(functions(IMAGE interp s))) /\
               ALL2 (gbackchain s) ns (MAP (formsubst i) (hypotheses cl))
               ==> gbackchain s (ITLIST (+) ns 1)
                                (formsubst i (conclusion cl))`;;

let ALL2_TRIV = Miz3_inline.prove
 (`!l1 l2. ALL2 (\n. P) l1 l2 <=> (LENGTH l1 = LENGTH l2) /\ ALL P l2`,
  ("@binding:Logic/prolog.ml:417:4:ALL2_TRIV:0", {miz|parameter P be ?242659->bool;
(!(l1 :(?242661)list).
 !l2. ALL2 (\n. P) l1 l2 = (LENGTH l1 = LENGTH l2 /\ ALL P l2)) [1]
proof
  ALL2 (\n. P) ([] :(?242661)list) ([] :(?242659)list) =
  (LENGTH ([] :(?242661)list) = LENGTH ([] :(?242659)list) /\
   ALL P ([] :(?242659)list)) [2]
    by ASM_REWRITE_TAC [ALL2; ALL; LENGTH; NOT_SUC; SUC_INJ];
  !h t.
      ALL2 (\n. P) ([] :(?242661)list) t =
      (LENGTH ([] :(?242661)list) = LENGTH t /\ ALL P t)
      ==> ALL2 (\n. P) ([] :(?242661)list) (CONS h t) =
          (LENGTH ([] :(?242661)list) = LENGTH (CONS h t) /\
           ALL P (CONS h t)) [3]
  proof
    let h be ?242659;
    let t be (?242659)list;
    assume ALL2 (\n. P) ([] :(?242661)list) t =
           (LENGTH ([] :(?242661)list) = LENGTH t /\ ALL P t) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2; ALL; LENGTH; NOT_SUC; SUC_INJ]),4;
  !l2.
      ALL2 (\n. P) ([] :(?242661)list) l2 =
      (LENGTH ([] :(?242661)list) = LENGTH l2 /\ ALL P l2) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !h (t :(?242661)list).
      (!l2.
           ALL2 (\n. P) (t :(?242661)list) l2 =
           (LENGTH (t :(?242661)list) = LENGTH l2 /\ ALL P l2))
      ==> (!l2.
               ALL2 (\n. P) (CONS h (t :(?242661)list)) l2 =
               (LENGTH (CONS h (t :(?242661)list)) = LENGTH l2 /\
                ALL P l2)) [6]
  proof
    let h be ?242661;
    let t be (?242661)list;
    assume !l2. ALL2 (\n. P) t l2 = (LENGTH t = LENGTH l2 /\ ALL P l2) [7];
    ALL2 (\n. P) (CONS h t) ([] :(?242659)list) =
    (LENGTH (CONS h t) = LENGTH ([] :(?242659)list) /\ ALL P ([] :(?242659)list)) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2; ALL; LENGTH; NOT_SUC; SUC_INJ]),7;
    !h' t'.
    ALL2 (\n. P) (CONS h t) t' = (LENGTH (CONS h t) = LENGTH t' /\ ALL P t')
    ==> ALL2 (\n. P) (CONS h t) (CONS h' t') =
    (LENGTH (CONS h t) = LENGTH (CONS h' t') /\ ALL P (CONS h' t')) [9]
    proof
      let h' be ?242659;
      let t' be (?242659)list;
      assume ALL2 (\n. P) (CONS h t) t' =
             (LENGTH (CONS h t) = LENGTH t' /\ ALL P t') [10];
      (P h' /\ LENGTH t = LENGTH t' /\ ALL P t') =
      (LENGTH t = LENGTH t' /\ P h' /\ ALL P t') [11]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [CONJ_ACI]),7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ALL2; ALL; LENGTH; NOT_SUC; SUC_INJ]),7,10,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let GBACKCHAIN_SOUND = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl)) /\ valuation (minmodel (IMAGE interp s)) v
   ==> !n p. gbackchain s n p ==> holds (minmodel(IMAGE interp s)) v p`,
  ("@binding:Logic/prolog.ml:423:4:GBACKCHAIN_SOUND:0", {miz|parameter s be (form->bool)->bool;
parameter v be num->term;
(forall cl. cl IN s ==> definite cl) /\
valuation (minmodel (IMAGE interp s)) v
==> (forall n p.
         gbackchain s n p ==> holds (minmodel (IMAGE interp s)) v p)
proof
  assume (forall cl. cl IN s ==> definite cl) /\
  valuation (minmodel (IMAGE interp s)) v [hyp];
  forall cl. cl IN s ==> definite cl [part] by MESON_TAC, hyp;
  valuation (minmodel (IMAGE interp s)) v [part2] by MESON_TAC, hyp;
  forall cl i (ns :(num)list).
      cl IN s /\
      (forall x. i x IN herbase (functions (IMAGE interp s))) /\
      LENGTH (ns :(num)list) = LENGTH (MAP (formsubst i) (hypotheses cl)) /\
      ALL (\p. holds (minmodel (IMAGE interp s)) v p)
      (MAP (formsubst i) (hypotheses cl))
      ==> holds (minmodel (IMAGE interp s)) v
          (formsubst i (conclusion cl)) [sufficient2]
  proof
    let cl be form->bool;
    let i be num->term;
    let ns be (num)list;
    cl IN s /\
    (forall x. i x IN herbase (functions (IMAGE interp s))) /\
    LENGTH ns = LENGTH (MAP (formsubst i) (hypotheses cl)) /\
    ALL (holds (minmodel (IMAGE interp s)) v)
    (MAP (formsubst i) (hypotheses cl))
    ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient3]
    proof
      assume cl IN s /\
      (forall x. i x IN herbase (functions (IMAGE interp s))) /\
      LENGTH ns = LENGTH (MAP (formsubst i) (hypotheses cl)) /\
      ALL (holds (minmodel (IMAGE interp s)) v)
      (MAP (formsubst i) (hypotheses cl)) [hyp2];
      cl IN s [part3] by MESON_TAC, hyp2;
      forall x. i x IN herbase (functions (IMAGE interp s)) [part4] by MESON_TAC, hyp2;
      LENGTH ns = LENGTH (MAP (formsubst i) (hypotheses cl)) [part5] by MESON_TAC, hyp2;
      ALL (holds (minmodel (IMAGE interp s)) v)
      (MAP (formsubst i) (hypotheses cl)) [part6] by MESON_TAC, hyp2;
      minmodel (IMAGE interp s) satisfies IMAGE interp s [fact] by MATCH_MP MINMODEL_MODEL, part;
      valuation (minmodel (IMAGE interp s))
      (termval (minmodel (IMAGE interp s)) v o i) /\
      interp cl IN IMAGE interp s [first]
      proof
        thus valuation (minmodel (IMAGE interp s))
        (termval (minmodel (IMAGE interp s)) v o i)
        proof
          forall x.
              termval (minmodel (IMAGE interp s)) v (i x) IN
              Dom (minmodel (IMAGE interp s)) [sufficient8]
          proof
            let x be num;
            i x IN herbase (functions (IMAGE interp s)) [first2] by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6;
            i x IN herbase (functions (IMAGE interp s))
            ==> termval (minmodel (IMAGE interp s)) v (i x) IN
                Dom (minmodel (IMAGE interp s)) [second]
            proof
              forall t.
                  t IN herbase (functions (IMAGE interp s))
                  ==> termval (minmodel (IMAGE interp s)) v t IN
                      Dom (minmodel (IMAGE interp s)) [sufficient9]
              proof
                let t be term;
                assume t IN herbase (functions (IMAGE interp s)) [hyp3];
                now [sufficient11]
                  let any be num#num->bool;
                  thus interpretation (functions_term t,any) (minmodel (IMAGE interp s)) /\
                  valuation (minmodel (IMAGE interp s)) v
                  proof
                    interpretation (functions (IMAGE interp s),predicates (IMAGE interp s))
                    (minmodel (IMAGE interp s)) [first3]
                    proof
                      herbrand (functions (IMAGE interp s),predicates (IMAGE interp s))
                      (minmodel (IMAGE interp s)) [sufficient13] by REWRITE_TAC [herbrand; minmodel; Dom_DEF; Fun_DEF];
                    qed by MATCH_MP_TAC HERBRAND_INTERPRETATION, sufficient13;
                    interpretation (functions (IMAGE interp s),predicates (IMAGE interp s))
                    (minmodel (IMAGE interp s))
                    ==> interpretation (functions_term t,any) (minmodel (IMAGE interp s)) [second2]
                    proof
                      functions_term t SUBSET functions (IMAGE interp s) [sufficient14] by ASM_SIMP_TAC [HERBASE_FUNCTIONS], part, part2, part3, part4, part5, part6, hyp3;
                    qed by MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE, sufficient14;
                    interpretation (functions_term t,any) (minmodel (IMAGE interp s)) [sufficient12] by SUBGOAL_THEN
                      `interpretation (functions(IMAGE interp s),predicates(IMAGE interp s))
                                       (minmodel (IMAGE interp s))`
                      MP_TAC, part, part2, part3, part4, part5, part6, hyp3, first3, second2;
                  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, hyp3, sufficient12;
                end;
                exists any.
                    interpretation (functions_term t,any) (minmodel (IMAGE interp s)) /\
                    valuation (minmodel (IMAGE interp s)) v [sufficient10] by W ((o) ((o) ((o) EXISTS_TAC fst) dest_exists) snd), part, part2, part3, part4, part5, part6, hyp3, sufficient11;
              qed by MATCH_MP_TAC INTERPRETATION_TERMVAL, sufficient10;
            qed by SPEC_TAC (`(i:num->term) x`, `t:term`), part, part2, part3, part4, part5, part6, sufficient9;
          qed by SUBGOAL_THEN `i(x:num) IN herbase (functions (IMAGE interp s))`
            MP_TAC, part, part2, part3, part4, part5, part6, first2, second;
        qed by REWRITE_TAC [valuation; o_THM], sufficient8;
        thus interp cl IN IMAGE interp s by ASM_MESON_TAC [IN_IMAGE], part, part2, part3, part4, part5, part6;
      end;
      holds (minmodel (IMAGE interp s))
      (termval (minmodel (IMAGE interp s)) v o i)
      (interp cl)
      ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [second3]
      proof
        horn cl [first4] by ASM_MESON_TAC [DEFINITE_IMP_HORN], part, part2, part3, part4, part5, part6;
        horn cl
        ==> holds (minmodel (IMAGE interp s))
            (termval (minmodel (IMAGE interp s)) v o i)
            (interp cl)
        ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [second4]
        proof
          ALL atom (hypotheses cl) /\
          (if definite cl then atom (conclusion cl) else conclusion cl = False) /\
          (forall M v.
               (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               M
               v
               (interp cl) <=>
               (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               M
               v
               (ITLIST (-->) (hypotheses cl) (conclusion cl)))
          ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              (minmodel (IMAGE interp s))
              (termval (minmodel (IMAGE interp s)) v o i)
              (interp cl)
          ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              (minmodel (IMAGE interp s))
              v
              (formsubst i (conclusion cl)) [sufficient15]
          proof
            assume ALL atom (hypotheses cl) /\
            (if definite cl then atom (conclusion cl) else conclusion cl = False) /\
            (forall M v.
                 (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 M
                 v
                 (interp cl) <=>
                 (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 M
                 v
                 (ITLIST (-->) (hypotheses cl) (conclusion cl))) [hyp4];
            ALL atom (hypotheses cl) [part7] by MESON_TAC, hyp4;
            if definite cl then atom (conclusion cl) else conclusion cl = False [part8] by MESON_TAC, hyp4;
            forall M v.
                (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                M
                v
                (interp cl) <=>
                (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                M
                v
                (ITLIST (-->) (hypotheses cl) (conclusion cl)) [part9] by MESON_TAC, hyp4;
            (forall x.
                 MEM x (hypotheses cl)
                 ==> (holds (minmodel (IMAGE interp s)) v o formsubst i) x)
            ==> (exists p.
                     MEM p (hypotheses cl) /\
                     ~holds (minmodel (IMAGE interp s)) v (formsubst i p)) \/
                holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl))
            ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient21] by (REWRITE_TAC [o_THM] THEN MESON_TAC []), part, part2, part3, part4, part5, part7, part8, part9;
            ALL (holds (minmodel (IMAGE interp s)) v o formsubst i) (hypotheses cl)
            ==> (exists p.
                     MEM p (hypotheses cl) /\
                     ~holds (minmodel (IMAGE interp s)) v (formsubst i p)) \/
                holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl))
            ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient20] by REWRITE_TAC [GSYM ALL_MEM], sufficient21;
            ALL (holds (minmodel (IMAGE interp s)) v)
            (MAP (formsubst i) (hypotheses cl))
            ==> (exists p.
                     MEM p (hypotheses cl) /\
                     ~holds (minmodel (IMAGE interp s)) v (formsubst i p)) \/
                holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl))
            ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient19] by REWRITE_TAC [ALL_MAP], sufficient20;
            (exists p.
                 MEM p (hypotheses cl) /\
                 ~holds (minmodel (IMAGE interp s)) v (formsubst i p)) \/
            holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl))
            ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient18] by MATCH_MP_TAC, sufficient19, part6;
            (exists p.
                 MEM p (hypotheses cl) /\
                 ~holds (minmodel (IMAGE interp s))
                  (termval (minmodel (IMAGE interp s)) v o i)
                  p) \/
            holds (minmodel (IMAGE interp s))
            (termval (minmodel (IMAGE interp s)) v o i)
            (conclusion cl)
            ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient17] by REWRITE_TAC [GSYM HOLDS_FORMSUBST], sufficient18;
            holds (minmodel (IMAGE interp s))
            (termval (minmodel (IMAGE interp s)) v o i)
            (ITLIST (-->) (hypotheses cl) (conclusion cl))
            ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient16] by REWRITE_TAC [HOLDS_ITLIST_IMP], sufficient17;
          qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, part7, part8, part9, sufficient16;
        qed by DISCH_THEN
          ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
             (MATCH_MP HOLDS_HORN)), part, part2, part3, part4, part5, part6, sufficient15;
      qed by SUBGOAL_THEN `horn cl` MP_TAC, part, part2, part3, part4, part5, part6, first4, second4;
      (valuation (minmodel (IMAGE interp s))
       (termval (minmodel (IMAGE interp s)) v o i) /\
       interp cl IN IMAGE interp s
       ==> holds (minmodel (IMAGE interp s))
           (termval (minmodel (IMAGE interp s)) v o i)
           (interp cl))
      ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient7] by ANTS_TAC, part, part2, part3, part4, part5, part6, first, second3;
      (forall p.
           valuation (minmodel (IMAGE interp s))
           (termval (minmodel (IMAGE interp s)) v o i) /\
           p IN IMAGE interp s
           ==> holds (minmodel (IMAGE interp s))
               (termval (minmodel (IMAGE interp s)) v o i)
               p)
      ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient6] by DISCH_THEN ((o) MP_TAC (SPEC `interp cl`)), part, part2, part3, part4, part5, part6, sufficient7;
      (forall v p.
           valuation (minmodel (IMAGE interp s)) v /\ p IN IMAGE interp s
           ==> holds (minmodel (IMAGE interp s)) v p)
      ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient5] by DISCH_THEN
        ((o) MP_TAC
           (SPEC
              `termval (minmodel (IMAGE interp s)) (v:num->term) o (i:num->term)`)), part, part2, part3, part4, part5, part6, sufficient6;
      minmodel (IMAGE interp s) satisfies IMAGE interp s
      ==> holds (minmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient4] by REWRITE_TAC [satisfies], sufficient5;
    qed by MATCH_MP_TAC, sufficient4, fact;
  qed by CONV_TAC (ONCE_DEPTH_CONV ETA_CONV), part, part2, sufficient3;
  forall cl i ns.
      cl IN s /\
      (forall x. i x IN herbase (functions (IMAGE interp s))) /\
      (ALL2 :(num->form->bool)->(num)list->(form)list->bool)
      (\n p. holds (minmodel (IMAGE interp s)) v p)
      ns
      (MAP (formsubst i) (hypotheses cl))
      ==> holds (minmodel (IMAGE interp s)) v
          (formsubst i (conclusion cl)) [sufficient] by REWRITE_TAC [ALL2_TRIV], sufficient2;
qed by MATCH_MP_TAC gbackchain_INDUCT, sufficient;
|miz}));;

let GBACKCHAIN_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl)) /\
   atom(p) /\ (FV p = {}) /\ (!v. holds (minmodel (IMAGE interp s)) v p)
   ==> ?n. gbackchain s n p`,
  ("@binding:Logic/prolog.ml:465:4:GBACKCHAIN_COMPLETE:0", {miz|parameter s be (form->bool)->bool;
parameter p be form;
(!cl. cl IN s ==> definite cl) /\
atom p /\
FV p = {} /\
(!v. holds (minmodel (IMAGE interp s)) v p)
==> (?n. gbackchain s n p) [1]
proof
  (!cl. cl IN s ==> definite cl)
  ==> atom p /\
      FV p = {} /\
      (!v. holds (minmodel (IMAGE interp s)) v p)
  ==> (?n. gbackchain s n p) [2]
  proof
    assume !cl. cl IN s ==> definite cl [3];
    atom p
    ==> FV p = {} /\ (!v. holds (minmodel (IMAGE interp s)) v p)
    ==> (?n. gbackchain s n p) [4]
    proof
      assume atom p [5];
      FV p = {}
      ==> (!v H.
               Dom H = herbase (functions (IMAGE interp s)) /\
               Fun H = Fn /\
               H satisfies IMAGE interp s
               ==> holds H v p)
      ==> (?n. gbackchain s n p) [6]
      proof
        assume FV p = {} [7];
        !v.
            (!H.
                 Dom H = herbase (functions (IMAGE interp s)) /\
                 Fun H = Fn /\
                 H satisfies IMAGE interp s
                 ==> holds H v p)
            ==> (?n. gbackchain s n p) [8]
        proof
          let v be num->term;
          !P.
              (?l. p = Atom P l)
              ==> (herbase (functions (IMAGE interp s)),
                   Fn,
                   (\p tms. ?n. gbackchain s n (Atom p tms)) satisfies
                   IMAGE interp s
                   ==> holds
                       (herbase (functions (IMAGE interp s)),
                        Fn,
                        (\p tms. ?n. gbackchain s n (Atom p tms)))
                       v
                       p)
              ==> (?n. gbackchain s n p) [9]
          proof
            let P be num;
            !tms.
                FV (Atom P tms) = {}
                ==> atom (Atom P tms)
                ==> (herbase (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. gbackchain s n (Atom p tms)) satisfies
                     IMAGE interp s
                     ==> holds
                         (herbase (functions (IMAGE interp s)),
                          Fn,
                          (\p tms. ?n. gbackchain s n (Atom p tms)))
                         v
                         (Atom P tms))
                ==> (?n. gbackchain s n (Atom P tms)) [10]
            proof
              let tms be (term)list;
              assume FV (Atom P tms) = {} [11];
              assume atom (Atom P tms) [12];
              !n.
                  gbackchain s n
                  (Atom P
                  (MAP
                   (termval
                    (herbase (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. gbackchain s n (Atom p tms)))
                   v)
                  tms)) =
                  gbackchain s n (Atom P tms) [13]
              proof
                let n be num;
                (!x x'. ~(x IN FVT x' /\ MEM x' tms))
                ==> (!x.
                         MEM x tms
                         ==> termval
                             (herbase (functions (IMAGE interp s)),
                              Fn,
                              (\p tms. ?n. gbackchain s n (Atom p tms)))
                             v
                             x =
                             x) [14]
                proof
                  assume !x x'. ~(x IN FVT x' /\ MEM x' tms) [15];
                  !t.
                      MEM t tms
                      ==> termval
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                          v
                          t =
                          t [16]
                  proof
                    let t be term;
                    MEM t tms
                    ==> termval
                        (herbase (functions (IMAGE interp s)),
                         Fn,
                         (\p tms. ?n. gbackchain s n (Atom p tms)))
                        v
                        t =
                        t [17]
                    proof
                      assume MEM t tms [18];
                      !x. x IN FVT t ==> v x = V x [19]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,12,15,18;
                      termval
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      v
                      t =
                      termval
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      V
                      t [20]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_VALUATION),3,12,15,18,19;
                      Fun
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms))) =
                      Fn [21]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [Fun_DEF]),3,12,15,18;
                      !t.
                          termval
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                          V
                          t =
                          t [22]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_TRIV),3,12,15,18,21;
                      termval
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      V
                      t =
                      t [23]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,12,15,18,22;
                      termval
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      v
                      t =
                      termval
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      V
                      t /\
                      termval
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      V
                      t =
                      t [24]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,12,15,18,20,23;
                      ?y.
                          termval
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                          v
                          t =
                          y /\
                          y = t [25]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "termval(herbase (functions (IMAGE interp s)),\n                        Fn,(\\p tms. ?n. gbackchain s n (Atom p tms))) V t")),3,12,15,18,24;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),3,12,15,18,25;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),3,12,15,17;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),3,12,15,16;
                (!x. ~(?x'. ((\s. x IN s) o FVT) x' /\ MEM x' tms))
                ==> (!x.
                         MEM x tms
                         ==> termval
                             (herbase (functions (IMAGE interp s)),
                              Fn,
                              (\p tms. ?n. gbackchain s n (Atom p tms)))
                             v
                             x =
                             x) [26]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [o_THM; NOT_EXISTS_THM]),3,12,14;
                (!x. ~EX ((\s. x IN s) o FVT) tms)
                ==> ALL
                    (\x.
                         termval
                         (herbase (functions (IMAGE interp s)),
                          Fn,
                          (\p tms. ?n. gbackchain s n (Atom p tms)))
                         v
                         x =
                         x)
                    tms [27]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM; GSYM EX_MEM]),3,12,26;
                (!x. ~EX (\s. x IN s) (MAP FVT tms))
                ==> ALL
                    (\x.
                         termval
                         (herbase (functions (IMAGE interp s)),
                          Fn,
                          (\p tms. ?n. gbackchain s n (Atom p tms)))
                         v
                         x =
                         x)
                    tms [28]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EX_MAP]),3,12,27;
                FV (Atom P tms) = {}
                ==> ALL
                    (\x.
                         termval
                         (herbase (functions (IMAGE interp s)),
                          Fn,
                          (\p tms. ?n. gbackchain s n (Atom p tms)))
                         v
                         x =
                         x)
                    tms [29]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; FV; IN_LIST_UNION]),3,12,28;
                ALL
                (\x.
                     termval
                     (herbase (functions (IMAGE interp s)),
                      Fn,
                      (\p tms. ?n. gbackchain s n (Atom p tms)))
                     v
                     x =
                     x)
                tms [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "FV(Atom P tms) = {}")),3,12,11,29;
                MAP
                (termval
                 (herbase (functions (IMAGE interp s)),
                  Fn,
                  (\p tms. ?n. gbackchain s n (Atom p tms)))
                v)
                tms =
                tms [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ_DEGEN),3,12,11,30;
                Atom P
                (MAP
                 (termval
                  (herbase (functions (IMAGE interp s)),
                   Fn,
                   (\p tms. ?n. gbackchain s n (Atom p tms)))
                 v)
                tms) =
                Atom P tms [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,12,11,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,12,11,32;
              (\n.
                   gbackchain s n
                   (Atom P
                   (MAP
                    (termval
                     (herbase (functions (IMAGE interp s)),
                      Fn,
                      (\p tms. ?n. gbackchain s n (Atom p tms)))
                    v)
                   tms))) =
              (\n. gbackchain s n (Atom P tms)) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABS_TAC),3,12,11,13;
              (?n.
                   gbackchain s n
                   (Atom P
                   (MAP
                    (termval
                     (herbase (functions (IMAGE interp s)),
                      Fn,
                      (\p tms. ?n. gbackchain s n (Atom p tms)))
                    v)
                   tms))) =
              (?n. gbackchain s n (Atom P tms)) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,12,11,33;
              !v p'.
                  valuation
                  (herbase (functions (IMAGE interp s)),
                   Fn,
                   (\p tms. ?n. gbackchain s n (Atom p tms)))
                  v /\
                  p' IN IMAGE interp s
                  ==> holds
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      v
                      p' [35]
              proof
                let v be num->term;
                let p' be form;
                (!x. v x IN herbase (functions (IMAGE interp s)))
                ==> p' IN IMAGE interp s
                ==> holds
                    (herbase (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. gbackchain s n (Atom p tms)))
                    v
                    p' [36]
                proof
                  assume !x.
                             v x IN
                             herbase (functions (IMAGE interp s)) [37];
                  !cl.
                      cl IN s
                      ==> holds
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                          v
                          (interp cl) [38]
                  proof
                    let cl be form->bool;
                    assume cl IN s [39];
                    horn cl [40]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),3,12,11,37,39;
                    (!M v.
                         (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         M
                         v
                         (interp cl) =
                         (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         M
                         v
                         (ITLIST (-->) (hypotheses cl) (conclusion cl)))
                    ==> (if definite cl
                         then atom (conclusion cl)
                         else conclusion cl = False)
                    ==> ALL atom (hypotheses cl)
                    ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (herbase (functions (IMAGE interp s)),
                         Fn,
                         (\p tms. ?n. gbackchain s n (Atom p tms)))
                        v
                        (interp cl) [41]
                    proof
                      assume !M v.
                                 (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 M
                                 v
                                 (interp cl) =
                                 (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 M
                                 v
                                 (ITLIST (-->) (hypotheses cl)
                                 (conclusion cl)) [42];
                      assume if definite cl
                              then atom (conclusion cl)
                              else conclusion cl = False [43];
                      assume ALL atom (hypotheses cl) [44];
                      !gbmod.
                          herbase (functions (IMAGE interp s)),
                          Fn,
                          (\p tms. ?n. gbackchain s n (Atom p tms)) =
                          gbmod
                          ==> ALL (holds gbmod v) (hypotheses cl)
                          ==> holds gbmod v (conclusion cl) [45]
                      proof
                        let gbmod be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                        assume herbase (functions (IMAGE interp s)),
                               Fn,
                               (\p tms.
                                    ?n. gbackchain s n (Atom p tms)) =
                               gbmod [46];
                        !p' q l.
                            p' = Atom q l
                            ==> (?n.
                                     gbackchain s n
                                     (Atom q
                                     (MAP
                                      (termval
                                       (herbase
                                        (functions (IMAGE interp s)),
                                        Fn,
                                        (\p tms.
                                             ?n.
                                                 gbackchain s n
                                                 (Atom p tms)))
                                      v)
                                     l))) =
                                (?n.
                                     gbackchain s n
                                     (Atom q (MAP (termsubst v) l))) [47]
                        proof
                          let p' be form;
                          let q be num;
                          let l be (term)list;
                          p' = Atom q l
                          ==> (?n.
                                   gbackchain s n
                                   (Atom q
                                   (MAP
                                    (termval
                                     (herbase
                                      (functions (IMAGE interp s)),
                                      Fn,
                                      (\p tms.
                                           ?n.
                                               gbackchain s n
                                               (Atom p tms)))
                                    v)
                                   l))) =
                              (?n.
                                   gbackchain s n
                                   (Atom q (MAP (termsubst v) l))) [48]
                          proof
                            assume p' = Atom q l [49];
                            !n.
                                gbackchain s n
                                (Atom q
                                (MAP
                                 (termval
                                  (herbase (functions (IMAGE interp s)),
                                   Fn,
                                   (\p tms.
                                        ?n. gbackchain s n (Atom p tms)))
                                 v)
                                l)) =
                                gbackchain s n
                                (Atom q (MAP (termsubst v) l)) [50]
                            proof
                              let n be num;
                              !t.
                                  MEM t l
                                  ==> termval
                                      (herbase
                                       (functions (IMAGE interp s)),
                                       Fn,
                                       (\p tms.
                                            ?n.
                                                gbackchain s n
                                                (Atom p tms)))
                                      v
                                      t =
                                      termsubst v t [51]
                              proof
                                let t be term;
                                MEM t l
                                ==> termval
                                    (herbase
                                     (functions (IMAGE interp s)),
                                     Fn,
                                     (\p tms.
                                          ?n.
                                              gbackchain s n
                                              (Atom p tms)))
                                    v
                                    t =
                                    termsubst v t [52]
                                proof
                                  assume MEM t l [53];
                                  Fun
                                  (herbase (functions (IMAGE interp s)),
                                   Fn,
                                   (\p tms.
                                        ?n. gbackchain s n (Atom p tms))) =
                                  Fn [54]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Fun_DEF]),3,12,11,37,39,44,43,42,46,49,53;
                                  !v t.
                                      termsubst v t =
                                      termval
                                      (herbase
                                       (functions (IMAGE interp s)),
                                       Fn,
                                       (\p tms.
                                            ?n.
                                                gbackchain s n
                                                (Atom p tms)))
                                      v
                                      t [55]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_TERMVAL),3,12,11,37,39,44,43,42,46,49,53,54;
                                  !t.
                                      termsubst v t =
                                      termval
                                      (herbase
                                       (functions (IMAGE interp s)),
                                       Fn,
                                       (\p tms.
                                            ?n.
                                                gbackchain s n
                                                (Atom p tms)))
                                      v
                                      t [56]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->term"), (parse_term "v:num->term"))),3,12,11,37,39,44,43,42,46,49,53,55;
                                  termsubst v t =
                                  termval
                                  (herbase (functions (IMAGE interp s)),
                                   Fn,
                                   (\p tms.
                                        ?n. gbackchain s n (Atom p tms)))
                                  v
                                  t [57]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,12,11,37,39,44,43,42,46,49,53,56;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),3,12,11,37,39,44,43,42,46,49,53,57;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,12,11,37,39,44,43,42,46,49,52;
                              !x.
                                  MEM x l
                                  ==> termval
                                      (herbase
                                       (functions (IMAGE interp s)),
                                       Fn,
                                       (\p tms.
                                            ?n.
                                                gbackchain s n
                                                (Atom p tms)))
                                      v
                                      x =
                                      termsubst v x [58]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),3,12,11,37,39,44,43,42,46,49,51;
                              ALL
                              (\x.
                                   termval
                                   (herbase
                                    (functions (IMAGE interp s)),
                                    Fn,
                                    (\p tms.
                                         ?n.
                                             gbackchain s n
                                             (Atom p tms)))
                                   v
                                   x =
                                   termsubst v x)
                              l [59]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,12,11,37,39,44,43,42,46,49,58;
                              MAP
                              (termval
                               (herbase (functions (IMAGE interp s)),
                                Fn,
                                (\p tms.
                                     ?n. gbackchain s n (Atom p tms)))
                              v)
                              l =
                              MAP (termsubst v) l [60]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),3,12,11,37,39,44,43,42,46,49,59;
                              Atom q
                              (MAP
                               (termval
                                (herbase (functions (IMAGE interp s)),
                                 Fn,
                                 (\p tms.
                                      ?n. gbackchain s n (Atom p tms)))
                               v)
                              l) =
                              Atom q (MAP (termsubst v) l) [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,12,11,37,39,44,43,42,46,49,60;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,12,11,37,39,44,43,42,46,49,61;
                            (\n.
                                 gbackchain s n
                                 (Atom q
                                 (MAP
                                  (termval
                                   (herbase
                                    (functions (IMAGE interp s)),
                                    Fn,
                                    (\p tms.
                                         ?n.
                                             gbackchain s n
                                             (Atom p tms)))
                                  v)
                                 l))) =
                            (\n.
                                 gbackchain s n
                                 (Atom q (MAP (termsubst v) l))) [62]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),3,12,11,37,39,44,43,42,46,49,50;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,12,11,37,39,44,43,42,46,49,62;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,12,11,37,39,44,43,42,46,48;
                        !p q l.
                            p = Atom q l
                            ==> (?n.
                                     gbackchain s n
                                     (Atom q
                                     (MAP
                                      (termval
                                       (herbase
                                        (functions (IMAGE interp s)),
                                        Fn,
                                        (\p tms.
                                             ?n.
                                                 gbackchain s n
                                                 (Atom p tms)))
                                      v)
                                     l))) =
                                (?n.
                                     gbackchain s n
                                     (Atom q (MAP (termsubst v) l))) [63]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,12,11,37,39,44,43,42,46,47;
                        !p q l.
                            p = Atom q l
                            ==> Pred
                                (herbase (functions (IMAGE interp s)),
                                 Fn,
                                 (\p tms.
                                      ?n. gbackchain s n (Atom p tms)))
                                q
                                (MAP
                                 (termval
                                  (herbase (functions (IMAGE interp s)),
                                   Fn,
                                   (\p tms.
                                        ?n. gbackchain s n (Atom p tms)))
                                 v)
                                l) =
                                (?n.
                                     gbackchain s n
                                     (formsubst v (Atom q l))) [64]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF; formsubst]),3,12,11,37,39,44,43,42,46,63;
                        !p q l.
                            p = Atom q l
                            ==> holds
                                (herbase (functions (IMAGE interp s)),
                                 Fn,
                                 (\p tms.
                                      ?n. gbackchain s n (Atom p tms)))
                                v
                                (Atom q l) =
                                (?n.
                                     gbackchain s n
                                     (formsubst v (Atom q l))) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),3,12,11,37,39,44,43,42,46,64;
                        !p q l.
                            p = Atom q l
                            ==> holds gbmod v (Atom q l) =
                                (?n.
                                     gbackchain s n
                                     (formsubst v (Atom q l))) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "gbmod"),3,12,11,37,39,44,43,42,46,65;
                        !p.
                            atom p
                            ==> holds gbmod v p =
                                (?n. gbackchain s n (formsubst v p)) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ATOM; LEFT_IMP_EXISTS_THM]),3,12,11,37,39,44,43,42,46,66;
                        (!p.
                             atom p
                             ==> holds gbmod v p =
                                 (?n. gbackchain s n (formsubst v p)))
                        ==> ALL (holds gbmod v) (hypotheses cl)
                        ==> holds gbmod v (conclusion cl) [68]
                        proof
                          assume !p.
                                     atom p
                                     ==> holds gbmod v p =
                                         (?n.
                                              gbackchain s n
                                              (formsubst v p)) [69];
                          definite cl
                          ==> atom (conclusion cl)
                          ==> atom (conclusion cl) [70]
                          proof
                            assume definite cl [71];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),3,12,11,37,39,44,42,46,69,71;
                          ~definite cl
                          ==> conclusion cl = False
                          ==> atom (conclusion cl) [72]
                          proof
                            assume ~definite cl [73];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,12,11,37,39,44,42,46,69,73;
                          (if definite cl
                           then atom (conclusion cl)
                           else conclusion cl = False)
                          ==> atom (conclusion cl) [74]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,12,11,37,39,44,42,46,69,70,72;
                          atom (conclusion cl) [75]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_cond concl)))),3,12,11,37,39,44,43,42,46,69,74;
                          holds gbmod v (conclusion cl) =
                          (?n.
                               gbackchain s n
                               (formsubst v (conclusion cl))) [76]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,12,11,37,39,44,43,42,46,69,75;
                          (!x. MEM x (hypotheses cl) ==> atom x)
                          ==> (!x.
                                   MEM x (hypotheses cl)
                                   ==> holds gbmod v x) =
                              (!x.
                                   MEM x (hypotheses cl)
                                   ==> (?n.
                                            gbackchain s n
                                            (formsubst v x))) [77]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,12,11,37,39,43,42,46,69;
                          ALL atom (hypotheses cl)
                          ==> ALL (holds gbmod v) (hypotheses cl) =
                              ALL
                              (\p. ?n. gbackchain s n (formsubst v p))
                              (hypotheses cl) [78]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,12,11,37,39,43,42,46,69,77;
                          ALL (holds gbmod v) (hypotheses cl) =
                          ALL (\p. ?n. gbackchain s n (formsubst v p))
                          (hypotheses cl) [79]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL atom (hypotheses cl)")),3,12,11,37,39,44,43,42,46,69,78;
                          (ALL2 (gbackchain s) [] []) [80]
                            from REWRITE_TAC [ALL2];
                          (?ns. ALL2 (gbackchain s) ns []) [81]
                            by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:num list")),80;
                          ALL (\p. ?n. gbackchain s n (formsubst v p))
                          []
                          ==> (?ns.
                                   ALL2 (gbackchain s) ns
                                   (MAP (formsubst v) [])) [82]
                            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL; MAP]),81;
                          !h t.
                              (ALL
                               (\p. ?n. gbackchain s n (formsubst v p))
                               t
                               ==> (?ns.
                                        ALL2 (gbackchain s) ns
                                        (MAP (formsubst v) t)))
                              ==> ALL
                                  (\p.
                                       ?n.
                                           gbackchain s n
                                           (formsubst v p))
                                  (CONS h t)
                              ==> (?ns.
                                       ALL2 (gbackchain s) ns
                                       (MAP (formsubst v) (CONS h t))) [83]
                          proof
                            let h be form;
                            let t be (form)list;
                            assume ALL
                                   (\p.
                                        ?n.
                                            gbackchain s n
                                            (formsubst v p))
                                   t
                                   ==> (?ns.
                                            ALL2 (gbackchain s) ns
                                            (MAP (formsubst v) t)) [84];
                            !n.
                                ALL
                                (\p.
                                     ?n. gbackchain s n (formsubst v p))
                                t
                                ==> gbackchain s n (formsubst v h)
                                ==> (?ns.
                                         ALL2 (gbackchain s) ns
                                         (CONS (formsubst v h)
                                         (MAP (formsubst v) t))) [85]
                            proof
                              let n be num;
                              assume ALL
                                     (\p.
                                          ?n.
                                              gbackchain s n
                                              (formsubst v p))
                                     t [86];
                              assume gbackchain s n (formsubst v h) [87];
                              !ns.
                                  ALL2 (gbackchain s) ns
                                  (MAP (formsubst v) t)
                                  ==> (?ns.
                                           ALL2 (gbackchain s) ns
                                           (CONS (formsubst v h)
                                           (MAP (formsubst v) t))) [88]
                              proof
                                let ns be (num)list;
                                assume ALL2 (gbackchain s) ns
                                       (MAP (formsubst v) t) [89];
                                ALL2 (gbackchain s) (CONS n ns)
                                (CONS (formsubst v h)
                                (MAP (formsubst v) t)) [90]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ALL2]),87,86,89;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "CONS (n:num) ns")),87,86,89,90;
                              (?ns.
                                   ALL2 (gbackchain s) ns
                                   (MAP (formsubst v) t))
                              ==> (?ns.
                                       ALL2 (gbackchain s) ns
                                       (CONS (formsubst v h)
                                       (MAP (formsubst v) t))) [91]
                                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "ns:num list"))),87,86,88;
                              (ALL
                               (\p. ?n. gbackchain s n (formsubst v p))
                               t
                               ==> (?ns.
                                        ALL2 (gbackchain s) ns
                                        (MAP (formsubst v) t)))
                              ==> (?ns.
                                       ALL2 (gbackchain s) ns
                                       (CONS (formsubst v h)
                                       (MAP (formsubst v) t))) [92]
                                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),87,86,91;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_imp)) concl)),84,87,86,92;
                            (?n. gbackchain s n (formsubst v h)) /\
                            ALL
                            (\p. ?n. gbackchain s n (formsubst v p))
                            t
                            ==> (?ns.
                                     ALL2 (gbackchain s) ns
                                     (CONS (formsubst v h)
                                     (MAP (formsubst v) t))) [93]
                              by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "n:num")) ASSUME_TAC)),84,85;
                          qed
                            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP]),84,93;
                          !l.
                              ALL
                              (\p. ?n. gbackchain s n (formsubst v p))
                              l
                              ==> (?ns.
                                       ALL2 (gbackchain s) ns
                                       (MAP (formsubst v) l)) [94]
                            by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),82,83;
                          ALL (\p. ?n. gbackchain s n (formsubst v p))
                          (hypotheses cl)
                          ==> (?ns.
                                   ALL2 (gbackchain s) ns
                                   (MAP (formsubst v) (hypotheses cl))) [95]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "hypotheses cl"), (parse_term "l:form list"))),3,12,11,37,39,44,43,42,46,69,94;
                          !ns.
                              ALL2 (gbackchain s) ns
                              (MAP (formsubst v) (hypotheses cl))
                              ==> (?n.
                                       gbackchain s n
                                       (formsubst v (conclusion cl))) [96]
                          proof
                            let ns be (num)list;
                            assume ALL2 (gbackchain s) ns
                                   (MAP (formsubst v) (hypotheses cl)) [97];
                            cl IN s /\
                            (!x.
                                 v x IN
                                 herbase (functions (IMAGE interp s))) /\
                            ALL2 (gbackchain s) ns
                            (MAP (formsubst v) (hypotheses cl)) [98]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,12,11,37,39,44,43,42,46,69,97;
                            gbackchain s (ITLIST (+) ns 1)
                            (formsubst v (conclusion cl)) [99]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC gbackchain_RULES),3,12,11,37,39,44,43,42,46,69,97,98;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ITLIST (+) ns 1")),3,12,11,37,39,44,43,42,46,69,97,99;
                          (?ns.
                               ALL2 (gbackchain s) ns
                               (MAP (formsubst v) (hypotheses cl)))
                          ==> (?n.
                                   gbackchain s n
                                   (formsubst v (conclusion cl))) [100]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "ns:num list"))),3,12,11,37,39,44,43,42,46,69,96;
                          (ALL (\p. ?n. gbackchain s n (formsubst v p))
                           (hypotheses cl)
                           ==> (?ns.
                                    ALL2 (gbackchain s) ns
                                    (MAP (formsubst v) (hypotheses cl)))) /\
                          ((?ns.
                                ALL2 (gbackchain s) ns
                                (MAP (formsubst v) (hypotheses cl)))
                           ==> (?n.
                                    gbackchain s n
                                    (formsubst v (conclusion cl)))) [101]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,12,11,37,39,44,43,42,46,69,95,100;
                          ?b.
                              (ALL
                               (\p. ?n. gbackchain s n (formsubst v p))
                               (hypotheses cl)
                               ==> b) /\
                              (b
                               ==> (?n.
                                        gbackchain s n
                                        (formsubst v (conclusion cl)))) [102]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "?ns. ALL2 (gbackchain s) ns (MAP (formsubst v) (hypotheses cl))")),3,12,11,37,39,44,43,42,46,69,101;
                          ALL (\p. ?n. gbackchain s n (formsubst v p))
                          (hypotheses cl)
                          ==> (?n.
                                   gbackchain s n
                                   (formsubst v (conclusion cl))) [103]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "!b. (a ==> b) /\\ (b ==> c) ==> a ==> c"))),3,12,11,37,39,44,43,42,46,69,102;
                          ALL (holds gbmod v) (hypotheses cl)
                          ==> (?n.
                                   gbackchain s n
                                   (formsubst v (conclusion cl))) [104] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ALL (holds gbmod v) (hypotheses cl) <=>\n    ALL (\\p. ?n. gbackchain s n (formsubst v p)) (hypotheses cl)")
  SUBST1_TAC),3,12,11,37,39,44,43,42,46,69,79,103;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "holds gbmod v (conclusion cl) <=>\n    ?n. gbackchain s n (formsubst v (conclusion cl))")
  SUBST1_TAC),3,12,11,37,39,44,43,42,46,69,76,104;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. atom p ==> (holds gbmod v p <=>\n                    ?n. gbackchain s n (formsubst v p))")
  ASSUME_TAC),3,12,11,37,39,44,43,42,46,67,68;
                      ALL
                      (holds
                       (herbase (functions (IMAGE interp s)),
                        Fn,
                        (\p tms. ?n. gbackchain s n (Atom p tms)))
                      v)
                      (hypotheses cl)
                      ==> holds
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                          v
                          (conclusion cl) [105]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "gbmod = herbase (functions (IMAGE interp s)),\n                      Fn,\n                      (\\p tms. ?n. gbackchain s n (Atom p tms))")),3,12,11,37,39,44,43,42,45;
                      ALL
                      (\p.
                           holds
                           (herbase (functions (IMAGE interp s)),
                            Fn,
                            (\p tms. ?n. gbackchain s n (Atom p tms)))
                           v
                           p)
                      (hypotheses cl)
                      ==> holds
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                          v
                          (conclusion cl) [106]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),3,12,11,37,39,44,43,42,105;
                      (!p.
                           MEM p (hypotheses cl)
                           ==> holds
                               (herbase (functions (IMAGE interp s)),
                                Fn,
                                (\p tms.
                                     ?n. gbackchain s n (Atom p tms)))
                               v
                               p)
                      ==> holds
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                          v
                          (conclusion cl) [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MEM]),3,12,11,37,39,44,43,42,106;
                      (!p.
                           ~(MEM p (hypotheses cl) /\
                             ~holds
                              (herbase (functions (IMAGE interp s)),
                               Fn,
                               (\p tms.
                                    ?n. gbackchain s n (Atom p tms)))
                              v
                              p))
                      ==> holds
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                          v
                          (conclusion cl) [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ ~b) <=> a ==> b")]),3,12,11,37,39,44,43,42,107;
                      (?p.
                           MEM p (hypotheses cl) /\
                           ~holds
                            (herbase (functions (IMAGE interp s)),
                             Fn,
                             (\p tms. ?n. gbackchain s n (Atom p tms)))
                            v
                            p) \/
                      holds
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      v
                      (conclusion cl) [109]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b <=> ~a ==> b"); NOT_EXISTS_THM]),3,12,11,37,39,44,43,42,108;
                      holds
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      v
                      (ITLIST (-->) (hypotheses cl) (conclusion cl)) [110]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),3,12,11,37,39,44,43,42,109;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,12,11,37,39,44,43,42,110;
                    ALL atom (hypotheses cl) /\
                    (if definite cl
                     then atom (conclusion cl)
                     else conclusion cl = False) /\
                    (!M v.
                         (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         M
                         v
                         (interp cl) =
                         (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         M
                         v
                         (ITLIST (-->) (hypotheses cl) (conclusion cl)))
                    ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (herbase (functions (IMAGE interp s)),
                         Fn,
                         (\p tms. ?n. gbackchain s n (Atom p tms)))
                        v
                        (interp cl) [111]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),3,12,11,37,39,41;
                    horn cl
                    ==> holds
                        (herbase (functions (IMAGE interp s)),
                         Fn,
                         (\p tms. ?n. gbackchain s n (Atom p tms)))
                        v
                        (interp cl) [112] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),3,12,11,37,39,111;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") MP_TAC),3,12,11,37,39,40,112;
                  (?x. p' = interp x /\ x IN s)
                  ==> holds
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      v
                      p' [113] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "cl:form->bool")
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))),3,12,11,37,38;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),3,12,11,37,113;
                (!x. v x IN herbase (functions (IMAGE interp s))) /\
                p' IN IMAGE interp s
                ==> holds
                    (herbase (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. gbackchain s n (Atom p tms)))
                    v
                    p' [114]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,12,11,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF]),3,12,11,114;
              !v p.
                  valuation
                  (herbase (functions (IMAGE interp s)),
                   Fn,
                   (\p tms. ?n. gbackchain s n (Atom p tms)))
                  v /\
                  p IN IMAGE interp s
                  ==> holds
                      (herbase (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. gbackchain s n (Atom p tms)))
                      v
                      p [115]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),3,12,11,35;
              herbase (functions (IMAGE interp s)),
              Fn,
              (\p tms. ?n. gbackchain s n (Atom p tms)) satisfies
              IMAGE interp s [116]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [satisfies]),3,12,11,115;
              (?n.
                   gbackchain s n
                   (Atom P
                   (MAP
                    (termval
                     (herbase (functions (IMAGE interp s)),
                      Fn,
                      (\p tms. ?n. gbackchain s n (Atom p tms)))
                    v)
                   tms))) =
              (?n. gbackchain s n (Atom P tms)) /\
              herbase (functions (IMAGE interp s)),
              Fn,
              (\p tms. ?n. gbackchain s n (Atom p tms)) satisfies
              IMAGE interp s [117]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,12,11,34,116;
              (herbase (functions (IMAGE interp s)),
               Fn,
               (\p tms. ?n. gbackchain s n (Atom p tms)) satisfies
               IMAGE interp s
               ==> (?n.
                        gbackchain s n
                        (Atom P
                        (MAP
                         (termval
                          (herbase (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. gbackchain s n (Atom p tms)))
                         v)
                        tms))))
              ==> (?n. gbackchain s n (Atom P tms)) [118]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> c) /\\ a ==> (a ==> b) ==> c"))),3,12,11,117;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [holds; Pred_DEF]),3,12,11,118;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "tms:term list") SUBST_ALL_TAC)),3,5,7,10;
          (herbase (functions (IMAGE interp s)),
           Fn,
           (\p tms. ?n. gbackchain s n (Atom p tms)) satisfies
           IMAGE interp s
           ==> holds
               (herbase (functions (IMAGE interp s)),
                Fn,
                (\p tms. ?n. gbackchain s n (Atom p tms)))
               v
               p)
          ==> (?n. gbackchain s n p) [119] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "P:num") MP_TAC)
     (GEN_REWRITE_RULE I [ATOM]))),3,5,7,9;
          (Dom
           (herbase (functions (IMAGE interp s)),
            Fn,
            (\p tms. ?n. gbackchain s n (Atom p tms))) =
           herbase (functions (IMAGE interp s)) /\
           Fun
           (herbase (functions (IMAGE interp s)),
            Fn,
            (\p tms. ?n. gbackchain s n (Atom p tms))) =
           Fn /\
           herbase (functions (IMAGE interp s)),
           Fn,
           (\p tms. ?n. gbackchain s n (Atom p tms)) satisfies
           IMAGE interp s
           ==> holds
               (herbase (functions (IMAGE interp s)),
                Fn,
                (\p tms. ?n. gbackchain s n (Atom p tms)))
               v
               p)
          ==> (?n. gbackchain s n p) [120]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF]),3,5,7,119;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "herbase(functions(IMAGE interp s)),Fn,\n    (\\p tms. ?n. gbackchain s n (Atom p tms))")))),3,5,7,120;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "v:num->term")))),3,5,7,8;
      FV p = {} /\
      (!v H.
           Dom H = herbase (functions (IMAGE interp s)) /\
           Fun H = Fn /\
           H satisfies IMAGE interp s
           ==> holds H v p)
      ==> (?n. gbackchain s n p) [121]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP MINMODEL_MINIMAL th])),3,5,121;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Combine these results.                                                    *)
(* ------------------------------------------------------------------------- *)

let GBACKCHAIN_MINIMAL = Miz3_inline.prove
 (`!s p. (!cl. cl IN s ==> definite cl) /\ atom p /\ (FV p = {})
         ==> !v. holds (minmodel (IMAGE interp s)) v p <=> ?n. gbackchain s n p`,
  ("@binding:Logic/prolog.ml:558:4:GBACKCHAIN_MINIMAL:0", {miz|!s p.
    (!cl. cl IN s ==> definite cl) /\ atom p /\ FV p = {}
    ==> (!v.
             holds (minmodel (IMAGE interp s)) v p =
             (?n. gbackchain s n p)) [1]
proof
  !v s p.
      FV p = {}
      ==> atom p
      ==> (!cl. cl IN s ==> definite cl)
      ==> holds (minmodel (IMAGE interp s)) v p =
          (?n. gbackchain s n p) [2]
  proof
    let v be num->term;
    let s be (form->bool)->bool;
    let p be form;
    assume FV p = {} [3];
    assume atom p [4];
    assume !cl. cl IN s ==> definite cl [5];
    holds (minmodel (IMAGE interp s)) v p ==> (?n. gbackchain s n p) [6]
    proof
      assume holds (minmodel (IMAGE interp s)) v p [7];
      !v'. holds (minmodel (IMAGE interp s)) v' p [8]
      proof
        let v' be num->term;
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [HOLDS_VALUATION; NOT_IN_EMPTY]),5,4,3,7;
      !v. holds (minmodel (IMAGE interp s)) v p [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),5,4,3,7,8;
      (!cl. cl IN s ==> definite cl) /\
      atom p /\
      FV p = {} /\
      (!v. holds (minmodel (IMAGE interp s)) v p) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC GBACKCHAIN_COMPLETE),5,4,3,7,10;
    (?n. gbackchain s n p) ==> holds (minmodel (IMAGE interp s)) v p [11]
    proof
      assume ?n. gbackchain s n p [12];
      !summat.
          herbase (functions (IMAGE interp s)) =
          herbase (FST (functions (IMAGE interp s),predicates summat)) [13]
      proof
        let summat be form->bool;
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [FST]),5,4,3,12;
      ?L.
          herbase (functions (IMAGE interp s)) =
          herbase
          ((FST :(num#num->bool)#(num#num->bool)->num#num->bool) L) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions(IMAGE interp s),predicates summat")),5,4,3,12,13;
      ?L. herbrand L (minmodel (IMAGE interp s)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [herbrand; minmodel; Dom_DEF; Fun_DEF]),5,4,3,12,14;
      ~(Dom (minmodel (IMAGE interp s)) = {}) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HERBRAND_NONEMPTY),5,4,3,12,15;
      ?w. valuation (minmodel (IMAGE interp s)) w [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC VALUATION_EXISTS),5,4,3,12,16;
      !w.
          valuation (minmodel (IMAGE interp s)) w
          ==> holds (minmodel (IMAGE interp s)) v p [18]
      proof
        let w be num->term;
        assume valuation (minmodel (IMAGE interp s)) w [19];
        (!cl. cl IN s ==> definite cl) /\
        valuation (minmodel (IMAGE interp s)) w [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,19;
        !n p.
            gbackchain s n p ==> holds (minmodel (IMAGE interp s)) w p [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC GBACKCHAIN_SOUND),5,4,3,19,20;
        !p n.
            gbackchain s n p ==> holds (minmodel (IMAGE interp s)) w p [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),5,4,3,19,21;
        !n. gbackchain s n p ==> holds (minmodel (IMAGE interp s)) w p [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "p:form"), (parse_term "p:form"))),5,4,3,19,22;
        (?n. gbackchain s n p)
        ==> holds (minmodel (IMAGE interp s)) w p [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,19,23;
        holds (minmodel (IMAGE interp s)) w p [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?n. gbackchain s n p")),5,4,3,12,19,24;
        holds (minmodel (IMAGE interp s)) w p
        ==> holds (minmodel (IMAGE interp s)) v p [26]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [HOLDS_VALUATION; NOT_IN_EMPTY]),5,4,3,12,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "holds (minmodel (IMAGE interp s)) w p") MP_TAC),5,4,3,12,19,25,26;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?w. valuation (minmodel (IMAGE interp s)) w")
  (X_CHOOSE_TAC (parse_term "w:num->term"))),5,4,3,12,17,18;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,6,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A free-variable version, also considering valuation restriction.          *)
(* (This doesn't really matter for the ground case, above.)                  *)
(* ------------------------------------------------------------------------- *)

let iminmodel = new_definition
  `iminmodel s =
     terms(functions s),
     Fn,
     (\p zs. !C. (Dom(C) = terms(functions s)) /\
                 (Fun(C) = Fn) /\
                 (!v p. p IN s /\ valuation C v ==> holds C v p)
                 ==> Pred(C) p zs)`;;

let IMINMODEL_MINIMAL = Miz3_inline.prove
 (`!p v s.
      atom p
      ==> (holds (iminmodel s) v p <=>
           !C. (Dom(C) = terms(functions s)) /\
               (Fun(C) = Fn) /\
               (!v q. q IN s /\ valuation C v ==> holds C v q)
               ==> holds C v p)`,
  ("@binding:Logic/prolog.ml:597:4:IMINMODEL_MINIMAL:0", {miz|!p v s. (atom p
==> (holds (iminmodel s) v p <=>
     (forall C.
          Dom C = terms (functions s) /\
          Fun C = Fn /\
          (forall v q. q IN s /\ valuation C v ==> holds C v q)
          ==> holds C v p)))
proof
  let p be form;
  let v be num->term;
  let s be form->bool;
  now [sufficient2]
    let p be num;
    let args be (term)list;
    thus ((((==>) :bool->bool->bool)
      ((((=) :form->form->bool) (p :form))
       (((Atom :num->(term)list->form) (p :num)) (args :(term)list))))
     ((((=) :bool->bool->bool)
       ((((holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((iminmodel :(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (s :form->bool))) (v :num->term)) (p :form)))
      (((!) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
       (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :(term->bool)->(term->bool)->bool)
              ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
             ((terms :(num#num->bool)->term->bool)
              ((functions :(form->bool)->num#num->bool) (s :form->bool)))))
           ((((/\) :bool->bool->bool)
             ((((=) :(num->(term)list->term)->(num->(term)list->term)->bool)
               ((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
              (Fn :num->(term)list->term)))
            (((!) :((num->term)->bool)->bool)
             (\(v :num->term).
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (q :form))
                     (s :form->bool)))
                   (((valuation :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                     (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                    (v :num->term))))
                 ((((holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                   (v :num->term)) (q :form))))))))))
         ((((holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v :num->term)) (p :form)))))))
    proof
      now [sufficient7]
        let C be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
        thus (\C.
             Dom C = terms (functions s) /\
             Fun C = Fn /\
             (forall v p. p IN s /\ valuation C v ==> holds C v p)
             ==> Pred C p
                 (MAP
                  (termval
                   (terms (functions s),
                    Fn,
                    (\p zs.
                         forall C.
                             Dom C = terms (functions s) /\
                             Fun C = Fn /\
                             (forall v p.
                                  p IN s /\ valuation C v ==> holds C v p)
                             ==> Pred C p zs))
                  v)
                 args))
        C <=>
        (\C.
             Dom C = terms (functions s) /\
             Fun C = Fn /\
             (forall v q. q IN s /\ valuation C v ==> holds C v q)
             ==> Pred C p (MAP (termval C v) args))
        C
        proof
          Dom C = terms (functions s) /\
          Fun C = Fn /\
          (forall v p. p IN s /\ valuation C v ==> holds C v p)
          ==> (Pred C p
               (MAP
                (termval
                 (terms (functions s),
                  Fn,
                  (\p zs.
                       forall C.
                           Dom C = terms (functions s) /\
                           Fun C = Fn /\
                           (forall v p. p IN s /\ valuation C v ==> holds C v p)
                           ==> Pred C p zs))
                v)
               args) <=>
               Pred C p (MAP (termval C v) args)) [sufficient9]
          proof
            assume Dom C = terms (functions s) /\
            Fun C = Fn /\
            (forall v p. p IN s /\ valuation C v ==> holds C v p) [hyp];
            now [sufficient12]
              let w be num->term;
              thus termval
              (terms (functions s),
               Fn,
               (\p zs.
                    forall C.
                        Dom C = terms (functions s) /\
                        Fun C = Fn /\
                        (forall v p. p IN s /\ valuation C v ==> holds C v p)
                        ==> Pred C p zs))
              w =
              termval C w
              proof
                now [sufficient14]
                  let t be term;
                  thus termval
                  (terms (functions s),
                   Fn,
                   (\p zs.
                        forall C.
                            Dom C = terms (functions s) /\
                            Fun C = Fn /\
                            (forall v p. p IN s /\ valuation C v ==> holds C v p)
                            ==> Pred C p zs))
                  w
                  t =
                  termval C w t
                  proof
                    forall f zs.
                        f,LENGTH zs IN functions_term t
                        ==> Fun
                            (terms (functions s),
                             Fn,
                             (\p zs.
                                  forall C.
                                      Dom C = terms (functions s) /\
                                      Fun C = Fn /\
                                      (forall v p. p IN s /\ valuation C v ==> holds C v p)
                                      ==> Pred C p zs))
                            f
                            zs =
                            Fun C f zs [sufficient16] by ASM_REWRITE_TAC [Fun_DEF], hyp;
                    forall w.
                        termval
                        (terms (functions s),
                         Fn,
                         (\p zs.
                              forall C.
                                  Dom C = terms (functions s) /\
                                  Fun C = Fn /\
                                  (forall v p. p IN s /\ valuation C v ==> holds C v p)
                                  ==> Pred C p zs))
                        w
                        t =
                        termval C w t [sufficient15] by MATCH_MP_TAC TERMVAL_FUNCTIONS, sufficient16;
                  qed by SPEC_TAC (`w:num->term`, `w:num->term`), hyp, sufficient15;
                end;
                forall x.
                    termval
                    (terms (functions s),
                     Fn,
                     (\p zs.
                          forall C.
                              Dom C = terms (functions s) /\
                              Fun C = Fn /\
                              (forall v p. p IN s /\ valuation C v ==> holds C v p)
                              ==> Pred C p zs))
                    w
                    x =
                    termval C w x [sufficient13] by X_GEN_TAC `t:term`, hyp, sufficient14;
              qed by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient13;
            end;
            forall x.
                termval
                (terms (functions s),
                 Fn,
                 (\p zs.
                      forall C.
                          Dom C = terms (functions s) /\
                          Fun C = Fn /\
                          (forall v p. p IN s /\ valuation C v ==> holds C v p)
                          ==> Pred C p zs))
                x =
                termval C x [sufficient11] by X_GEN_TAC `w:num->term`, hyp, sufficient12;
            termval
            (terms (functions s),
             Fn,
             (\p zs.
                  forall C.
                      Dom C = terms (functions s) /\
                      Fun C = Fn /\
                      (forall v p. p IN s /\ valuation C v ==> holds C v p)
                      ==> Pred C p zs)) =
            termval C [sufficient10] by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient11;
          qed by SUBGOAL_THEN
            `termval
              (terms (functions s),
               Fn,
               (\p zs.
                    !C. (Dom C = terms (functions s)) /\ (Fun C = Fn) /\
                        (!v p. p IN s /\ valuation C v ==> holds C v p)
                        ==> Pred C p zs)) =
              termval C`
            (fun th -> REWRITE_TAC [th]), hyp, sufficient10;
          Dom C = terms (functions s) /\
          Fun C = Fn /\
          (forall v p. p IN s /\ valuation C v ==> holds C v p)
          ==> Pred C p
              (MAP
               (termval
                (terms (functions s),
                 Fn,
                 (\p zs.
                      forall C.
                          Dom C = terms (functions s) /\
                          Fun C = Fn /\
                          (forall v p. p IN s /\ valuation C v ==> holds C v p)
                          ==> Pred C p zs))
               v)
              args) <=>
          Dom C = terms (functions s) /\
          Fun C = Fn /\
          (forall v q. q IN s /\ valuation C v ==> holds C v q)
          ==> Pred C p (MAP (termval C v) args) [sufficient8] by MATCH_MP_TAC
            (TAUT `(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))`), sufficient9;
        qed by REWRITE_TAC [], sufficient8;
      end;
      forall x.
          (\C.
               Dom C = terms (functions s) /\
               Fun C = Fn /\
               (forall v p. p IN s /\ valuation C v ==> holds C v p)
               ==> Pred C p
                   (MAP
                    (termval
                     (terms (functions s),
                      Fn,
                      (\p zs.
                           forall C.
                               Dom C = terms (functions s) /\
                               Fun C = Fn /\
                               (forall v p.
                                    p IN s /\ valuation C v ==> holds C v p)
                               ==> Pred C p zs))
                    v)
                   args))
          x <=>
          (\C.
               Dom C = terms (functions s) /\
               Fun C = Fn /\
               (forall v q. q IN s /\ valuation C v ==> holds C v q)
               ==> Pred C p (MAP (termval C v) args))
          x [sufficient6] by X_GEN_TAC
        `C:(term->bool)#((num->((term)list->term))#(num->((term)list->bool)))`, sufficient7;
      (\C.
           Dom C = terms (functions s) /\
           Fun C = Fn /\
           (forall v p. p IN s /\ valuation C v ==> holds C v p)
           ==> Pred C p
               (MAP
                (termval
                 (terms (functions s),
                  Fn,
                  (\p zs.
                       forall C.
                           Dom C = terms (functions s) /\
                           Fun C = Fn /\
                           (forall v p.
                                p IN s /\ valuation C v ==> holds C v p)
                           ==> Pred C p zs))
                v)
               args)) =
      (\C.
           Dom C = terms (functions s) /\
           Fun C = Fn /\
           (forall v q. q IN s /\ valuation C v ==> holds C v q)
           ==> Pred C p (MAP (termval C v) args)) [sufficient5] by GEN_REWRITE_TAC I [FUN_EQ_THM], sufficient6;
      (forall C.
           Dom C = terms (functions s) /\
           Fun C = Fn /\
           (forall v p. p IN s /\ valuation C v ==> holds C v p)
           ==> Pred C p
               (MAP
                (termval
                 (terms (functions s),
                  Fn,
                  (\p zs.
                       forall C.
                           Dom C = terms (functions s) /\
                           Fun C = Fn /\
                           (forall v p.
                                p IN s /\ valuation C v ==> holds C v p)
                           ==> Pred C p zs))
                v)
               args)) <=>
      (forall C.
           Dom C = terms (functions s) /\
           Fun C = Fn /\
           (forall v q. q IN s /\ valuation C v ==> holds C v q)
           ==> Pred C p (MAP (termval C v) args)) [sufficient4] by AP_TERM_TAC, sufficient5;
      holds (iminmodel s) v (Atom p args) <=>
      (forall C.
           Dom C = terms (functions s) /\
           Fun C = Fn /\
           (forall v q. q IN s /\ valuation C v ==> holds C v q)
           ==> holds C v (Atom p args)) [sufficient3] by REWRITE_TAC [holds; iminmodel; Pred_DEF; Fun_DEF], sufficient4;
    qed by DISCH_THEN SUBST_ALL_TAC, sufficient3;
  end;
  forall q l.
      p = Atom q l
      ==> (holds (iminmodel s) v p <=>
           (forall C.
                Dom C = terms (functions s) /\
                Fun C = Fn /\
                (forall v q. q IN s /\ valuation C v ==> holds C v q)
                ==> holds C v p)) [sufficient] by MAP_EVERY X_GEN_TAC [`p:num`; `args:term list`], sufficient2;
qed by REWRITE_TAC [ATOM; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let IMINMODEL_MODEL = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl))
   ==> !v p. p IN s /\ (!x. v(x) IN terms(functions(IMAGE interp s)))
             ==> holds (iminmodel(IMAGE interp s)) v (interp p)`,
  ("@binding:Logic/prolog.ml:631:4:IMINMODEL_MODEL:0", {miz|parameter s be (form->bool)->bool;
(forall cl. cl IN s ==> definite cl)
==> (forall v p.
         p IN s /\
         (forall x. v x IN terms (functions (IMAGE interp s)))
         ==> holds (iminmodel (IMAGE interp s)) v (interp p))
proof
  assume forall cl. cl IN s ==> definite cl [hyp];
  now [sufficient3]
    let cl be form->bool;
    thus cl IN s
    ==> (forall v.
             (forall x. v x IN terms (functions (IMAGE interp s)))
             ==> holds (iminmodel (IMAGE interp s)) v (interp cl))
    proof
      assume cl IN s [hyp2];
      definite cl [fact] by ASM_MESON_TAC [], hyp, hyp2;
      horn cl [fact2] by ASM_MESON_TAC [DEFINITE_IMP_HORN], hyp, hyp2, fact;
      now [sufficient5]
        let asm be (form)list;
        let c be form;
        assume hypotheses cl = asm [hyp3];
        assume conclusion cl = c [hyp4];
        thus ALL atom asm /\
        (if definite cl then atom c else c = False) /\
        (forall M v.
             (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             M
             v
             (interp cl) <=>
             (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             M
             v
             (ITLIST (-->) asm c))
        ==> (forall v.
                 (forall x. v x IN terms (functions (IMAGE interp s)))
                 ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (iminmodel (IMAGE interp s))
                     v
                     (interp cl))
        proof
          ALL atom asm /\
          atom c /\
          (forall M v.
               (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               M
               v
               (interp cl) <=>
               (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               M
               v
               (ITLIST (-->) asm c))
          ==> (forall v.
                   (forall x. v x IN terms (functions (IMAGE interp s)))
                   ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (iminmodel (IMAGE interp s))
                       v
                       (interp cl)) [sufficient6]
          proof
            assume ALL atom asm /\
            atom c /\
            (forall M v.
                 (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 M
                 v
                 (interp cl) <=>
                 (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 M
                 v
                 (ITLIST (-->) asm c)) [hyp5];
            forall v.
                (forall x. v x IN terms (functions (IMAGE interp s)))
                ==> holds (iminmodel (IMAGE interp s)) v (ITLIST (-->) asm c) [sufficient7]
            proof
              let v be num->term;
              assume forall x. v x IN terms (functions (IMAGE interp s)) [hyp6];
              ALL (holds (iminmodel (IMAGE interp s)) v) asm
              ==> (forall C.
                       Dom C = terms (functions (IMAGE interp s)) /\
                       Fun C = Fn /\
                       (forall v q.
                            q IN IMAGE interp s /\ valuation C v ==> holds C v q)
                       ==> holds C v c) [sufficient14]
              proof
                assume ALL (holds (iminmodel (IMAGE interp s)) v) asm [hyp7];
                ALL
                (\c.
                     forall C.
                         Dom C = terms (functions (IMAGE interp s)) /\
                         Fun C = Fn /\
                         (forall v p.
                              p IN IMAGE interp s /\ valuation C v ==> holds C v p)
                         ==> holds C v c)
                asm [first]
                proof
                  exists P.
                      (forall x.
                           MEM x asm /\ P x
                           ==> (\c.
                                    forall C.
                                        Dom C = terms (functions (IMAGE interp s)) /\
                                        Fun C = Fn /\
                                        (forall v p.
                                             p IN IMAGE interp s /\ valuation C v
                                             ==> holds C v p)
                                        ==> holds C v c)
                               x) /\
                      ALL P asm [sufficient15]
                  proof
                    take holds (iminmodel (IMAGE interp s)) v;
                    now [sufficient17]
                      let p be form;
                      thus MEM p asm /\ holds (iminmodel (IMAGE interp s)) v p
                      ==> (forall C.
                               Dom C = terms (functions (IMAGE interp s)) /\
                               Fun C = Fn /\
                               (forall v p.
                                    p IN IMAGE interp s /\ valuation C v ==> holds C v p)
                               ==> holds C v p)
                      proof
                        now [sufficient18]
                          assume MEM p asm [hyp8];
                          thus holds (iminmodel (IMAGE interp s)) v p
                          ==> (forall C.
                                   Dom C = terms (functions (IMAGE interp s)) /\
                                   Fun C = Fn /\
                                   (forall v p.
                                        p IN IMAGE interp s /\ valuation C v ==> holds C v p)
                                   ==> holds C v p) by (SUBGOAL_THEN `atom p`
                            (fun th -> REWRITE_TAC [MATCH_MP IMINMODEL_MINIMAL th]) THEN ASM_MESON_TAC [ALL_MEM]), hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                        end;
                      qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient18;
                    end;
                    forall x.
                        MEM x asm /\ holds (iminmodel (IMAGE interp s)) v x
                        ==> (forall C.
                                 Dom C = terms (functions (IMAGE interp s)) /\
                                 Fun C = Fn /\
                                 (forall v p.
                                      p IN IMAGE interp s /\ valuation C v ==> holds C v p)
                                 ==> holds C v x) [sufficient16] by X_GEN_TAC `p:form`, hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient17;
                  qed by ASM_REWRITE_TAC [], hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient16;
                qed by MATCH_MP_TAC ALL_IMP, sufficient15;
                ALL
                (\c.
                     forall C.
                         Dom C = terms (functions (IMAGE interp s)) /\
                         Fun C = Fn /\
                         (forall v p.
                              p IN IMAGE interp s /\ valuation C v ==> holds C v p)
                         ==> holds C v c)
                asm
                ==> (forall C.
                         Dom C = terms (functions (IMAGE interp s)) /\
                         Fun C = Fn /\
                         (forall v q.
                              q IN IMAGE interp s /\ valuation C v ==> holds C v q)
                         ==> holds C v c) [second]
                proof
                  forall C.
                      ALL
                      (\c.
                           Dom C = terms (functions (IMAGE interp s)) /\
                           Fun C = Fn /\
                           (forall v p.
                                p IN IMAGE interp s /\ valuation C v ==> holds C v p)
                           ==> holds C v c)
                      asm
                      ==> Dom C = terms (functions (IMAGE interp s)) /\
                          Fun C = Fn /\
                          (forall v q.
                               q IN IMAGE interp s /\ valuation C v ==> holds C v q)
                      ==> holds C v c [sufficient20]
                  proof
                    let C be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                    now [sufficient21]
                      assume Dom C = terms (functions (IMAGE interp s)) [hyp9];
                      assume Fun C = Fn [hyp10];
                      assume forall v q. q IN IMAGE interp s /\ valuation C v ==> holds C v q [hyp11];
                      thus ALL
                      (\c.
                           Dom C = terms (functions (IMAGE interp s)) /\
                           Fun C = Fn /\
                           (forall v p. p IN IMAGE interp s /\ valuation C v ==> holds C v p)
                           ==> holds C v c)
                      asm
                      ==> holds C v c
                      proof
                        holds C v (ITLIST (-->) asm c) [first2]
                        proof
                          interp cl IN IMAGE interp s /\ valuation C v [sufficient24] by (ASM_REWRITE_TAC [valuation; Dom_DEF] THEN ASM_MESON_TAC [IN_IMAGE]), hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp9, hyp10, hyp11;
                          holds C v (interp cl) [sufficient23] by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp9, hyp10, hyp11, sufficient24;
                        qed by FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th]), hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp9, hyp10, hyp11, sufficient23;
                        holds C v (ITLIST (-->) asm c)
                        ==> ALL (\c. holds C v c) asm
                        ==> holds C v c [second2]
                        proof
                          (exists p. MEM p asm /\ ~holds C v p) \/ holds C v c
                          ==> ALL (\c. holds C v c) asm
                          ==> holds C v c [sufficient25] by (REWRITE_TAC [GSYM ALL_MEM] THEN MESON_TAC []), hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp9, hyp10, hyp11;
                        qed by REWRITE_TAC [HOLDS_ITLIST_IMP], sufficient25;
                        ALL (\c. holds C v c) asm ==> holds C v c [sufficient22] by SUBGOAL_THEN `holds C (v:num->term) (ITLIST (-->) asm c)` MP_TAC, hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp9, hyp10, hyp11, first2, second2;
                      qed by ASM_REWRITE_TAC [], hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp9, hyp10, hyp11, sufficient22;
                    end;
                  qed by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient21;
                  (forall C.
                       ALL
                       (\c.
                            Dom C = terms (functions (IMAGE interp s)) /\
                            Fun C = Fn /\
                            (forall v p.
                                 p IN IMAGE interp s /\ valuation C v ==> holds C v p)
                            ==> holds C v c)
                       asm)
                  ==> (forall C.
                           Dom C = terms (functions (IMAGE interp s)) /\
                           Fun C = Fn /\
                           (forall v q.
                                q IN IMAGE interp s /\ valuation C v ==> holds C v q)
                           ==> holds C v c) [sufficient19] by MATCH_MP_TAC MONO_FORALL, sufficient20;
                qed by REWRITE_TAC [GSYM FORALL_ALL], sufficient19;
              qed by SUBGOAL_THEN
                `ALL (\c. !C. (Dom C = terms (functions (IMAGE interp s))) /\
                               (Fun C = Fn) /\
                               (!v p. p IN (IMAGE interp s) /\ valuation C v ==> holds C v p)
                               ==> holds C v c) asm`
                MP_TAC, hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, hyp7, first, second;
              ALL (holds (iminmodel (IMAGE interp s)) v) asm
              ==> holds (iminmodel (IMAGE interp s)) v c [sufficient13] by ASM_SIMP_TAC [IMINMODEL_MINIMAL], hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, sufficient14;
              ALL (\p. holds (iminmodel (IMAGE interp s)) v p) asm
              ==> holds (iminmodel (IMAGE interp s)) v c [sufficient12] by CONV_TAC (ONCE_DEPTH_CONV ETA_CONV), hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, hyp6, sufficient13;
              (forall p. MEM p asm ==> holds (iminmodel (IMAGE interp s)) v p)
              ==> holds (iminmodel (IMAGE interp s)) v c [sufficient11] by REWRITE_TAC [ALL_MEM], sufficient12;
              (forall p. ~(MEM p asm /\ ~holds (iminmodel (IMAGE interp s)) v p))
              ==> holds (iminmodel (IMAGE interp s)) v c [sufficient10] by REWRITE_TAC [TAUT `~(a /\ ~b) <=> a ==> b`], sufficient11;
              ~(exists p. MEM p asm /\ ~holds (iminmodel (IMAGE interp s)) v p)
              ==> holds (iminmodel (IMAGE interp s)) v c [sufficient9] by REWRITE_TAC [NOT_EXISTS_THM], sufficient10;
              (exists p. MEM p asm /\ ~holds (iminmodel (IMAGE interp s)) v p) \/
              holds (iminmodel (IMAGE interp s)) v c [sufficient8] by ONCE_REWRITE_TAC [TAUT `a \/ b <=> ~a ==> b`], sufficient9;
            qed by REWRITE_TAC [HOLDS_ITLIST_IMP], sufficient8;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, fact, fact2, hyp3, hyp4, hyp5, sufficient7;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, fact, fact2, hyp3, hyp4, sufficient6;
      end;
      ALL atom (hypotheses cl) /\
      (if definite cl then atom (conclusion cl) else conclusion cl = False) /\
      (forall M v.
           (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           M
           v
           (interp cl) <=>
           (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           M
           v
           (ITLIST (-->) (hypotheses cl) (conclusion cl)))
      ==> (forall v.
               (forall x. v x IN terms (functions (IMAGE interp s)))
               ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (iminmodel (IMAGE interp s))
                   v
                   (interp cl)) [sufficient4] by MAP_EVERY ABBREV_TAC
        [`asm = hypotheses cl`; `c = conclusion cl`], hyp, hyp2, fact, fact2, sufficient5;
    qed by FIRST_ASSUM
      ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
         (MATCH_MP HOLDS_HORN)), hyp, hyp2, fact, fact2, sufficient4;
  end;
  forall p.
      p IN s
      ==> (forall v.
               (forall x. v x IN terms (functions (IMAGE interp s)))
               ==> holds (iminmodel (IMAGE interp s)) v (interp p)) [sufficient2] by X_GEN_TAC `cl:form->bool`, hyp, sufficient3;
  forall p v.
      p IN s /\ (forall x. v x IN terms (functions (IMAGE interp s)))
      ==> holds (iminmodel (IMAGE interp s)) v (interp p) [sufficient] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient2;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

let IMINMODEL_INTERPRETATION = Miz3_inline.prove
 (`!s. interpretation(language s) (iminmodel s)`,
  ("@binding:Logic/prolog.ml:679:4:IMINMODEL_INTERPRETATION:0", {miz|forall s. interpretation (language s) (iminmodel s)
proof
  let s be form->bool;
  forall f l.
      f,LENGTH l IN functions s /\ ALL (\x. x IN terms (functions s)) l
      ==> Fun
          (terms (functions s),
           Fn,
           (\p zs.
                forall C.
                    Dom C = terms (functions s) /\
                    Fun C = Fn /\
                    (forall v p. p IN s /\ valuation C v ==> holds C v p)
                    ==> Pred C p zs))
          f
          l IN
          terms (functions s) [sufficient]
  proof
    let f be num;
    let l be (term)list;
    now [sufficient2]
      assume f,LENGTH l IN functions s [hyp];
      thus ALL (\x. x IN terms (functions s)) l
      ==> Fun
          (terms (functions s),
           Fn,
           (\p zs.
                forall C.
                    Dom C = terms (functions s) /\
                    Fun C = Fn /\
                    (forall v p. p IN s /\ valuation C v ==> holds C v p)
                    ==> Pred C p zs))
          f
          l IN
          terms (functions s)
      proof
        ALL (\x. terms (functions s) x) l ==> terms (functions s) (Fn f l) [sufficient3] by (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV) THEN ASM_SIMP_TAC [terms_RULES]), hyp;
      qed by REWRITE_TAC [Fun_DEF; IN], sufficient3;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient2;
qed by REWRITE_TAC [interpretation; iminmodel; language; Dom_DEF], sufficient;
|miz}));;

let ibackchain_RULES,ibackchain_INDUCT,ibackchain_CASES =
   new_inductive_definition
    `!cl i ns. cl IN s /\ (!x. i(x) IN terms(functions(IMAGE interp s))) /\
               ALL2 (ibackchain s) ns (MAP (formsubst i) (hypotheses cl))
               ==> ibackchain s (ITLIST (+) ns 1)
                                (formsubst i (conclusion cl))`;;

let IBACKCHAIN_SOUND = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl))
   ==> !v n p. ibackchain s n p /\
               (!x. v(x) IN terms(functions(IMAGE interp s)))
               ==> holds (iminmodel(IMAGE interp s)) v p`,
  ("@binding:Logic/prolog.ml:693:4:IBACKCHAIN_SOUND:0", {miz|parameter s be (form->bool)->bool;
(forall cl. cl IN s ==> definite cl)
==> (forall v n p.
         ibackchain s n p /\
         (forall x. v x IN terms (functions (IMAGE interp s)))
         ==> holds (iminmodel (IMAGE interp s)) v p)
proof
  assume forall cl. cl IN s ==> definite cl [hyp];
  let v be num->term;
  forall cl i (ns :(num)list).
      cl IN s /\
      (forall x. i x IN terms (functions (IMAGE interp s))) /\
      LENGTH (ns :(num)list) = LENGTH (MAP (formsubst i) (hypotheses cl)) /\
      ALL
      (\p.
           (forall x. v x IN terms (functions (IMAGE interp s)))
           ==> holds (iminmodel (IMAGE interp s)) v p)
      (MAP (formsubst i) (hypotheses cl))
      ==> (forall x. v x IN terms (functions (IMAGE interp s)))
      ==> holds (iminmodel (IMAGE interp s)) v
          (formsubst i (conclusion cl)) [sufficient3]
  proof
    let cl be form->bool;
    let i be num->term;
    let ns be (num)list;
    assume cl IN s /\
    (forall x. i x IN terms (functions (IMAGE interp s))) /\
    LENGTH ns = LENGTH (MAP (formsubst i) (hypotheses cl)) /\
    ALL
    (\p.
         (forall x. v x IN terms (functions (IMAGE interp s)))
         ==> holds (iminmodel (IMAGE interp s)) v p)
    (MAP (formsubst i) (hypotheses cl)) [hyp2];
    cl IN s [part] by MESON_TAC, hyp2;
    forall x. i x IN terms (functions (IMAGE interp s)) [part2] by MESON_TAC, hyp2;
    LENGTH ns = LENGTH (MAP (formsubst i) (hypotheses cl)) [part3] by MESON_TAC, hyp2;
    ALL
    (\p.
         (forall x. v x IN terms (functions (IMAGE interp s)))
         ==> holds (iminmodel (IMAGE interp s)) v p)
    (MAP (formsubst i) (hypotheses cl)) [part4] by MESON_TAC, hyp2;
    assume forall x. v x IN terms (functions (IMAGE interp s)) [hyp3];
    forall v p.
        p IN s /\ (forall x. v x IN terms (functions (IMAGE interp s)))
        ==> holds (iminmodel (IMAGE interp s)) v (interp p) [fact] by MATCH_MP IMINMODEL_MODEL, hyp;
    horn cl [first] by ASM_MESON_TAC [DEFINITE_IMP_HORN], hyp, part, part2, part3, part4, hyp3;
    horn cl
    ==> ((forall x.
              (termval (iminmodel (IMAGE interp s)) v o i) x IN
              terms (functions (IMAGE interp s)))
         ==> holds (iminmodel (IMAGE interp s))
             (termval (iminmodel (IMAGE interp s)) v o i)
             (interp cl))
    ==> holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [second]
    proof
      ALL atom (hypotheses cl) /\
      (if definite cl then atom (conclusion cl) else conclusion cl = False) /\
      (forall M (v :num->term).
           holds M (v :num->term) (interp cl) <=>
           holds M (v :num->term)
           (ITLIST (-->) (hypotheses cl) (conclusion cl)))
      ==> ((forall x.
                (termval (iminmodel (IMAGE interp s)) (v :num->term) o i) x IN
                terms (functions (IMAGE interp s)))
           ==> holds (iminmodel (IMAGE interp s))
               (termval (iminmodel (IMAGE interp s)) (v :num->term) o i)
               (interp cl))
      ==> holds (iminmodel (IMAGE interp s)) (v :num->term)
          (formsubst i (conclusion cl)) [sufficient8]
      proof
        assume ALL atom (hypotheses cl) /\
        (if definite cl then atom (conclusion cl) else conclusion cl = False) /\
        (forall M v.
             (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             M
             v
             (interp cl) <=>
             (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             M
             v
             (ITLIST (-->) (hypotheses cl) (conclusion cl))) [hyp4];
        ALL atom (hypotheses cl) [part5] by MESON_TAC, hyp4;
        if definite cl then atom (conclusion cl) else conclusion cl = False [part6] by MESON_TAC, hyp4;
        forall M v.
            (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            M
            v
            (interp cl) <=>
            (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            M
            v
            (ITLIST (-->) (hypotheses cl) (conclusion cl)) [part7] by MESON_TAC, hyp4;
        (forall x.
             (termval (iminmodel (IMAGE interp s)) v o i) x IN
             terms (functions (IMAGE interp s))) /\
        ~(exists p.
              MEM p (hypotheses cl) /\
              ~holds (iminmodel (IMAGE interp s)) v (formsubst i p)) [sufficient12]
        proof
          thus forall x.
              (termval (iminmodel (IMAGE interp s)) v o i) x IN
              terms (functions (IMAGE interp s))
          proof
            let x be num;
            termval (iminmodel (IMAGE interp s)) v (i x) IN
            Dom (iminmodel (IMAGE interp s)) [first2]
            proof
              exists any.
                  interpretation (functions_term (i x),any)
                  (iminmodel (IMAGE interp s)) /\
                  valuation (iminmodel (IMAGE interp s)) v [sufficient18]
              proof
                take ({} :num#num->bool);
                thus interpretation (functions_term (i x),{}) (iminmodel (IMAGE interp s))
                proof
                  i x IN terms (FST (language (IMAGE interp s))) [first3] by ASM_REWRITE_TAC [language; FST], hyp, part, part2, part3, part4, hyp3, part5, part6, part7;
                  i x IN terms (FST (language (IMAGE interp s)))
                  ==> functions_term (i x) SUBSET functions (IMAGE interp s) [second2] by (DISCH_THEN ((o) MP_TAC (MATCH_MP STUPID_CANONDOM_LEMMA)) THEN REWRITE_TAC [language; FST]), hyp, part, part2, part3, part4, hyp3, part5, part6, part7;
                  functions_term (i x) SUBSET functions (IMAGE interp s) [sufficient21] by SUBGOAL_THEN `i(x:num) IN terms(FST(language(IMAGE interp s)))`
                    MP_TAC, hyp, part, part2, part3, part4, hyp3, part5, part6, part7, first3, second2;
                  interpretation (functions (IMAGE interp s),predicates (IMAGE interp s))
                  (iminmodel (IMAGE interp s))
                  ==> interpretation (functions_term (i x),{})
                      (iminmodel (IMAGE interp s)) [sufficient20] by MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE, sufficient21;
                  interpretation (language (IMAGE interp s)) (iminmodel (IMAGE interp s))
                  ==> interpretation (functions_term (i x),{})
                      (iminmodel (IMAGE interp s)) [sufficient19] by REWRITE_TAC [language], sufficient20;
                qed by MP_TAC (SPEC `IMAGE interp s` IMINMODEL_INTERPRETATION), hyp, part, part2, part3, part4, hyp3, part5, part6, part7, sufficient19;
                thus valuation (iminmodel (IMAGE interp s)) v by ASM_REWRITE_TAC [valuation; iminmodel; Dom_DEF], hyp, part, part2, part3, part4, hyp3, part5, part6, part7;
              end;
            qed by MATCH_MP_TAC INTERPRETATION_TERMVAL, sufficient18;
            termval (iminmodel (IMAGE interp s)) v (i x) IN
            Dom (iminmodel (IMAGE interp s))
            ==> termval (iminmodel (IMAGE interp s)) v (i x) IN
                terms (functions (IMAGE interp s)) [second3] by REWRITE_TAC [iminmodel; Dom_DEF];
            termval (iminmodel (IMAGE interp s)) v (i x) IN
            terms (functions (IMAGE interp s)) [sufficient17] by SUBGOAL_THEN
              `termval(iminmodel (IMAGE interp s)) v (i(x:num)) IN
                              Dom(iminmodel (IMAGE interp s))`
              MP_TAC, hyp, part, part2, part3, part4, hyp3, part5, part6, part7, first2, second3;
          qed by REWRITE_TAC [o_THM], sufficient17;
          thus ~(exists p.
                MEM p (hypotheses cl) /\
                ~holds (iminmodel (IMAGE interp s)) v (formsubst i p))
          proof
            (forall x.
                 MEM x (hypotheses cl)
                 ==> ((\p. holds (iminmodel (IMAGE interp s)) v p) o formsubst i) x)
            ==> ~(exists p.
                      MEM p (hypotheses cl) /\
                      ~holds (iminmodel (IMAGE interp s)) v (formsubst i p)) [sufficient16] by (REWRITE_TAC [o_THM] THEN MESON_TAC []), hyp, part, part2, part3, hyp3, part5, part6, part7;
            ALL ((\p. holds (iminmodel (IMAGE interp s)) v p) o formsubst i)
            (hypotheses cl)
            ==> ~(exists p.
                      MEM p (hypotheses cl) /\
                      ~holds (iminmodel (IMAGE interp s)) v (formsubst i p)) [sufficient15] by REWRITE_TAC [GSYM ALL_MEM], sufficient16;
            ALL (\p. holds (iminmodel (IMAGE interp s)) v p)
            (MAP (formsubst i) (hypotheses cl))
            ==> ~(exists p.
                      MEM p (hypotheses cl) /\
                      ~holds (iminmodel (IMAGE interp s)) v (formsubst i p)) [sufficient14] by REWRITE_TAC [ALL_MAP], sufficient15;
            ALL
            (\p.
                 (forall x. v x IN terms (functions (IMAGE interp s)))
                 ==> holds (iminmodel (IMAGE interp s)) v p)
            (MAP (formsubst i) (hypotheses cl))
            ==> ~(exists p.
                      MEM p (hypotheses cl) /\
                      ~holds (iminmodel (IMAGE interp s)) v (formsubst i p)) [sufficient13] by ASM_REWRITE_TAC [], hyp, part, part2, part3, hyp3, part5, part6, part7, sufficient14;
          qed by MATCH_MP_TAC, sufficient13, part4;
        end;
        ((forall x.
              (termval (iminmodel (IMAGE interp s)) v o i) x IN
              terms (functions (IMAGE interp s)))
         ==> (exists p.
                  MEM p (hypotheses cl) /\
                  ~holds (iminmodel (IMAGE interp s)) v (formsubst i p)) \/
             holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)))
        ==> holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient11] by MATCH_MP_TAC (TAUT `a /\ ~b ==> ((a ==> b \/ c) ==> c)`), sufficient12;
        ((forall x.
              (termval (iminmodel (IMAGE interp s)) v o i) x IN
              terms (functions (IMAGE interp s)))
         ==> (exists p.
                  MEM p (hypotheses cl) /\
                  ~holds (iminmodel (IMAGE interp s))
                   (termval (iminmodel (IMAGE interp s)) v o i)
                   p) \/
             holds (iminmodel (IMAGE interp s))
             (termval (iminmodel (IMAGE interp s)) v o i)
             (conclusion cl))
        ==> holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient10] by REWRITE_TAC [GSYM HOLDS_FORMSUBST], sufficient11;
        ((forall x.
              (termval (iminmodel (IMAGE interp s)) v o i) x IN
              terms (functions (IMAGE interp s)))
         ==> holds (iminmodel (IMAGE interp s))
             (termval (iminmodel (IMAGE interp s)) v o i)
             (ITLIST (-->) (hypotheses cl) (conclusion cl)))
        ==> holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient9] by REWRITE_TAC [HOLDS_ITLIST_IMP], sufficient10;
      qed by ASM_REWRITE_TAC [], hyp, part, part2, part3, part4, hyp3, part5, part6, part7, sufficient9;
    qed by DISCH_THEN
      ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
         (MATCH_MP HOLDS_HORN)), hyp, part, part2, part3, part4, hyp3, sufficient8;
    ((forall x.
          (termval (iminmodel (IMAGE interp s)) v o i) x IN
          terms (functions (IMAGE interp s)))
     ==> holds (iminmodel (IMAGE interp s))
         (termval (iminmodel (IMAGE interp s)) v o i)
         (interp cl))
    ==> holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient7] by SUBGOAL_THEN `horn cl` MP_TAC, hyp, part, part2, part3, part4, hyp3, first, second;
    (cl IN s /\
     (forall x.
          (termval (iminmodel (IMAGE interp s)) v o i) x IN
          terms (functions (IMAGE interp s)))
     ==> holds (iminmodel (IMAGE interp s))
         (termval (iminmodel (IMAGE interp s)) v o i)
         (interp cl))
    ==> holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient6] by ASM_REWRITE_TAC [], hyp, part, part2, part3, part4, hyp3, sufficient7;
    (forall p.
         p IN s /\
         (forall x.
              (termval (iminmodel (IMAGE interp s)) v o i) x IN
              terms (functions (IMAGE interp s)))
         ==> holds (iminmodel (IMAGE interp s))
             (termval (iminmodel (IMAGE interp s)) v o i)
             (interp p))
    ==> holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient5] by DISCH_THEN ((o) MP_TAC (SPEC `cl:form->bool`)), hyp, part, part2, part3, part4, hyp3, sufficient6;
    (forall v p.
         p IN s /\ (forall x. v x IN terms (functions (IMAGE interp s)))
         ==> holds (iminmodel (IMAGE interp s)) v (interp p))
    ==> holds (iminmodel (IMAGE interp s)) v (formsubst i (conclusion cl)) [sufficient4] by DISCH_THEN
      ((o) MP_TAC
         (SPEC
            `termval (iminmodel (IMAGE interp s)) (v:num->term) o (i:num->term)`)), hyp, part, part2, part3, part4, hyp3, sufficient5;
  qed by MATCH_MP_TAC, sufficient4, fact;
  forall cl i ns.
      cl IN s /\
      (forall x. i x IN terms (functions (IMAGE interp s))) /\
      (ALL2 :(num->form->bool)->(num)list->(form)list->bool)
      (\n p.
           (forall x. v x IN terms (functions (IMAGE interp s)))
           ==> holds (iminmodel (IMAGE interp s)) v p)
      ns
      (MAP (formsubst i) (hypotheses cl))
      ==> (forall x. v x IN terms (functions (IMAGE interp s)))
      ==> holds (iminmodel (IMAGE interp s)) v
          (formsubst i (conclusion cl)) [sufficient2] by REWRITE_TAC [ALL2_TRIV], sufficient3;
  forall n p.
      ibackchain s n p
      ==> (forall x. v x IN terms (functions (IMAGE interp s)))
      ==> holds (iminmodel (IMAGE interp s)) v p [sufficient] by MATCH_MP_TAC ibackchain_INDUCT, sufficient2;
qed by ONCE_REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let IBACKCHAIN_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl)) /\
   atom(p) /\
   (!v. (!x. v(x) IN terms(functions(IMAGE interp s)))
        ==> holds (iminmodel (IMAGE interp s)) v p)
   ==> ?n. ibackchain s n p`,
  ("@binding:Logic/prolog.ml:738:4:IBACKCHAIN_COMPLETE:0", {miz|parameter s be (form->bool)->bool;
parameter p be form;
(!cl. cl IN s ==> definite cl) /\
atom p /\
(!v.
     (!x. v x IN terms (functions (IMAGE interp s)))
     ==> holds (iminmodel (IMAGE interp s)) v p)
==> (?n. ibackchain s n p) [1]
proof
  (!cl. cl IN s ==> definite cl)
  ==> atom p /\
      (!v.
           (!x. v x IN terms (functions (IMAGE interp s)))
           ==> holds (iminmodel (IMAGE interp s)) v p)
  ==> (?n. ibackchain s n p) [2]
  proof
    assume !cl. cl IN s ==> definite cl [3];
    atom p
    ==> (!v.
    (!x. v x IN terms (functions (IMAGE interp s)))
    ==> holds (iminmodel (IMAGE interp s)) v p)
    ==> (?n. ibackchain s n p) [4]
    proof
      assume atom p [5];
      !x. V x IN terms (functions (IMAGE interp s)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [terms_RULES; IN]),3,5;
      !P.
          (?l. p = Atom P l)
          ==> ((!v q.
                    q IN IMAGE interp s /\
                    valuation
                    (terms (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. ibackchain s n (Atom p tms)))
                    v
                    ==> holds
                        (terms (functions (IMAGE interp s)),
                         Fn,
                         (\p tms. ?n. ibackchain s n (Atom p tms)))
                        v
                        q)
               ==> holds
                   (terms (functions (IMAGE interp s)),
                    Fn,
                    (\p tms. ?n. ibackchain s n (Atom p tms)))
                   V
                   p)
          ==> (?n. ibackchain s n p) [7]
      proof
        let P be num;
        !tms.
            atom (Atom P tms)
            ==> ((!v q.
                      q IN IMAGE interp s /\
                      valuation
                      (terms (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. ibackchain s n (Atom p tms)))
                      v
                      ==> holds
                          (terms (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. ibackchain s n (Atom p tms)))
                          v
                          q)
                 ==> holds
                     (terms (functions (IMAGE interp s)),
                      Fn,
                      (\p tms. ?n. ibackchain s n (Atom p tms)))
                     V
                     (Atom P tms))
            ==> (?n. ibackchain s n (Atom P tms)) [8]
        proof
          let tms be (term)list;
          assume atom (Atom P tms) [9];
          !n.
              ibackchain s n
              (Atom P
              (MAP
               (termval
                (terms (functions (IMAGE interp s)),
                 Fn,
                 (\p tms. ?n. ibackchain s n (Atom p tms)))
               V)
              tms)) =
              ibackchain s n (Atom P tms) [10]
          proof
            let n be num;
            !t.
                MEM t tms
                ==> termval
                    (terms (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. ibackchain s n (Atom p tms)))
                    V
                    t =
                    t [11]
            proof
              let t be term;
              MEM t tms
              ==> termval
                  (terms (functions (IMAGE interp s)),
                   Fn,
                   (\p tms. ?n. ibackchain s n (Atom p tms)))
                  V
                  t =
                  t [12]
              proof
                assume MEM t tms [13];
                Fun
                (terms (functions (IMAGE interp s)),
                 Fn,
                 (\p tms. ?n. ibackchain s n (Atom p tms))) =
                Fn [14]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [Fun_DEF]),3,9,13;
                !t.
                    termval
                    (terms (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. ibackchain s n (Atom p tms)))
                    V
                    t =
                    t [15]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_TRIV),3,9,13,14;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,9,13,15;
            qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),3,9,12;
            !x.
                MEM x tms
                ==> termval
                    (terms (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. ibackchain s n (Atom p tms)))
                    V
                    x =
                    x [16]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "t:term")),3,9,11;
            ALL
            (\x.
                 termval
                 (terms (functions (IMAGE interp s)),
                  Fn,
                  (\p tms. ?n. ibackchain s n (Atom p tms)))
                 V
                 x =
                 x)
            tms [17]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM; GSYM EX_MEM]),3,9,16;
            MAP
            (termval
             (terms (functions (IMAGE interp s)),
              Fn,
              (\p tms. ?n. ibackchain s n (Atom p tms)))
            V)
            tms =
            tms [18]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MAP_EQ_DEGEN),3,9,17;
            Atom P
            (MAP
             (termval
              (terms (functions (IMAGE interp s)),
               Fn,
               (\p tms. ?n. ibackchain s n (Atom p tms)))
             V)
            tms) =
            Atom P tms [19]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,9,18;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,9,19;
          (\n.
               ibackchain s n
               (Atom P
               (MAP
                (termval
                 (terms (functions (IMAGE interp s)),
                  Fn,
                  (\p tms. ?n. ibackchain s n (Atom p tms)))
                V)
               tms))) =
          (\n. ibackchain s n (Atom P tms)) [20]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),3,9,10;
          (?n.
               ibackchain s n
               (Atom P
               (MAP
                (termval
                 (terms (functions (IMAGE interp s)),
                  Fn,
                  (\p tms. ?n. ibackchain s n (Atom p tms)))
                V)
               tms))) =
          (?n. ibackchain s n (Atom P tms)) [21]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,9,20;
          !v q.
              q IN IMAGE interp s /\
              valuation
              (terms (functions (IMAGE interp s)),
               Fn,
               (\p tms. ?n. ibackchain s n (Atom p tms)))
              v
              ==> holds
                  (terms (functions (IMAGE interp s)),
                   Fn,
                   (\p tms. ?n. ibackchain s n (Atom p tms)))
                  v
                  q [22]
          proof
            let v be num->term;
            let q be form;
            valuation
            (terms (functions (IMAGE interp s)),
             Fn,
             (\p tms. ?n. ibackchain s n (Atom p tms)))
            v
            ==> (?x. q = interp x /\ x IN s)
            ==> holds
                (terms (functions (IMAGE interp s)),
                 Fn,
                 (\p tms. ?n. ibackchain s n (Atom p tms)))
                v
                q [23]
            proof
              assume valuation
                     (terms (functions (IMAGE interp s)),
                      Fn,
                      (\p tms. ?n. ibackchain s n (Atom p tms)))
                     v [24];
              !cl.
                  cl IN s
                  ==> holds
                      (terms (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. ibackchain s n (Atom p tms)))
                      v
                      (interp cl) [25]
              proof
                let cl be form->bool;
                assume cl IN s [26];
                horn cl [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),3,9,24,26;
                (!M v.
                     (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     M
                     v
                     (interp cl) =
                     (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     M
                     v
                     (ITLIST (-->) (hypotheses cl) (conclusion cl)))
                ==> (if definite cl
                     then atom (conclusion cl)
                     else conclusion cl = False)
                ==> ALL atom (hypotheses cl)
                ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (terms (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. ibackchain s n (Atom p tms)))
                    v
                    (interp cl) [28]
                proof
                  assume !M v.
                             (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             M
                             v
                             (interp cl) =
                             (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             M
                             v
                             (ITLIST (-->) (hypotheses cl)
                             (conclusion cl)) [29];
                  assume if definite cl
                          then atom (conclusion cl)
                          else conclusion cl = False [30];
                  assume ALL atom (hypotheses cl) [31];
                  !gbmod.
                      terms (functions (IMAGE interp s)),
                      Fn,
                      (\p tms. ?n. ibackchain s n (Atom p tms)) =
                      gbmod
                      ==> (!M (v :num->term).
                               holds M (v :num->term) (interp cl) =
                               holds M (v :num->term)
                               (ITLIST (-->) (hypotheses cl)
                               (conclusion cl)))
                      ==> (if definite cl
                           then atom (conclusion cl)
                           else conclusion cl = False)
                      ==> ALL atom (hypotheses cl)
                      ==> cl IN s
                      ==> valuation gbmod (v :num->term)
                      ==> ALL (holds gbmod (v :num->term))
                          (hypotheses cl)
                      ==> holds gbmod (v :num->term) (conclusion cl) [32]
                  proof
                    let gbmod be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                    assume terms (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. ibackchain s n (Atom p tms)) =
                           gbmod [33];
                    assume !M v.
                               (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               M
                               v
                               (interp cl) =
                               (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               M
                               v
                               (ITLIST (-->) (hypotheses cl)
                               (conclusion cl)) [34];
                    assume if definite cl
                            then atom (conclusion cl)
                            else conclusion cl = False [35];
                    assume ALL atom (hypotheses cl) [36];
                    assume cl IN s [37];
                    assume valuation gbmod v [38];
                    !p' q l.
                        p' = Atom q l
                        ==> (?n.
                                 ibackchain s n
                                 (Atom q
                                 (MAP
                                  (termval
                                   (terms (functions (IMAGE interp s)),
                                    Fn,
                                    (\p tms.
                                         ?n.
                                             ibackchain s n
                                             (Atom p tms)))
                                  v)
                                 l))) =
                            (?n.
                                 ibackchain s n
                                 (Atom q (MAP (termsubst v) l))) [39]
                    proof
                      let p' be form;
                      let q be num;
                      let l be (term)list;
                      p' = Atom (q :num) l
                      ==> (?n.
                               ibackchain s n
                               (Atom (q :num)
                               (MAP
                                (termval
                                 (terms (functions (IMAGE interp s)),
                                  Fn,
                                  (\p tms.
                                       ?n. ibackchain s n (Atom p tms)))
                                v)
                               l))) =
                          (?n.
                               ibackchain s n
                               (Atom (q :num) (MAP (termsubst v) l))) [40]
                      proof
                        assume p' = Atom (q :num) l [41];
                        !n.
                            ibackchain s n
                            (Atom (q :num)
                            (MAP
                             (termval
                              (terms (functions (IMAGE interp s)),
                               Fn,
                               (\p tms.
                                    ?n. ibackchain s n (Atom p tms)))
                             v)
                            l)) =
                            ibackchain s n
                            (Atom (q :num) (MAP (termsubst v) l)) [42]
                        proof
                          let n be num;
                          !t.
                              MEM t l
                              ==> termval
                                  (terms (functions (IMAGE interp s)),
                                   Fn,
                                   (\p tms.
                                        ?n. ibackchain s n (Atom p tms)))
                                  v
                                  t =
                                  termsubst v t [43]
                          proof
                            let t be term;
                            MEM t l
                            ==> termval
                                (terms (functions (IMAGE interp s)),
                                 Fn,
                                 (\p tms.
                                      ?n. ibackchain s n (Atom p tms)))
                                v
                                t =
                                termsubst v t [44]
                            proof
                              assume MEM t l [45];
                              Fun
                              (terms (functions (IMAGE interp s)),
                               Fn,
                               (\p tms.
                                    ?n. ibackchain s n (Atom p tms))) =
                              Fn [46]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Fun_DEF]),3,9,38,37,36,35,34,33,41,45;
                              !v t.
                                  termsubst v t =
                                  termval
                                  (terms (functions (IMAGE interp s)),
                                   Fn,
                                   (\p tms.
                                        ?n. ibackchain s n (Atom p tms)))
                                  v
                                  t [47]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_TERMVAL),3,9,38,37,36,35,34,33,41,45,46;
                              !t.
                                  termsubst v t =
                                  termval
                                  (terms (functions (IMAGE interp s)),
                                   Fn,
                                   (\p tms.
                                        ?n. ibackchain s n (Atom p tms)))
                                  v
                                  t [48]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->term"), (parse_term "v:num->term"))),3,9,38,37,36,35,34,33,41,45,47;
                              termsubst v t =
                              termval
                              (terms (functions (IMAGE interp s)),
                               Fn,
                               (\p tms.
                                    ?n. ibackchain s n (Atom p tms)))
                              v
                              t [49]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,9,38,37,36,35,34,33,41,45,48;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),3,9,38,37,36,35,34,33,41,45,49;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,9,38,37,36,35,34,33,41,44;
                          !x.
                              MEM x l
                              ==> termval
                                  (terms (functions (IMAGE interp s)),
                                   Fn,
                                   (\p tms.
                                        ?n. ibackchain s n (Atom p tms)))
                                  v
                                  x =
                                  termsubst v x [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),3,9,38,37,36,35,34,33,41,43;
                          ALL
                          (\x.
                               termval
                               (terms (functions (IMAGE interp s)),
                                Fn,
                                (\p tms.
                                     ?n. ibackchain s n (Atom p tms)))
                               v
                               x =
                               termsubst v x)
                          l [51]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,9,38,37,36,35,34,33,41,50;
                          MAP
                          (termval
                           (terms (functions (IMAGE interp s)),
                            Fn,
                            (\p tms. ?n. ibackchain s n (Atom p tms)))
                          v)
                          l =
                          MAP (termsubst v) l [52]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),3,9,38,37,36,35,34,33,41,51;
                          Atom (q :num)
                          (MAP
                           (termval
                            (terms (functions (IMAGE interp s)),
                             Fn,
                             (\p tms. ?n. ibackchain s n (Atom p tms)))
                           v)
                          l) =
                          Atom (q :num) (MAP (termsubst v) l) [53]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,38,37,36,35,34,33,41,52;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,38,37,36,35,34,33,41,53;
                        (\n.
                             ibackchain s n
                             (Atom (q :num)
                             (MAP
                              (termval
                               (terms (functions (IMAGE interp s)),
                                Fn,
                                (\p tms.
                                     ?n. ibackchain s n (Atom p tms)))
                              v)
                             l))) =
                        (\n.
                             ibackchain s n
                             (Atom (q :num) (MAP (termsubst v) l))) [54]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),3,9,38,37,36,35,34,33,41,42;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,38,37,36,35,34,33,41,54;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,9,38,37,36,35,34,33,40;
                    !p q l.
                        p = Atom q l
                        ==> (?n.
                                 ibackchain s n
                                 (Atom q
                                 (MAP
                                  (termval
                                   (terms (functions (IMAGE interp s)),
                                    Fn,
                                    (\p tms.
                                         ?n.
                                             ibackchain s n
                                             (Atom p tms)))
                                  v)
                                 l))) =
                            (?n.
                                 ibackchain s n
                                 (Atom q (MAP (termsubst v) l))) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,9,38,37,36,35,34,33,39;
                    !p q l.
                        p = Atom q l
                        ==> Pred
                            (terms (functions (IMAGE interp s)),
                             Fn,
                             (\p tms. ?n. ibackchain s n (Atom p tms)))
                            q
                            (MAP
                             (termval
                              (terms (functions (IMAGE interp s)),
                               Fn,
                               (\p tms.
                                    ?n. ibackchain s n (Atom p tms)))
                             v)
                            l) =
                            (?n.
                                 ibackchain s n
                                 (formsubst v (Atom q l))) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF; formsubst]),3,9,38,37,36,35,34,33,55;
                    !p q l.
                        p = Atom q l
                        ==> holds
                            (terms (functions (IMAGE interp s)),
                             Fn,
                             (\p tms. ?n. ibackchain s n (Atom p tms)))
                            v
                            (Atom q l) =
                            (?n.
                                 ibackchain s n
                                 (formsubst v (Atom q l))) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),3,9,38,37,36,35,34,33,56;
                    !p q l.
                        p = Atom q l
                        ==> holds gbmod v (Atom q l) =
                            (?n.
                                 ibackchain s n
                                 (formsubst v (Atom q l))) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "gbmod"),3,9,38,37,36,35,34,33,57;
                    !p.
                        atom p
                        ==> holds gbmod v p =
                            (?n. ibackchain s n (formsubst v p)) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ATOM; LEFT_IMP_EXISTS_THM]),3,9,38,37,36,35,34,33,58;
                    (!p.
                         atom p
                         ==> holds gbmod v p =
                             (?n. ibackchain s n (formsubst v p)))
                    ==> ALL (holds gbmod v) (hypotheses cl)
                    ==> holds gbmod v (conclusion cl) [60]
                    proof
                      assume !p.
                                 atom p
                                 ==> holds gbmod v p =
                                     (?n.
                                          ibackchain s n
                                          (formsubst v p)) [61];
                      definite cl
                      ==> atom (conclusion cl)
                      ==> atom (conclusion cl) [62]
                      proof
                        assume definite cl [63];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),3,9,38,37,36,34,33,61,63;
                      ~definite cl
                      ==> conclusion cl = False
                      ==> atom (conclusion cl) [64]
                      proof
                        assume ~definite cl [65];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,9,38,37,36,34,33,61,65;
                      (if definite cl
                       then atom (conclusion cl)
                       else conclusion cl = False)
                      ==> atom (conclusion cl) [66]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,9,38,37,36,34,33,61,62,64;
                      atom (conclusion cl) [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_cond concl)))),3,9,38,37,36,35,34,33,61,66;
                      holds gbmod v (conclusion cl) =
                      (?n.
                           ibackchain s n (formsubst v (conclusion cl))) [68]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,9,38,37,36,35,34,33,61,67;
                      (!x. MEM x (hypotheses cl) ==> atom x)
                      ==> (!x.
                               MEM x (hypotheses cl)
                               ==> holds gbmod v x) =
                          (!x.
                               MEM x (hypotheses cl)
                               ==> (?n. ibackchain s n (formsubst v x))) [69]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,9,38,37,35,34,33,61;
                      ALL atom (hypotheses cl)
                      ==> ALL (holds gbmod v) (hypotheses cl) =
                          ALL (\p. ?n. ibackchain s n (formsubst v p))
                          (hypotheses cl) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,9,38,37,35,34,33,61,69;
                      ALL (holds gbmod v) (hypotheses cl) =
                      ALL (\p. ?n. ibackchain s n (formsubst v p))
                      (hypotheses cl) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL atom (hypotheses cl)")),3,9,38,37,36,35,34,33,61,70;
                      (ALL2 (ibackchain s) [] []) [72]
                        from REWRITE_TAC [ALL2];
                      (?ns. ALL2 (ibackchain s) ns []) [73]
                        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:num list")),72;
                      ALL (\p. ?n. ibackchain s n (formsubst v p)) []
                      ==> (?ns.
                               ALL2 (ibackchain s) ns
                               (MAP (formsubst v) [])) [74]
                        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL; MAP]),73;
                      !h t.
                          (ALL (\p. ?n. ibackchain s n (formsubst v p))
                           t
                           ==> (?ns.
                                    ALL2 (ibackchain s) ns
                                    (MAP (formsubst v) t)))
                          ==> ALL
                              (\p. ?n. ibackchain s n (formsubst v p))
                              (CONS h t)
                          ==> (?ns.
                                   ALL2 (ibackchain s) ns
                                   (MAP (formsubst v) (CONS h t))) [75]
                      proof
                        let h be form;
                        let t be (form)list;
                        assume ALL
                               (\p. ?n. ibackchain s n (formsubst v p))
                               t
                               ==> (?ns.
                                        ALL2 (ibackchain s) ns
                                        (MAP (formsubst v) t)) [76];
                        !n.
                            ALL
                            (\p. ?n. ibackchain s n (formsubst v p))
                            t
                            ==> ibackchain s n (formsubst v h)
                            ==> (?ns.
                                     ALL2 (ibackchain s) ns
                                     (CONS (formsubst v h)
                                     (MAP (formsubst v) t))) [77]
                        proof
                          let n be num;
                          assume ALL
                                 (\p.
                                      ?n.
                                          ibackchain s n
                                          (formsubst v p))
                                 t [78];
                          assume ibackchain s n (formsubst v h) [79];
                          !ns.
                              ALL2 (ibackchain s) ns
                              (MAP (formsubst v) t)
                              ==> (?ns.
                                       ALL2 (ibackchain s) ns
                                       (CONS (formsubst v h)
                                       (MAP (formsubst v) t))) [80]
                          proof
                            let ns be (num)list;
                            assume ALL2 (ibackchain s) ns
                                   (MAP (formsubst v) t) [81];
                            ALL2 (ibackchain s) (CONS n ns)
                            (CONS (formsubst v h)
                            (MAP (formsubst v) t)) [82]
                              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ALL2]),79,78,81;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "CONS (n:num) ns")),79,78,81,82;
                          (?ns.
                               ALL2 (ibackchain s) ns
                               (MAP (formsubst v) t))
                          ==> (?ns.
                                   ALL2 (ibackchain s) ns
                                   (CONS (formsubst v h)
                                   (MAP (formsubst v) t))) [83]
                            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "ns:num list"))),79,78,80;
                          (ALL (\p. ?n. ibackchain s n (formsubst v p))
                           t
                           ==> (?ns.
                                    ALL2 (ibackchain s) ns
                                    (MAP (formsubst v) t)))
                          ==> (?ns.
                                   ALL2 (ibackchain s) ns
                                   (CONS (formsubst v h)
                                   (MAP (formsubst v) t))) [84]
                            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),79,78,83;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_imp)) concl)),76,79,78,84;
                        (?n. ibackchain s n (formsubst v h)) /\
                        ALL (\p. ?n. ibackchain s n (formsubst v p)) t
                        ==> (?ns.
                                 ALL2 (ibackchain s) ns
                                 (CONS (formsubst v h)
                                 (MAP (formsubst v) t))) [85]
                          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "n:num")) ASSUME_TAC)),76,77;
                      qed
                        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP]),76,85;
                      !l.
                          ALL (\p. ?n. ibackchain s n (formsubst v p))
                          l
                          ==> (?ns.
                                   ALL2 (ibackchain s) ns
                                   (MAP (formsubst v) l)) [86]
                        by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),74,75;
                      ALL (\p. ?n. ibackchain s n (formsubst v p))
                      (hypotheses cl)
                      ==> (?ns.
                               ALL2 (ibackchain s) ns
                               (MAP (formsubst v) (hypotheses cl))) [87]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "hypotheses cl"), (parse_term "l:form list"))),3,9,38,37,36,35,34,33,61,86;
                      !ns.
                          ALL2 (ibackchain s) ns
                          (MAP (formsubst v) (hypotheses cl))
                          ==> (?n.
                                   ibackchain s n
                                   (formsubst v (conclusion cl))) [88]
                      proof
                        let ns be (num)list;
                        assume ALL2 (ibackchain s) ns
                               (MAP (formsubst v) (hypotheses cl)) [89];
                        valuation
                        (terms (functions (IMAGE interp s)),
                         Fn,
                         (\p tms. ?n. ibackchain s n (Atom p tms)))
                        v
                        ==> (!x.
                                 v x IN
                                 terms (functions (IMAGE interp s))) [90]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [valuation; Dom_DEF]),3,9,37,36,35,34,33,61,89;
                        valuation gbmod v
                        ==> (!x.
                                 v x IN
                                 terms (functions (IMAGE interp s))) [91]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "gbmod"),3,9,37,36,35,34,33,61,89,90;
                        !x. v x IN terms (functions (IMAGE interp s)) [92]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation gbmod (v:num->term)")),3,9,38,37,36,35,34,33,61,89,91;
                        cl IN s /\
                        (!x. v x IN terms (functions (IMAGE interp s))) /\
                        ALL2 (ibackchain s) ns
                        (MAP (formsubst v) (hypotheses cl)) [93]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,9,38,37,36,35,34,33,61,89,92;
                        ibackchain s (ITLIST (+) ns 1)
                        (formsubst v (conclusion cl)) [94]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ibackchain_RULES),3,9,38,37,36,35,34,33,61,89,93;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ITLIST (+) ns 1")),3,9,38,37,36,35,34,33,61,89,94;
                      (?ns.
                           ALL2 (ibackchain s) ns
                           (MAP (formsubst v) (hypotheses cl)))
                      ==> (?n.
                               ibackchain s n
                               (formsubst v (conclusion cl))) [95]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "ns:num list"))),3,9,38,37,36,35,34,33,61,88;
                      (ALL (\p. ?n. ibackchain s n (formsubst v p))
                       (hypotheses cl)
                       ==> (?ns.
                                ALL2 (ibackchain s) ns
                                (MAP (formsubst v) (hypotheses cl)))) /\
                      ((?ns.
                            ALL2 (ibackchain s) ns
                            (MAP (formsubst v) (hypotheses cl)))
                       ==> (?n.
                                ibackchain s n
                                (formsubst v (conclusion cl)))) [96]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,9,38,37,36,35,34,33,61,87,95;
                      ?b.
                          (ALL (\p. ?n. ibackchain s n (formsubst v p))
                           (hypotheses cl)
                           ==> b) /\
                          (b
                           ==> (?n.
                                    ibackchain s n
                                    (formsubst v (conclusion cl)))) [97]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "?ns. ALL2 (ibackchain s) ns (MAP (formsubst v) (hypotheses cl))")),3,9,38,37,36,35,34,33,61,96;
                      ALL (\p. ?n. ibackchain s n (formsubst v p))
                      (hypotheses cl)
                      ==> (?n.
                               ibackchain s n
                               (formsubst v (conclusion cl))) [98]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "!b. (a ==> b) /\\ (b ==> c) ==> a ==> c"))),3,9,38,37,36,35,34,33,61,97;
                      ALL (holds gbmod v) (hypotheses cl)
                      ==> (?n.
                               ibackchain s n
                               (formsubst v (conclusion cl))) [99] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ALL (holds gbmod v) (hypotheses cl) <=>\n    ALL (\\p. ?n. ibackchain s n (formsubst v p)) (hypotheses cl)")
  SUBST1_TAC),3,9,38,37,36,35,34,33,61,71,98;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "holds gbmod v (conclusion cl) <=>\n    ?n. ibackchain s n (formsubst v (conclusion cl))")
  SUBST1_TAC),3,9,38,37,36,35,34,33,61,68,99;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. atom p ==> (holds gbmod v p <=>\n                    ?n. ibackchain s n (formsubst v p))")
  ASSUME_TAC),3,9,38,37,36,35,34,33,59,60;
                  ALL
                  (holds
                   (terms (functions (IMAGE interp s)),
                    Fn,
                    (\p tms. ?n. ibackchain s n (Atom p tms)))
                  v)
                  (hypotheses cl)
                  ==> holds
                      (terms (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. ibackchain s n (Atom p tms)))
                      v
                      (conclusion cl) [100]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "gbmod = terms (functions (IMAGE interp s)),\n                      Fn,\n                      (\\p tms. ?n. ibackchain s n (Atom p tms))")),3,9,24,26,31,30,29,32;
                  ALL
                  (\p.
                       holds
                       (terms (functions (IMAGE interp s)),
                        Fn,
                        (\p tms. ?n. ibackchain s n (Atom p tms)))
                       v
                       p)
                  (hypotheses cl)
                  ==> holds
                      (terms (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. ibackchain s n (Atom p tms)))
                      v
                      (conclusion cl) [101]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),3,9,24,26,31,30,29,100;
                  (!p.
                       MEM p (hypotheses cl)
                       ==> holds
                           (terms (functions (IMAGE interp s)),
                            Fn,
                            (\p tms. ?n. ibackchain s n (Atom p tms)))
                           v
                           p)
                  ==> holds
                      (terms (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. ibackchain s n (Atom p tms)))
                      v
                      (conclusion cl) [102]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MEM]),3,9,24,26,31,30,29,101;
                  (!p.
                       ~(MEM p (hypotheses cl) /\
                         ~holds
                          (terms (functions (IMAGE interp s)),
                           Fn,
                           (\p tms. ?n. ibackchain s n (Atom p tms)))
                          v
                          p))
                  ==> holds
                      (terms (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. ibackchain s n (Atom p tms)))
                      v
                      (conclusion cl) [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ ~b) <=> a ==> b")]),3,9,24,26,31,30,29,102;
                  (?p.
                       MEM p (hypotheses cl) /\
                       ~holds
                        (terms (functions (IMAGE interp s)),
                         Fn,
                         (\p tms. ?n. ibackchain s n (Atom p tms)))
                        v
                        p) \/
                  holds
                  (terms (functions (IMAGE interp s)),
                   Fn,
                   (\p tms. ?n. ibackchain s n (Atom p tms)))
                  v
                  (conclusion cl) [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b <=> ~a ==> b"); NOT_EXISTS_THM]),3,9,24,26,31,30,29,103;
                  holds
                  (terms (functions (IMAGE interp s)),
                   Fn,
                   (\p tms. ?n. ibackchain s n (Atom p tms)))
                  v
                  (ITLIST (-->) (hypotheses cl) (conclusion cl)) [105]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),3,9,24,26,31,30,29,104;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,9,24,26,31,30,29,105;
                ALL atom (hypotheses cl) /\
                (if definite cl
                 then atom (conclusion cl)
                 else conclusion cl = False) /\
                (!M v.
                     (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     M
                     v
                     (interp cl) =
                     (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     M
                     v
                     (ITLIST (-->) (hypotheses cl) (conclusion cl)))
                ==> (holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (terms (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. ibackchain s n (Atom p tms)))
                    v
                    (interp cl) [106]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,9,24,26,28;
                horn cl
                ==> holds
                    (terms (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. ibackchain s n (Atom p tms)))
                    v
                    (interp cl) [107] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),3,9,24,26,106;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") MP_TAC),3,9,24,26,27,107;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "cl:form->bool")
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))),3,9,24,25;
            (?x. q = interp x /\ x IN s) /\
            valuation
            (terms (functions (IMAGE interp s)),
             Fn,
             (\p tms. ?n. ibackchain s n (Atom p tms)))
            v
            ==> holds
                (terms (functions (IMAGE interp s)),
                 Fn,
                 (\p tms. ?n. ibackchain s n (Atom p tms)))
                v
                q [108]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),3,9,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_IMAGE]),3,9,108;
          (?n.
               ibackchain s n
               (Atom P
               (MAP
                (termval
                 (terms (functions (IMAGE interp s)),
                  Fn,
                  (\p tms. ?n. ibackchain s n (Atom p tms)))
                V)
               tms))) =
          (?n. ibackchain s n (Atom P tms)) /\
          (!v q.
               q IN IMAGE interp s /\
               valuation
               (terms (functions (IMAGE interp s)),
                Fn,
                (\p tms. ?n. ibackchain s n (Atom p tms)))
               v
               ==> holds
                   (terms (functions (IMAGE interp s)),
                    Fn,
                    (\p tms. ?n. ibackchain s n (Atom p tms)))
                   v
                   q) [109]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,9,21,22;
          ((!v q.
                q IN IMAGE interp s /\
                valuation
                (terms (functions (IMAGE interp s)),
                 Fn,
                 (\p tms. ?n. ibackchain s n (Atom p tms)))
                v
                ==> holds
                    (terms (functions (IMAGE interp s)),
                     Fn,
                     (\p tms. ?n. ibackchain s n (Atom p tms)))
                    v
                    q)
           ==> (?n.
                    ibackchain s n
                    (Atom P
                    (MAP
                     (termval
                      (terms (functions (IMAGE interp s)),
                       Fn,
                       (\p tms. ?n. ibackchain s n (Atom p tms)))
                     V)
                    tms))))
          ==> (?n. ibackchain s n (Atom P tms)) [110]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> c) /\\ a ==> (a ==> b) ==> c"))),3,9,109;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [holds; Pred_DEF]),3,9,110;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "tms:term list") SUBST_ALL_TAC)),3,5,8;
      ((!v q.
            q IN IMAGE interp s /\
            valuation
            (terms (functions (IMAGE interp s)),
             Fn,
             (\p tms. ?n. ibackchain s n (Atom p tms)))
            v
            ==> holds
                (terms (functions (IMAGE interp s)),
                 Fn,
                 (\p tms. ?n. ibackchain s n (Atom p tms)))
                v
                q)
       ==> holds
           (terms (functions (IMAGE interp s)),
            Fn,
            (\p tms. ?n. ibackchain s n (Atom p tms)))
           V
           p)
      ==> (?n. ibackchain s n p) [111] by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "P:num") MP_TAC)
     (GEN_REWRITE_RULE I [ATOM]))),3,5,7;
      (Dom
       (terms (functions (IMAGE interp s)),
        Fn,
        (\p tms. ?n. ibackchain s n (Atom p tms))) =
       terms (functions (IMAGE interp s)) /\
       Fun
       (terms (functions (IMAGE interp s)),
        Fn,
        (\p tms. ?n. ibackchain s n (Atom p tms))) =
       Fn /\
       (!v q.
            q IN IMAGE interp s /\
            valuation
            (terms (functions (IMAGE interp s)),
             Fn,
             (\p tms. ?n. ibackchain s n (Atom p tms)))
            v
            ==> holds
                (terms (functions (IMAGE interp s)),
                 Fn,
                 (\p tms. ?n. ibackchain s n (Atom p tms)))
                v
                q)
       ==> holds
           (terms (functions (IMAGE interp s)),
            Fn,
            (\p tms. ?n. ibackchain s n (Atom p tms)))
           V
           p)
      ==> (?n. ibackchain s n p) [112]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF]),3,5,111;
      (!C.
           Dom C = terms (functions (IMAGE interp s)) /\
           Fun C = Fn /\
           (!v q. q IN IMAGE interp s /\ valuation C v ==> holds C v q)
           ==> holds C V p)
      ==> (?n. ibackchain s n p) [113]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "terms(functions(IMAGE interp s)),Fn,\n    (\\p tms. ?n. ibackchain s n (Atom p tms))")))),3,5,112;
      ((!x. V x IN terms (functions (IMAGE interp s)))
       ==> (!C.
                Dom C = terms (functions (IMAGE interp s)) /\
                Fun C = Fn /\
                (!v q.
                     q IN IMAGE interp s /\ valuation C v
                     ==> holds C v q)
                ==> holds C V p))
      ==> (?n. ibackchain s n p) [114]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),3,5,6,113;
      (!v.
           (!x. v x IN terms (functions (IMAGE interp s)))
           ==> (!C.
                    Dom C = terms (functions (IMAGE interp s)) /\
                    Fun C = Fn /\
                    (!v q.
                         q IN IMAGE interp s /\ valuation C v
                         ==> holds C v q)
                    ==> holds C v p))
      ==> (?n. ibackchain s n p) [115]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "V")))),3,5,114;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP IMINMODEL_MINIMAL th])),3,5,115;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let IBACKCHAIN_MINIMAL = Miz3_inline.prove
 (`!s p. (!cl. cl IN s ==> definite cl) /\ atom p
         ==> ((!v. (!x. v(x) IN terms(functions(IMAGE interp s)))
                   ==> holds (iminmodel(IMAGE interp s)) v p) <=>
              ?n. ibackchain s n p)`,
  ("@binding:Logic/prolog.ml:822:4:IBACKCHAIN_MINIMAL:0", {miz|forall s p.
    (forall cl. cl IN s ==> definite cl) /\ atom p
    ==> ((forall v.
              (forall x. v x IN terms (functions (IMAGE interp s)))
              ==> holds (iminmodel (IMAGE interp s)) v p) <=>
         (exists n. ibackchain s n p)) by MESON_TAC [IBACKCHAIN_SOUND; IBACKCHAIN_COMPLETE];
|miz}));;

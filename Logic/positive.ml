(* ========================================================================= *)
(* Positive resolution and semantic resolution.                              *)
(* ========================================================================= *)

let allpositive = new_definition
 `allpositive cl <=> !p. p IN cl ==> positive p`;;

(* ------------------------------------------------------------------------- *)
(* Various simple lemmas.                                                    *)
(* ------------------------------------------------------------------------- *)

let NOT_NEGATIVE_ATOM = Miz3_inline.prove
 (`!p a. ~(negative (Atom p a))`,
  ("@binding:Logic/positive.ml:12:4:NOT_NEGATIVE_ATOM:0", {miz|forall p a. ~negative (Atom p a) by REWRITE_TAC [negative; Not_DEF; form_DISTINCT];
|miz}));;

let NEGATIVE_NOT = Miz3_inline.prove
 (`!p. negative(Not p)`,
  ("@binding:Logic/positive.ml:16:4:NEGATIVE_NOT:0", {miz|forall p. negative (Not p) by MESON_TAC [negative];
|miz}));;

let CLAUSE_FINITE = Miz3_inline.prove
 (`!c. clause c ==> FINITE c`,
  ("@binding:Logic/positive.ml:20:4:CLAUSE_FINITE:0", {miz|forall c. clause c ==> FINITE c by SIMP_TAC [clause];
|miz}));;

let POSITIVE_LITERAL_ATOM = Miz3_inline.prove
 (`!p. literal(p) /\ positive(p) <=> atom(p)`,
  ("@binding:Logic/positive.ml:24:4:POSITIVE_LITERAL_ATOM:0", {miz|!(p:form).
    ((literal:form->bool) (p:form) /\ (positive:form->bool) (p:form)) =
    (atom:form->bool) (p:form) [1]
proof
  !(p:form).
      (((atom:form->bool) (p:form) \/
        (?(q:form).
             (atom:form->bool) (q:form) /\
             (p:form) = (Not:form->form) (q:form))) /\
       ~(?(q:form). (p:form) = (Not:form->form) (q:form))) =
      (atom:form->bool) (p:form) [2]
    by MESON_TAC [Not_DEF; form_DISTINCT; ATOM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [literal; positive; negative]),2;
|miz}));;

let PHOLDS_ATOM = Miz3_inline.prove
 (`!v p. atom(p) ==> (pholds v p <=> v p)`,
  ("@binding:Logic/positive.ml:29:4:PHOLDS_ATOM:0", {miz|forall v p. atom p ==> (pholds v p <=> v p) by SIMP_TAC [ATOM; LEFT_IMP_EXISTS_THM; PHOLDS];
|miz}));;

let PHOLDS_ALLTRUE_POSLIT = Miz3_inline.prove
 (`!p. literal p /\ positive p ==> pholds (\x. T) p`,
  ("@binding:Logic/positive.ml:33:4:PHOLDS_ALLTRUE_POSLIT:0", {miz|!p. literal p /\ positive p ==> pholds (\x. T) p [1]
proof
  !q l p. ~(?q. p = Not q) ==> p = Atom q l ==> pholds (\x. T) p [2]
  proof
    let q be num;
    let l be (term)list;
    let p be form;
    assume ~(?q. p = Not q) [3];
    assume p = Atom q l [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PHOLDS]),4,3;
  !q p q' l.
      ~(?q. p = Not q)
      ==> p = Not q
      ==> q = Atom q' l
      ==> pholds (\x. T) p [5]
  proof
    let q p be form;
    let q' be num;
    let l be (term)list;
    assume ~(?q. p = Not q) [6];
    assume p = Not q [7];
    assume q = Atom q' l [8];
    F [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [atom; Not_DEF; form_DISTINCT]),8,7,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [PHOLDS]),8,7,6,9;
  !p.
      ((?q l. p = Atom q l) \/
       (?q. (?q' l. q = Atom q' l) /\ p = Not q)) /\
      ~(?q. p = Not q)
      ==> pholds (\x. T) p [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [literal; ATOM; positive; negative]),10;
|miz}));;

let PHOLDS_ALLFALSE_NEGLIT = Miz3_inline.prove
 (`!p. literal p /\ negative p ==> pholds (\x. F) p`,
  ("@binding:Logic/positive.ml:39:4:PHOLDS_ALLFALSE_NEGLIT:0", {miz|!p. literal p /\ negative p ==> pholds (\x. F) p [1]
proof
  !q' p q l. p = Not q' ==> p = Atom q l ==> pholds (\x. F) p [2]
  proof
    let q' p be form;
    let q be num;
    let l be (term)list;
    assume p = Not q' [3];
    assume p = Atom q l [4];
    F [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [atom; Not_DEF; form_DISTINCT]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PHOLDS]),4,3,5;
  !q'' q p q' l.
      p = Not q'' ==> p = Not q ==> q = Atom q' l ==> pholds (\x. F) p [6]
  proof
    let q'' q p be form;
    let q' be num;
    let l be (term)list;
    assume p = Not q'' [7];
    assume p = Not q [8];
    assume q = Atom q' l [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [PHOLDS]),9,8,7;
  !p.
      ((?q l. p = Atom q l) \/
       (?q. (?q' l. q = Atom q' l) /\ p = Not q)) /\
      (?q. p = Not q)
      ==> pholds (\x. F) p [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [literal; ATOM; positive; negative]),10;
|miz}));;

let PHOLDS_ALLTRUE_POSCLAUSE = Miz3_inline.prove
 (`!c. clause(c) /\ allpositive c /\ ~(c = {}) ==> pholds (\x. T) (interp c)`,
  ("@binding:Logic/positive.ml:45:4:PHOLDS_ALLTRUE_POSCLAUSE:0", {miz|!(c:form->bool).
    (clause:(form->bool)->bool) (c:form->bool) /\
    (allpositive:(form->bool)->bool) (c:form->bool) /\
    ~((c:form->bool) = {})
    ==> (pholds:(form->bool)->form->bool) (\(x:form). (T:bool))
        ((interp:(form->bool)->form) (c:form->bool)) [1]
proof
  !(c:form->bool).
      ((FINITE:(form->bool)->bool) (c:form->bool) /\
       (!(p:form).
            (p:form) IN (c:form->bool)
            ==> (literal:form->bool) (p:form))) /\
      (!(p:form).
           (p:form) IN (c:form->bool)
           ==> (positive:form->bool) (p:form)) /\
      ~(!(x:form). ~((x:form) IN (c:form->bool)))
      ==> (?(p:form).
               (p:form) IN (c:form->bool) /\
               (pholds:(form->bool)->form->bool) (\(x:form). (T:bool))
               (p:form)) [2] by MESON_TAC [PHOLDS_ALLTRUE_POSLIT];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [clause; PHOLDS_INTERP; allpositive; EXTENSION; NOT_IN_EMPTY]),2;
|miz}));;

let PHOLDS_ALLFALSE_NONPOSCLAUSE = Miz3_inline.prove
 (`!c. clause(c) /\ ~allpositive c ==> pholds (\x. F) (interp c)`,
  ("@binding:Logic/positive.ml:50:4:PHOLDS_ALLFALSE_NONPOSCLAUSE:0", {miz|!(c:form->bool).
    (clause:(form->bool)->bool) (c:form->bool) /\
    ~(allpositive:(form->bool)->bool) (c:form->bool)
    ==> (pholds:(form->bool)->form->bool) (\(x:form). (F:bool))
        ((interp:(form->bool)->form) (c:form->bool)) [1]
proof
  !(c:form->bool).
      ((FINITE:(form->bool)->bool) (c:form->bool) /\
       (!(p:form).
            (p:form) IN (c:form->bool)
            ==> (literal:form->bool) (p:form))) /\
      ~(!(p:form).
            (p:form) IN (c:form->bool)
            ==> (positive:form->bool) (p:form))
      ==> (?(p:form).
               (p:form) IN (c:form->bool) /\
               (pholds:(form->bool)->form->bool) (\(x:form). (F:bool))
               (p:form)) [2]
    by MESON_TAC [PHOLDS_ALLFALSE_NEGLIT; positive];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [clause; PHOLDS_INTERP; allpositive; EXTENSION; NOT_IN_EMPTY]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Main lemma from Robinson's original proof.                                *)
(* ------------------------------------------------------------------------- *)

let PRESOLUTION_LEMMA = Miz3_inline.prove
 (`!s. FINITE s /\ (!c. c IN s ==> clause c) /\
       ~psatisfiable (IMAGE interp s) /\ ~({} IN s)
       ==> ?c1 c2 p. c1 IN s /\ c2 IN s /\
                     (allpositive c1 \/ allpositive c2) /\
                     p IN c1 /\ ~~p IN c2 /\
                     ~((resolve p c1 c2) IN s)`,
  ("@binding:Logic/positive.ml:59:4:PRESOLUTION_LEMMA:0", {miz|!(s:(form->bool)->bool).
    (FINITE:((form->bool)->bool)->bool) (s:(form->bool)->bool) /\
    (!(c:form->bool).
         (c:form->bool) IN (s:(form->bool)->bool)
         ==> 
         (clause:(form->bool)->bool) (c:form->bool)) /\
    ~(psatisfiable:(form->bool)->bool)
     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
      (interp:(form->bool)->form)
     (s:(form->bool)->bool)) /\
    ~({} IN (s:(form->bool)->bool))
    ==> (?(c1:form->bool) 
            (c2:form->bool) 
            (p:form).
            (c1:form->bool) IN (s:(form->bool)->bool) /\
            (c2:form->bool) IN (s:(form->bool)->bool) /\
            ((allpositive:(form->bool)->bool) (c1:form->bool) \/
            (allpositive:(form->bool)->bool) (c2:form->bool)) /\
            (p:form) IN (c1:form->bool) /\
            (~~ :form->form) (p:form) IN (c2:form->bool) /\
            ~
            ((resolve:form->(form->bool)->(form->bool)->form->bool)
            (p:form)
            (c1:form->bool)
            (c2:form->bool) IN
            (s:(form->bool)->bool))) [1]
proof
  !(s:(form->bool)->bool).
      ~({} IN (s:(form->bool)->bool))
      ==> ~(psatisfiable:(form->bool)->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))
      ==> (!(c:form->bool).
              (c:form->bool) IN (s:(form->bool)->bool)
              ==> 
              (clause:(form->bool)->bool) (c:form->bool))
      ==> (FINITE:((form->bool)->bool)->bool) (s:(form->bool)->bool)
      ==> (?(c1:form->bool) 
              (c2:form->bool) 
              (p:form).
              (c1:form->bool) IN (s:(form->bool)->bool) /\
              (c2:form->bool) IN (s:(form->bool)->bool) /\
              ((allpositive:(form->bool)->bool) (c1:form->bool) \/
              (allpositive:(form->bool)->bool) (c2:form->bool)) /\
              (p:form) IN (c1:form->bool) /\
              (~~ :form->form) (p:form) IN (c2:form->bool) /\
              ~
              ((resolve:form->(form->bool)->(form->bool)->form->bool)
              (p:form)
              (c1:form->bool)
              (c2:form->bool) IN
              (s:(form->bool)->bool))) [2]
  proof
    let s be (form->bool)->bool;
    assume ~({} IN (s:(form->bool)->bool)) [3];
    assume ~(psatisfiable:(form->bool)->bool)
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)) [4];
    assume !(c:form->bool).
               (c:form->bool) IN (s:(form->bool)->bool)
               ==> (clause:(form->bool)->bool) (c:form->bool) [5];
    assume (FINITE:((form->bool)->bool)->bool) (s:(form->bool)->bool) [6];
    !(P:(form->bool)->bool).
        {(c:form->bool) | 
        (c:form->bool) IN (s:(form->bool)->bool) /\
        (allpositive:(form->bool)->bool) (c:form->bool)} =
        (P:(form->bool)->bool)
        ==> (?(c1:form->bool) 
                (c2:form->bool) 
                (p:form).
                (c1:form->bool) IN (s:(form->bool)->bool) /\
                (c2:form->bool) IN (s:(form->bool)->bool) /\
                ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                (p:form) IN (c1:form->bool) /\
                (~~ :form->form) (p:form) IN (c2:form->bool) /\
                ~
                ((resolve:form->(form->bool)->(form->bool)->form->bool)
                (p:form)
                (c1:form->bool)
                (c2:form->bool) IN
                (s:(form->bool)->bool))) [7]
    proof
      let P be (form->bool)->bool;
      assume {(c:form->bool) | 
             (c:form->bool) IN (s:(form->bool)->bool) /\
             (allpositive:(form->bool)->bool) (c:form->bool)} =
             (P:(form->bool)->bool) [8];
      !(N:(form->bool)->bool).
          {(c:form->bool) | 
          (c:form->bool) IN (s:(form->bool)->bool) /\
          ~(allpositive:(form->bool)->bool) (c:form->bool)} =
          (N:(form->bool)->bool)
          ==> (?(c1:form->bool) 
                  (c2:form->bool) 
                  (p:form).
                  (c1:form->bool) IN (s:(form->bool)->bool) /\
                  (c2:form->bool) IN (s:(form->bool)->bool) /\
                  ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                  (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                  (p:form) IN (c1:form->bool) /\
                  (~~ :form->form) (p:form) IN (c2:form->bool) /\
                  ~
                  ((resolve:form->(form->bool)->(form->bool)->form->bool)
                  (p:form)
                  (c1:form->bool)
                  (c2:form->bool) IN
                  (s:(form->bool)->bool))) [9]
      proof
        let N be (form->bool)->bool;
        assume {(c:form->bool) | 
               (c:form->bool) IN (s:(form->bool)->bool) /\
               ~(allpositive:(form->bool)->bool) (c:form->bool)} =
               (N:(form->bool)->bool) [10];
        (!(x:form->bool).
             (x:form->bool) IN (s:(form->bool)->bool)
             ==> ~(allpositive:(form->bool)->bool) (x:form->bool))
        ==> (F:bool) [11]
        proof
          assume !(x:form->bool).
                     (x:form->bool) IN (s:(form->bool)->bool)
                     ==> ~(allpositive:(form->bool)->bool)
                          (x:form->bool) [12];
          !(p:form).
              (p:form) IN
              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
              (s:(form->bool)->bool)
              ==> (pholds:(form->bool)->form->bool)
                  (\(p:form). (F:bool))
                  (p:form) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM; PHOLDS_ALLFALSE_NONPOSCLAUSE]),6,5,3,8,10,12;
          ?(v:form->bool).
              !(p:form).
                  (p:form) IN
                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                  (s:(form->bool)->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (p:form) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. F")),6,5,3,8,10,12,13;
          ~(psatisfiable:(form->bool)->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))
          ==> (F:bool) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfiable]),6,5,3,8,10,12,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~psatisfiable (IMAGE interp s)")),6,5,4,3,8,10,12,15;
        ~(!(x:form->bool).
              (x:form->bool) IN (s:(form->bool)->bool)
              ==> ~(allpositive:(form->bool)->bool) (x:form->bool)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,8,10,11;
        ~(!(x:form->bool).
              ((x:form->bool) IN (s:(form->bool)->bool) /\
               (allpositive:(form->bool)->bool) (x:form->bool)) =
              ((x:form->bool) IN {})) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IN_EMPTY; TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),6,5,4,3,8,10,16;
        ~({(c:form->bool) | 
          (c:form->bool) IN (s:(form->bool)->bool) /\
          (allpositive:(form->bool)->bool) (c:form->bool)} =
          {}) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),6,5,4,3,8,10,17;
        ~((P:(form->bool)->bool) = {}) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "P"),6,5,4,3,8,10,18;
        ~((P:(form->bool)->bool) = {})
        ==> (?(c1:form->bool) 
                 (c2:form->bool) 
                 (p:form).
                 (c1:form->bool) IN (s:(form->bool)->bool) /\
                 (c2:form->bool) IN (s:(form->bool)->bool) /\
                 ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                  (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                 (p:form) IN (c1:form->bool) /\
                 (~~ :form->form) (p:form) IN (c2:form->bool) /\
                 ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                   (p:form)
                   (c1:form->bool)
                   (c2:form->bool) IN
                   (s:(form->bool)->bool))) [20]
        proof
          assume ~((P:(form->bool)->bool) = {}) [21];
          (!(x:form->bool).
               (x:form->bool) IN (s:(form->bool)->bool)
               ==> (allpositive:(form->bool)->bool) (x:form->bool))
          ==> (F:bool) [22]
          proof
            assume !(x:form->bool).
                       (x:form->bool) IN (s:(form->bool)->bool)
                       ==> (allpositive:(form->bool)->bool)
                           (x:form->bool) [23];
            !(p:form) (x:form->bool).
                (x:form->bool) IN (s:(form->bool)->bool)
                ==> (p:form) =
                    (interp:(form->bool)->form) (x:form->bool)
                ==> (pholds:(form->bool)->form->bool)
                    (\(p:form). (T:bool))
                    ((interp:(form->bool)->form) (x:form->bool)) [24]
            proof
              let p be form;
              let x be form->bool;
              assume (x:form->bool) IN (s:(form->bool)->bool) [25];
              assume (p:form) =
                     (interp:(form->bool)->form) (x:form->bool) [26];
              (clause:(form->bool)->bool) (x:form->bool) /\
              (allpositive:(form->bool)->bool) (x:form->bool) /\
              ~((x:form->bool) = {}) [27]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,3,8,10,21,23,26,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PHOLDS_ALLTRUE_POSCLAUSE),6,5,3,8,10,21,23,26,25,27;
            !(p:form) (x:form->bool).
                (p:form) = (interp:(form->bool)->form) (x:form->bool) /\
                (x:form->bool) IN (s:(form->bool)->bool)
                ==> (pholds:(form->bool)->form->bool)
                    (\(p:form). (T:bool))
                    ((interp:(form->bool)->form) (x:form->bool)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,3,8,10,21,23,24;
            !(p:form).
                (p:form) IN
                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
                (s:(form->bool)->bool)
                ==> (pholds:(form->bool)->form->bool)
                    (\(p:form). (T:bool))
                    (p:form) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM]),6,5,3,8,10,21,23,28;
            ?(v:form->bool).
                !(p:form).
                    (p:form) IN
                    (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                    (s:(form->bool)->bool)
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (p:form) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. T")),6,5,3,8,10,21,23,29;
            ~(psatisfiable:(form->bool)->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool))
            ==> (F:bool) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfiable]),6,5,3,8,10,21,23,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~psatisfiable (IMAGE interp s)")),6,5,4,3,8,10,21,23,31;
          ~(!(x:form->bool).
                (x:form->bool) IN (s:(form->bool)->bool)
                ==> (allpositive:(form->bool)->bool) (x:form->bool)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,8,10,21,22;
          ~(!(x:form->bool).
                ((x:form->bool) IN (s:(form->bool)->bool) /\
                 ~(allpositive:(form->bool)->bool) (x:form->bool)) =
                ((x:form->bool) IN {})) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IN_EMPTY; TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),6,5,4,3,8,10,21,32;
          ~({(c:form->bool) | 
            (c:form->bool) IN (s:(form->bool)->bool) /\
            ~(allpositive:(form->bool)->bool) (c:form->bool)} =
            {}) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),6,5,4,3,8,10,21,33;
          ~((N:(form->bool)->bool) = {}) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "N"),6,5,4,3,8,10,21,34;
          ~((N:(form->bool)->bool) = {})
          ==> (?(c1:form->bool) 
                   (c2:form->bool) 
                   (p:form).
                   (c1:form->bool) IN (s:(form->bool)->bool) /\
                   (c2:form->bool) IN (s:(form->bool)->bool) /\
                   ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                    (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                   (p:form) IN (c1:form->bool) /\
                   (~~ :form->form) (p:form) IN (c2:form->bool) /\
                   ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                     (p:form)
                     (c1:form->bool)
                     (c2:form->bool) IN
                     (s:(form->bool)->bool))) [36]
          proof
            assume ~((N:(form->bool)->bool) = {}) [37];
            !(p:form) (x:form->bool).
                (p:form) = (interp:(form->bool)->form) (x:form->bool) /\
                (x:form->bool) IN (P:(form->bool)->bool)
                ==> (pholds:(form->bool)->form->bool)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (P:(form->bool)->bool))
                    (p:form) [38]
            proof
              let p be form;
              !(c:form->bool).
                  (p:form) = (interp:(form->bool)->form) (c:form->bool) /\
                  (c:form->bool) IN (P:(form->bool)->bool)
                  ==> (pholds:(form->bool)->form->bool)
                      ((UNIONS:((form->bool)->bool)->form->bool)
                      (P:(form->bool)->bool))
                      (p:form) [39]
              proof
                let c be form->bool;
                (c:form->bool) IN (P:(form->bool)->bool)
                ==> (pholds:(form->bool)->form->bool)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (P:(form->bool)->bool))
                    ((interp:(form->bool)->form) (c:form->bool)) [40]
                proof
                  assume (c:form->bool) IN (P:(form->bool)->bool) [41];
                  (c:form->bool) IN (P:(form->bool)->bool)
                  ==> ~(!(x:form->bool).
                            ((x:form->bool) IN (N:(form->bool)->bool)) =
                            ((x:form->bool) IN {}))
                  ==> ~(!(x:form->bool).
                            ((x:form->bool) IN (P:(form->bool)->bool)) =
                            ((x:form->bool) IN {}))
                  ==> (!(x:form->bool).
                           ((x:form->bool) IN (s:(form->bool)->bool) /\
                            ~(allpositive:(form->bool)->bool)
                             (x:form->bool)) =
                           ((x:form->bool) IN (N:(form->bool)->bool)))
                  ==> (!(x:form->bool).
                           ((x:form->bool) IN (s:(form->bool)->bool) /\
                            (allpositive:(form->bool)->bool)
                            (x:form->bool)) =
                           ((x:form->bool) IN (P:(form->bool)->bool)))
                  ==> (FINITE:(form->bool)->bool) (c:form->bool) [42]
                  proof
                    assume (c:form->bool) IN (P:(form->bool)->bool) [43];
                    assume ~(!(x:form->bool).
                                 ((x:form->bool) IN
                                  (N:(form->bool)->bool)) =
                                 ((x:form->bool) IN {})) [44];
                    assume ~(!(x:form->bool).
                                 ((x:form->bool) IN
                                  (P:(form->bool)->bool)) =
                                 ((x:form->bool) IN {})) [45];
                    assume !(x:form->bool).
                               ((x:form->bool) IN
                                (s:(form->bool)->bool) /\
                                ~(allpositive:(form->bool)->bool)
                                 (x:form->bool)) =
                               ((x:form->bool) IN
                                (N:(form->bool)->bool)) [46];
                    assume !(x:form->bool).
                               ((x:form->bool) IN
                                (s:(form->bool)->bool) /\
                                (allpositive:(form->bool)->bool)
                                (x:form->bool)) =
                               ((x:form->bool) IN
                                (P:(form->bool)->bool)) [47];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),6,5,4,3,47,46,45,44,43;
                  (FINITE:(form->bool)->bool) (c:form->bool) [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,41,42;
                  (FINITE:(form->bool)->bool) (c:form->bool)
                  ==> (pholds:(form->bool)->form->bool)
                      ((UNIONS:((form->bool)->bool)->form->bool)
                      (P:(form->bool)->bool))
                      ((interp:(form->bool)->form) (c:form->bool)) [49]
                  proof
                    assume (FINITE:(form->bool)->bool) (c:form->bool) [50];
                    (FINITE:(form->bool)->bool) (c:form->bool)
                    ==> (c:form->bool) IN (P:(form->bool)->bool)
                    ==> ~(!(x:form->bool).
                              ((x:form->bool) IN
                               (N:(form->bool)->bool)) =
                              ((x:form->bool) IN {}))
                    ==> ~(!(x:form->bool).
                              ((x:form->bool) IN
                               (P:(form->bool)->bool)) =
                              ((x:form->bool) IN {}))
                    ==> (!(x:form->bool).
                             ((x:form->bool) IN (s:(form->bool)->bool) /\
                              ~(allpositive:(form->bool)->bool)
                               (x:form->bool)) =
                             ((x:form->bool) IN (N:(form->bool)->bool)))
                    ==> (!(x:form->bool).
                             ((x:form->bool) IN (s:(form->bool)->bool) /\
                              (allpositive:(form->bool)->bool)
                              (x:form->bool)) =
                             ((x:form->bool) IN (P:(form->bool)->bool)))
                    ==> ~((c:form->bool) = {}) [51]
                    proof
                      assume (FINITE:(form->bool)->bool) (c:form->bool) [52];
                      assume (c:form->bool) IN (P:(form->bool)->bool) [53];
                      assume ~(!(x:form->bool).
                                   ((x:form->bool) IN
                                    (N:(form->bool)->bool)) =
                                   ((x:form->bool) IN {})) [54];
                      assume ~(!(x:form->bool).
                                   ((x:form->bool) IN
                                    (P:(form->bool)->bool)) =
                                   ((x:form->bool) IN {})) [55];
                      assume !(x:form->bool).
                                 ((x:form->bool) IN
                                  (s:(form->bool)->bool) /\
                                  ~(allpositive:(form->bool)->bool)
                                   (x:form->bool)) =
                                 ((x:form->bool) IN
                                  (N:(form->bool)->bool)) [56];
                      assume !(x:form->bool).
                                 ((x:form->bool) IN
                                  (s:(form->bool)->bool) /\
                                  (allpositive:(form->bool)->bool)
                                  (x:form->bool)) =
                                 ((x:form->bool) IN
                                  (P:(form->bool)->bool)) [57];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,57,56,55,54,53,52;
                    ~((c:form->bool) = {}) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,41,50,51;
                    !(q:form).
                        (q:form) IN (c:form->bool)
                        ==> (q:form) IN (c:form->bool) /\
                            (pholds:(form->bool)->form->bool)
                            ((UNIONS:((form->bool)->bool)->form->bool)
                            (P:(form->bool)->bool))
                            (q:form) [59]
                    proof
                      let q be form;
                      (q:form) IN (c:form->bool)
                      ==> (q:form) IN (c:form->bool) /\
                          (pholds:(form->bool)->form->bool)
                          ((UNIONS:((form->bool)->bool)->form->bool)
                          (P:(form->bool)->bool))
                          (q:form) [60]
                      proof
                        assume (q:form) IN (c:form->bool) [61];
                        (q:form) IN (c:form->bool)
                        ==> (FINITE:(form->bool)->bool) (c:form->bool)
                        ==> (c:form->bool) IN (P:(form->bool)->bool)
                        ==> ~(!(x:form->bool).
                                  ((x:form->bool) IN
                                   (N:(form->bool)->bool)) =
                                  ((x:form->bool) IN {}))
                        ==> ~(!(x:form->bool).
                                  ((x:form->bool) IN
                                   (P:(form->bool)->bool)) =
                                  ((x:form->bool) IN {}))
                        ==> (!(x:form->bool).
                                 ((x:form->bool) IN
                                  (s:(form->bool)->bool) /\
                                  ~(allpositive:(form->bool)->bool)
                                   (x:form->bool)) =
                                 ((x:form->bool) IN
                                  (N:(form->bool)->bool)))
                        ==> (!(x:form->bool).
                                 ((x:form->bool) IN
                                  (s:(form->bool)->bool) /\
                                  (allpositive:(form->bool)->bool)
                                  (x:form->bool)) =
                                 ((x:form->bool) IN
                                  (P:(form->bool)->bool)))
                        ==> (positive:form->bool) (q:form) [62]
                        proof
                          assume (q:form) IN (c:form->bool) [63];
                          assume (FINITE:(form->bool)->bool)
                                 (c:form->bool) [64];
                          assume (c:form->bool) IN
                                 (P:(form->bool)->bool) [65];
                          assume ~(!(x:form->bool).
                                       ((x:form->bool) IN
                                        (N:(form->bool)->bool)) =
                                       ((x:form->bool) IN {})) [66];
                          assume ~(!(x:form->bool).
                                       ((x:form->bool) IN
                                        (P:(form->bool)->bool)) =
                                       ((x:form->bool) IN {})) [67];
                          assume !(x:form->bool).
                                     ((x:form->bool) IN
                                      (s:(form->bool)->bool) /\
                                      ~(allpositive:(form->bool)->bool)
                                       (x:form->bool)) =
                                     ((x:form->bool) IN
                                      (N:(form->bool)->bool)) [68];
                          assume !(x:form->bool).
                                     ((x:form->bool) IN
                                      (s:(form->bool)->bool) /\
                                      (allpositive:(form->bool)->bool)
                                      (x:form->bool)) =
                                     ((x:form->bool) IN
                                      (P:(form->bool)->bool)) [69];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [allpositive]),6,5,4,3,69,68,67,66,65,64,63;
                        (positive:form->bool) (q:form) [70]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,41,50,61,62;
                        (positive:form->bool) (q:form)
                        ==> (pholds:(form->bool)->form->bool)
                            ((UNIONS:((form->bool)->bool)->form->bool)
                            (P:(form->bool)->bool))
                            (q:form) [71]
                        proof
                          assume (positive:form->bool) (q:form) [72];
                          (positive:form->bool) (q:form)
                          ==> (q:form) IN (c:form->bool)
                          ==> (FINITE:(form->bool)->bool)
                              (c:form->bool)
                          ==> (c:form->bool) IN (P:(form->bool)->bool)
                          ==> ~(!(x:form->bool).
                                    ((x:form->bool) IN
                                     (N:(form->bool)->bool)) =
                                    ((x:form->bool) IN {}))
                          ==> ~(!(x:form->bool).
                                    ((x:form->bool) IN
                                     (P:(form->bool)->bool)) =
                                    ((x:form->bool) IN {}))
                          ==> (!(x:form->bool).
                                   ((x:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    ~(allpositive:(form->bool)->bool)
                                     (x:form->bool)) =
                                   ((x:form->bool) IN
                                    (N:(form->bool)->bool)))
                          ==> (!(x:form->bool).
                                   ((x:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    (allpositive:(form->bool)->bool)
                                    (x:form->bool)) =
                                   ((x:form->bool) IN
                                    (P:(form->bool)->bool)))
                          ==> (atom:form->bool) (q:form) [73]
                          proof
                            assume (positive:form->bool) (q:form) [74];
                            assume (q:form) IN (c:form->bool) [75];
                            assume (FINITE:(form->bool)->bool)
                                   (c:form->bool) [76];
                            assume (c:form->bool) IN
                                   (P:(form->bool)->bool) [77];
                            assume ~(!(x:form->bool).
                                         ((x:form->bool) IN
                                          (N:(form->bool)->bool)) =
                                         ((x:form->bool) IN {})) [78];
                            assume ~(!(x:form->bool).
                                         ((x:form->bool) IN
                                          (P:(form->bool)->bool)) =
                                         ((x:form->bool) IN {})) [79];
                            assume !(x:form->bool).
                                       ((x:form->bool) IN
                                        (s:(form->bool)->bool) /\
                                        ~(allpositive:(form->bool)->bool)
                                         (x:form->bool)) =
                                       ((x:form->bool) IN
                                        (N:(form->bool)->bool)) [80];
                            assume !(x:form->bool).
                                       ((x:form->bool) IN
                                        (s:(form->bool)->bool) /\
                                        (allpositive:(form->bool)->bool)
                                        (x:form->bool)) =
                                       ((x:form->bool) IN
                                        (P:(form->bool)->bool)) [81];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause; literal; positive; negative]),6,5,4,3,81,80,79,78,77,76,75,74;
                          (atom:form->bool) (q:form) [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,41,50,61,72,73;
                          !(q':num) (l:(term)list).
                              (q:form) =
                              (Atom:num->(term)list->form) (q':num)
                              (l:(term)list)
                              ==> (UNIONS:((form->bool)->bool)->form->bool)
                                  (P:(form->bool)->bool)
                                  ((Atom:num->(term)list->form)
                                   (q':num)
                                  (l:(term)list)) [83]
                          proof
                            let q' be num;
                            let l be (term)list;
                            ?(t:form->bool).
                                (t:form->bool) IN
                                (P:(form->bool)->bool) /\
                                (q:form) IN (t:form->bool) [84]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,8,10,21,37,41,50,61,72;
                            (q:form) IN
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (P:(form->bool)->bool) [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS]),6,5,4,3,8,10,21,37,41,50,61,72,84;
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (P:(form->bool)->bool)
                            (q:form) [86]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [GSYM IN]),6,5,4,3,8,10,21,37,41,50,61,72,85;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,5,4,3,8,10,21,37,41,50,61,72,86;
                          !(q':num) (l:(term)list).
                              (q:form) =
                              (Atom:num->(term)list->form) (q':num)
                              (l:(term)list)
                              ==> (UNIONS:((form->bool)->bool)->form->bool)
                                  (P:(form->bool)->bool)
                                  ((Atom:num->(term)list->form)
                                   (q':num)
                                  (l:(term)list)) [87]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),6,5,4,3,8,10,21,37,41,50,61,72,83;
                          (atom:form->bool) (q:form)
                          ==> (pholds:(form->bool)->form->bool)
                              ((UNIONS:((form->bool)->bool)->form->bool)
                              (P:(form->bool)->bool))
                              (q:form) [88]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ATOM; LEFT_IMP_EXISTS_THM; PHOLDS]),6,5,4,3,8,10,21,37,41,50,61,72,87;
                          (pholds:(form->bool)->form->bool)
                          ((UNIONS:((form->bool)->bool)->form->bool)
                          (P:(form->bool)->bool))
                          (q:form) [89]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "atom q") MP_TAC),6,5,4,3,8,10,21,37,41,50,61,72,82,88;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,37,41,50,61,72,89;
                        (pholds:(form->bool)->form->bool)
                        ((UNIONS:((form->bool)->bool)->form->bool)
                        (P:(form->bool)->bool))
                        (q:form) [90]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "positive q") ASSUME_TAC),6,5,4,3,8,10,21,37,41,50,61,70,71;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,41,50,61,90;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,8,10,21,37,41,50,60;
                    !(p:form).
                        (p:form) IN (c:form->bool)
                        ==> (p:form) IN (c:form->bool) /\
                            (pholds:(form->bool)->form->bool)
                            ((UNIONS:((form->bool)->bool)->form->bool)
                            (P:(form->bool)->bool))
                            (p:form) [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),6,5,4,3,8,10,21,37,41,50,59;
                    (?(x:form). (x:form) IN (c:form->bool))
                    ==> (?(p:form).
                             (p:form) IN (c:form->bool) /\
                             (pholds:(form->bool)->form->bool)
                             ((UNIONS:((form->bool)->bool)->form->bool)
                             (P:(form->bool)->bool))
                             (p:form)) [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,8,10,21,37,41,50,91;
                    ~((c:form->bool) = {})
                    ==> (?(p:form).
                             (p:form) IN (c:form->bool) /\
                             (pholds:(form->bool)->form->bool)
                             ((UNIONS:((form->bool)->bool)->form->bool)
                             (P:(form->bool)->bool))
                             (p:form)) [93]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; NOT_FORALL_THM]),6,5,4,3,8,10,21,37,41,50,92;
                    ?(p:form).
                        (p:form) IN (c:form->bool) /\
                        (pholds:(form->bool)->form->bool)
                        ((UNIONS:((form->bool)->bool)->form->bool)
                        (P:(form->bool)->bool))
                        (p:form) [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(c:form->bool = {})") MP_TAC),6,5,4,3,8,10,21,37,41,50,58,93;
                    (pholds:(form->bool)->form->bool)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (P:(form->bool)->bool))
                    ((interp:(form->bool)->form) (c:form->bool)) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP]),6,5,4,3,8,10,21,37,41,50,94;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,37,41,50,95;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(c:form->bool)") ASSUME_TAC),6,5,4,3,8,10,21,37,41,48,49;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)),6,5,4,3,8,10,21,37,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "c:form->bool")),6,5,4,3,8,10,21,37,39;
            (UNIONS:((form->bool)->bool)->form->bool)
            (P:(form->bool)->bool) psatisfies
            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
            (P:(form->bool)->bool) [96]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfies; IN_IMAGE; IN_UNIONS; LEFT_IMP_EXISTS_THM]),6,5,4,3,8,10,21,37,38;
            (FINITE:((form->bool)->bool)->bool) (s:(form->bool)->bool) /\
            {(c:form->bool) | 
            (c:form->bool) IN (s:(form->bool)->bool) /\
            (allpositive:(form->bool)->bool) (c:form->bool)} SUBSET
            (s:(form->bool)->bool) [97]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),6,5,4,3,8,10,21,37;
            ?(t:(form->bool)->bool).
                (FINITE:((form->bool)->bool)->bool)
                (t:(form->bool)->bool) /\
                {(c:form->bool) | 
                (c:form->bool) IN (s:(form->bool)->bool) /\
                (allpositive:(form->bool)->bool) (c:form->bool)} SUBSET
                (t:(form->bool)->bool) [98]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:(form->bool)->bool")),6,5,4,3,8,10,21,37,97;
            (FINITE:((form->bool)->bool)->bool)
            {(c:form->bool) | 
            (c:form->bool) IN (s:(form->bool)->bool) /\
            (allpositive:(form->bool)->bool) (c:form->bool)} [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),6,5,4,3,8,10,21,37,98;
            (FINITE:((form->bool)->bool)->bool) (P:(form->bool)->bool) [100]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "P"),6,5,4,3,8,10,21,37,99;
            ~(!(x:form->bool).
                  ((x:form->bool) IN (N:(form->bool)->bool)) =
                  ((x:form->bool) IN {}))
            ==> ~(!(x:form->bool).
                      ((x:form->bool) IN (P:(form->bool)->bool)) =
                      ((x:form->bool) IN {}))
            ==> (!(x:form->bool).
                     ((x:form->bool) IN (s:(form->bool)->bool) /\
                      ~(allpositive:(form->bool)->bool) (x:form->bool)) =
                     ((x:form->bool) IN (N:(form->bool)->bool)))
            ==> (!(x:form->bool).
                     ((x:form->bool) IN (s:(form->bool)->bool) /\
                      (allpositive:(form->bool)->bool) (x:form->bool)) =
                     ((x:form->bool) IN (P:(form->bool)->bool)))
            ==> (FINITE:((form->bool)->bool)->bool)
                (P:(form->bool)->bool)
            ==> (!(t:form->bool).
                     (t:form->bool) IN (P:(form->bool)->bool)
                     ==> (FINITE:(form->bool)->bool) (t:form->bool)) [101]
            proof
              assume ~(!(x:form->bool).
                           ((x:form->bool) IN (N:(form->bool)->bool)) =
                           ((x:form->bool) IN {})) [102];
              assume ~(!(x:form->bool).
                           ((x:form->bool) IN (P:(form->bool)->bool)) =
                           ((x:form->bool) IN {})) [103];
              assume !(x:form->bool).
                         ((x:form->bool) IN (s:(form->bool)->bool) /\
                          ~(allpositive:(form->bool)->bool)
                           (x:form->bool)) =
                         ((x:form->bool) IN (N:(form->bool)->bool)) [104];
              assume !(x:form->bool).
                         ((x:form->bool) IN (s:(form->bool)->bool) /\
                          (allpositive:(form->bool)->bool)
                          (x:form->bool)) =
                         ((x:form->bool) IN (P:(form->bool)->bool)) [105];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),6,5,4,3,105,104,103,102;
            (FINITE:((form->bool)->bool)->bool) (P:(form->bool)->bool)
            ==> (!(t:form->bool).
                     (t:form->bool) IN (P:(form->bool)->bool)
                     ==> (FINITE:(form->bool)->bool) (t:form->bool)) [106]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,101;
            (FINITE:((form->bool)->bool)->bool) (P:(form->bool)->bool)
            ==> (FINITE:(form->bool)->bool)
                ((UNIONS:((form->bool)->bool)->form->bool)
                (P:(form->bool)->bool)) [107]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_UNIONS]),6,5,4,3,8,10,21,37,106;
            (FINITE:(form->bool)->bool)
            ((UNIONS:((form->bool)->bool)->form->bool)
            (P:(form->bool)->bool)) [108]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(P:(form->bool)->bool)") MP_TAC),6,5,4,3,8,10,21,37,100,107;
            (UNIONS:((form->bool)->bool)->form->bool)
            (P:(form->bool)->bool) psatisfies
            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
            (P:(form->bool)->bool) /\
            (FINITE:(form->bool)->bool)
            ((UNIONS:((form->bool)->bool)->form->bool)
            (P:(form->bool)->bool)) [109]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10,21,37,96,108;
            (UNIONS:((form->bool)->bool)->form->bool)
            (P:(form->bool)->bool) psatisfies
            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
            (P:(form->bool)->bool) /\
            (UNIONS:((form->bool)->bool)->form->bool)
            (P:(form->bool)->bool) HAS_SIZE
            (CARD:(form->bool)->num)
            ((UNIONS:((form->bool)->bool)->form->bool)
            (P:(form->bool)->bool)) [110]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE]),6,5,4,3,8,10,21,37,109;
            ?(v:form->bool).
                (v:form->bool) psatisfies
                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
                (P:(form->bool)->bool) /\
                (v:form->bool) HAS_SIZE
                (CARD:(form->bool)->num)
                ((UNIONS:((form->bool)->bool)->form->bool)
                (P:(form->bool)->bool)) [111]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(UNIONS P):form->bool")),6,5,4,3,8,10,21,37,110;
            ?(n:num) (v:form->bool).
                (v:form->bool) psatisfies
                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
                (P:(form->bool)->bool) /\
                (v:form->bool) HAS_SIZE (n:num) [112]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD((UNIONS P):form->bool)")),6,5,4,3,8,10,21,37,111;
            !(n:num).
                (?(v:form->bool).
                     (v:form->bool) psatisfies
                     (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                     (P:(form->bool)->bool) /\
                     (v:form->bool) HAS_SIZE (n:num)) /\
                (!(m:num) 
                     (v:form->bool).
                     (m:num) < (n:num) /\
                     (v:form->bool) HAS_SIZE (m:num)
                     ==> ~
                     ((v:form->bool) psatisfies
                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                      (P:(form->bool)->bool)))
                ==> (?(c1:form->bool) 
                        (c2:form->bool) 
                        (p:form).
                        (c1:form->bool) IN (s:(form->bool)->bool) /\
                        (c2:form->bool) IN (s:(form->bool)->bool) /\
                        ((allpositive:(form->bool)->bool)
                        (c1:form->bool) \/
                        (allpositive:(form->bool)->bool)
                        (c2:form->bool)) /\
                        (p:form) IN (c1:form->bool) /\
                        (~~ :form->form) (p:form) IN (c2:form->bool) /\
                        ~
                        ((resolve:form->(form->bool)->(form->bool)->form->bool)
                        (p:form)
                        (c1:form->bool)
                        (c2:form->bool) IN
                        (s:(form->bool)->bool))) [113]
            proof
              let n be num;
              (!(m:num) (v:form->bool).
                   (m:num) < (n:num) /\ (v:form->bool) HAS_SIZE (m:num)
                   ==> ~((v:form->bool) psatisfies
                         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                         (P:(form->bool)->bool)))
              ==> (?(v:form->bool).
                       (v:form->bool) psatisfies
                       (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                       (P:(form->bool)->bool) /\
                       (v:form->bool) HAS_SIZE (n:num))
              ==> (?(c1:form->bool) 
                       (c2:form->bool) 
                       (p:form).
                       (c1:form->bool) IN (s:(form->bool)->bool) /\
                       (c2:form->bool) IN (s:(form->bool)->bool) /\
                       ((allpositive:(form->bool)->bool)
                        (c1:form->bool) \/
                        (allpositive:(form->bool)->bool)
                        (c2:form->bool)) /\
                       (p:form) IN (c1:form->bool) /\
                       (~~ :form->form) (p:form) IN (c2:form->bool) /\
                       ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                         (p:form)
                         (c1:form->bool)
                         (c2:form->bool) IN
                         (s:(form->bool)->bool))) [114]
              proof
                assume !(m:num) (v:form->bool).
                           (m:num) < (n:num) /\
                           (v:form->bool) HAS_SIZE (m:num)
                           ==> ~((v:form->bool) psatisfies
                                 (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                 (P:(form->bool)->bool)) [115];
                !(v:form->bool).
                    (v:form->bool) HAS_SIZE (n:num)
                    ==> (v:form->bool) psatisfies
                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                        (P:(form->bool)->bool)
                    ==> (?(c1:form->bool) 
                            (c2:form->bool) 
                            (p:form).
                            (c1:form->bool) IN (s:(form->bool)->bool) /\
                            (c2:form->bool) IN (s:(form->bool)->bool) /\
                            ((allpositive:(form->bool)->bool)
                            (c1:form->bool) \/
                            (allpositive:(form->bool)->bool)
                            (c2:form->bool)) /\
                            (p:form) IN (c1:form->bool) /\
                            (~~ :form->form) (p:form) IN
                            (c2:form->bool) /\
                            ~
                            ((resolve:form->(form->bool)->(form->bool)->form->bool)
                            (p:form)
                            (c1:form->bool)
                            (c2:form->bool) IN
                            (s:(form->bool)->bool))) [116]
                proof
                  let v be form->bool;
                  assume (v:form->bool) HAS_SIZE (n:num) [117];
                  assume (v:form->bool) psatisfies
                         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                         (P:(form->bool)->bool) [118];
                  !(p:form) (x:form->bool).
                      ((p:form) =
                       (interp:(form->bool)->form) (x:form->bool) /\
                       (x:form->bool) IN (s:(form->bool)->bool)) /\
                      ~(pholds:(form->bool)->form->bool) (v:form->bool)
                       ((interp:(form->bool)->form) (x:form->bool))
                      ==> (?(c:form->bool) 
                               (m:num).
                               (c:form->bool) IN (N:(form->bool)->bool) /\
                               ~(pholds:(form->bool)->form->bool)
                                (v:form->bool)
                                (
                                (interp:(form->bool)->form)
                                (c:form->bool)) /\
                               {(p:form) | 
                               (p:form) IN (c:form->bool) /\
                               (negative:form->bool) (p:form)} HAS_SIZE
                               (m:num)) [119]
                  proof
                    let p be form;
                    !(k:form->bool).
                        ((p:form) =
                         (interp:(form->bool)->form) (k:form->bool) /\
                         (k:form->bool) IN (s:(form->bool)->bool)) /\
                        ~(pholds:(form->bool)->form->bool)
                         (v:form->bool)
                         ((interp:(form->bool)->form) (k:form->bool))
                        ==> (?(m:num).
                                 (k:form->bool) IN
                                 (N:(form->bool)->bool) /\
                                 ~(pholds:(form->bool)->form->bool)
                                  (v:form->bool)
                                  (
                                  (interp:(form->bool)->form)
                                  (k:form->bool)) /\
                                 {(p:form) | 
                                 (p:form) IN (k:form->bool) /\
                                 (negative:form->bool) (p:form)} HAS_SIZE
                                 (m:num)) [120]
                    proof
                      let k be form->bool;
                      ~(pholds:(form->bool)->form->bool) (v:form->bool)
                       ((interp:(form->bool)->form) (k:form->bool))
                      ==> (k:form->bool) IN (s:(form->bool)->bool)
                      ==> (p:form) =
                          (interp:(form->bool)->form) (k:form->bool)
                      ==> (?(m:num).
                               (k:form->bool) IN (N:(form->bool)->bool) /\
                               ~(pholds:(form->bool)->form->bool)
                                (v:form->bool)
                                ((interp:(form->bool)->form)
                                (k:form->bool)) /\
                               {(p:form) | 
                               (p:form) IN (k:form->bool) /\
                               (negative:form->bool) (p:form)} HAS_SIZE
                               (m:num)) [121]
                      proof
                        assume ~(pholds:(form->bool)->form->bool)
                                (v:form->bool)
                                ((interp:(form->bool)->form)
                                (k:form->bool)) [122];
                        assume (k:form->bool) IN (s:(form->bool)->bool) [123];
                        assume (p:form) =
                               (interp:(form->bool)->form)
                               (k:form->bool) [124];
                        (allpositive:(form->bool)->bool) (k:form->bool)
                        ==> (F:bool) [125]
                        proof
                          assume (allpositive:(form->bool)->bool)
                                 (k:form->bool) [126];
                          (allpositive:(form->bool)->bool)
                          (k:form->bool)
                          ==> ~(pholds:(form->bool)->form->bool)
                               (v:form->bool)
                               ((interp:(form->bool)->form)
                               (k:form->bool))
                          ==> (k:form->bool) IN (s:(form->bool)->bool)
                          ==> (p:form) =
                              (interp:(form->bool)->form)
                              (k:form->bool)
                          ==> (v:form->bool) HAS_SIZE (n:num)
                          ==> (v:form->bool) psatisfies
                              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                              (P:(form->bool)->bool)
                          ==> (!(m:num) (v:form->bool).
                                   (m:num) < (n:num) /\
                                   (v:form->bool) HAS_SIZE (m:num)
                                   ==> ~((v:form->bool) psatisfies
                                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                        (P:(form->bool)->bool)))
                          ==> ~(!(x:form->bool).
                                    ((x:form->bool) IN
                                     (N:(form->bool)->bool)) =
                                    ((x:form->bool) IN {}))
                          ==> ~(!(x:form->bool).
                                    ((x:form->bool) IN
                                     (P:(form->bool)->bool)) =
                                    ((x:form->bool) IN {}))
                          ==> (!(x:form->bool).
                                   ((x:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    ~(allpositive:(form->bool)->bool)
                                     (x:form->bool)) =
                                   ((x:form->bool) IN
                                    (N:(form->bool)->bool)))
                          ==> (!(x:form->bool).
                                   ((x:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    (allpositive:(form->bool)->bool)
                                    (x:form->bool)) =
                                   ((x:form->bool) IN
                                    (P:(form->bool)->bool)))
                          ==> (k:form->bool) IN (P:(form->bool)->bool) [127]
                          proof
                            assume (allpositive:(form->bool)->bool)
                                   (k:form->bool) [128];
                            assume ~(pholds:(form->bool)->form->bool)
                                    (v:form->bool)
                                    ((interp:(form->bool)->form)
                                    (k:form->bool)) [129];
                            assume (k:form->bool) IN
                                   (s:(form->bool)->bool) [130];
                            assume (p:form) =
                                   (interp:(form->bool)->form)
                                   (k:form->bool) [131];
                            assume (v:form->bool) HAS_SIZE (n:num) [132];
                            assume (v:form->bool) psatisfies
                                   (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                   (interp:(form->bool)->form)
                                   (P:(form->bool)->bool) [133];
                            assume !(m:num) (v:form->bool).
                                       (m:num) < (n:num) /\
                                       (v:form->bool) HAS_SIZE (m:num)
                                       ==> ~((v:form->bool) psatisfies
                                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                             (interp:(form->bool)->form)
                                             (P:(form->bool)->bool)) [134];
                            assume ~(!(x:form->bool).
                                         ((x:form->bool) IN
                                          (N:(form->bool)->bool)) =
                                         ((x:form->bool) IN {})) [135];
                            assume ~(!(x:form->bool).
                                         ((x:form->bool) IN
                                          (P:(form->bool)->bool)) =
                                         ((x:form->bool) IN {})) [136];
                            assume !(x:form->bool).
                                       ((x:form->bool) IN
                                        (s:(form->bool)->bool) /\
                                        ~(allpositive:(form->bool)->bool)
                                         (x:form->bool)) =
                                       ((x:form->bool) IN
                                        (N:(form->bool)->bool)) [137];
                            assume !(x:form->bool).
                                       ((x:form->bool) IN
                                        (s:(form->bool)->bool) /\
                                        (allpositive:(form->bool)->bool)
                                        (x:form->bool)) =
                                       ((x:form->bool) IN
                                        (P:(form->bool)->bool)) [138];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,3,138,137,136,135,134,133,132,131,130,129,128;
                          (k:form->bool) IN (P:(form->bool)->bool) [139]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,3,8,10,21,37,115,118,117,124,123,122,126,127;
                          (k:form->bool) IN (P:(form->bool)->bool)
                          ==> (F:bool) [140]
                          proof
                            assume (k:form->bool) IN
                                   (P:(form->bool)->bool) [141];
                            (F:bool) [142]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_IMAGE; psatisfies]),6,5,3,8,10,21,37,115,118,117,124,123,122,126,141;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,3,8,10,21,37,115,118,117,124,123,122,126,141,142;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(k:form->bool) IN P") ASSUME_TAC),6,5,3,8,10,21,37,115,118,117,124,123,122,126,139,140;
                        ~(allpositive:(form->bool)->bool)
                         (k:form->bool) [143]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,3,8,10,21,37,115,118,117,124,123,122,125;
                        (k:form->bool) IN
                        {(c:form->bool) | 
                        (c:form->bool) IN (s:(form->bool)->bool) /\
                        ~(allpositive:(form->bool)->bool)
                         (c:form->bool)} [144]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),6,5,3,8,10,21,37,115,118,117,124,123,122,143;
                        (k:form->bool) IN (N:(form->bool)->bool) [145]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "N"),6,5,3,8,10,21,37,115,118,117,124,123,122,144;
                        (FINITE:(form->bool)->bool) (k:form->bool) [146]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),6,5,3,8,10,21,37,115,118,117,124,123,122;
                        (FINITE:(form->bool)->bool) (k:form->bool) /\
                        {(p:form) | (p:form) IN (k:form->bool) /\
                                    (negative:form->bool) (p:form)} SUBSET
                        (k:form->bool) [147]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM]),6,5,3,8,10,21,37,115,118,117,124,123,122,146;
                        ?(t:form->bool).
                            (FINITE:(form->bool)->bool) (t:form->bool) /\
                            {(p:form) | 
                            (p:form) IN (k:form->bool) /\
                            (negative:form->bool) (p:form)} SUBSET
                            (t:form->bool) [148]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:form->bool")),6,5,3,8,10,21,37,115,118,117,124,123,122,147;
                        (FINITE:(form->bool)->bool)
                        {(p:form) | (p:form) IN (k:form->bool) /\
                                    (negative:form->bool) (p:form)} [149]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),6,5,3,8,10,21,37,115,118,117,124,123,122,148;
                        (k:form->bool) IN (N:(form->bool)->bool) /\
                        (FINITE:(form->bool)->bool)
                        {(p:form) | (p:form) IN (k:form->bool) /\
                                    (negative:form->bool) (p:form)} [150]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,3,8,10,21,37,115,118,117,124,123,122,145,149;
                        (k:form->bool) IN (N:(form->bool)->bool) /\
                        ~(pholds:(form->bool)->form->bool)
                         (v:form->bool)
                         ((interp:(form->bool)->form) (k:form->bool)) /\
                        {(p:form) | (p:form) IN (k:form->bool) /\
                                    (negative:form->bool) (p:form)} HAS_SIZE
                        (CARD:(form->bool)->num)
                        {(p:form) | (p:form) IN (k:form->bool) /\
                                    (negative:form->bool) (p:form)} [151]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE]),6,5,3,8,10,21,37,115,118,117,124,123,122,150;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD {p | p IN k /\\ negative p}")),6,5,3,8,10,21,37,115,118,117,124,123,122,151;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,3,8,10,21,37,115,118,117,121;
                    !(c:form->bool).
                        ((p:form) =
                         (interp:(form->bool)->form) (c:form->bool) /\
                         (c:form->bool) IN (s:(form->bool)->bool)) /\
                        ~(pholds:(form->bool)->form->bool)
                         (v:form->bool)
                         ((interp:(form->bool)->form) (c:form->bool))
                        ==> (?(m:num).
                                 (c:form->bool) IN
                                 (N:(form->bool)->bool) /\
                                 ~(pholds:(form->bool)->form->bool)
                                  (v:form->bool)
                                  (
                                  (interp:(form->bool)->form)
                                  (c:form->bool)) /\
                                 {(p:form) | 
                                 (p:form) IN (c:form->bool) /\
                                 (negative:form->bool) (p:form)} HAS_SIZE
                                 (m:num)) [152]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:form->bool")),6,5,3,8,10,21,37,115,118,117,120;
                    (?(x:form->bool).
                         ((p:form) =
                          (interp:(form->bool)->form) (x:form->bool) /\
                          (x:form->bool) IN (s:(form->bool)->bool)) /\
                         ~(pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          ((interp:(form->bool)->form) (x:form->bool)))
                    ==> (?(c:form->bool) 
                             (m:num).
                             (c:form->bool) IN (N:(form->bool)->bool) /\
                             ~(pholds:(form->bool)->form->bool)
                              (v:form->bool)
                              ((interp:(form->bool)->form)
                              (c:form->bool)) /\
                             {(p:form) | 
                             (p:form) IN (c:form->bool) /\
                             (negative:form->bool) (p:form)} HAS_SIZE
                             (m:num)) [153]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,3,8,10,21,37,115,118,117,152;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM]),6,5,3,8,10,21,37,115,118,117,153;
                  !(p:form) (x:form->bool).
                      ~((p:form) =
                        (interp:(form->bool)->form) (x:form->bool) /\
                        (x:form->bool) IN (s:(form->bool)->bool)
                        ==> (pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            ((interp:(form->bool)->form)
                            (x:form->bool)))
                      ==> (?(c:form->bool) 
                               (m:num).
                               (c:form->bool) IN (N:(form->bool)->bool) /\
                               ~(pholds:(form->bool)->form->bool)
                                (v:form->bool)
                                (
                                (interp:(form->bool)->form)
                                (c:form->bool)) /\
                               {(p:form) | 
                               (p:form) IN (c:form->bool) /\
                               (negative:form->bool) (p:form)} HAS_SIZE
                               (m:num)) [154]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),6,5,3,8,10,21,37,115,118,117,119;
                  (?(p:form).
                       ~((p:form) IN
                         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                         (s:(form->bool)->bool)
                         ==> (pholds:(form->bool)->form->bool)
                             (v:form->bool)
                             (p:form)))
                  ==> (?(c:form->bool) 
                           (m:num).
                           (c:form->bool) IN (N:(form->bool)->bool) /\
                           ~(pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            ((interp:(form->bool)->form)
                            (c:form->bool)) /\
                           {(p:form) | 
                           (p:form) IN (c:form->bool) /\
                           (negative:form->bool) (p:form)} HAS_SIZE
                           (m:num)) [155]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; IN_IMAGE; NOT_FORALL_THM]),6,5,3,8,10,21,37,115,118,117,154;
                  (!(v:form->bool).
                       ?(p:form).
                           ~((p:form) IN
                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                             (s:(form->bool)->bool)
                             ==> 
                             (pholds:(form->bool)->form->bool)
                             (v:form->bool)
                             (p:form)))
                  ==> (?(c:form->bool) 
                           (m:num).
                           (c:form->bool) IN (N:(form->bool)->bool) /\
                           ~(pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            ((interp:(form->bool)->form)
                            (c:form->bool)) /\
                           {(p:form) | 
                           (p:form) IN (c:form->bool) /\
                           (negative:form->bool) (p:form)} HAS_SIZE
                           (m:num)) [156]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "v:form->bool")))),6,5,3,8,10,21,37,115,118,117,155;
                  ~(psatisfiable:(form->bool)->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))
                  ==> (?(c:form->bool) 
                           (m:num).
                           (c:form->bool) IN (N:(form->bool)->bool) /\
                           ~(pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            ((interp:(form->bool)->form)
                            (c:form->bool)) /\
                           {(p:form) | 
                           (p:form) IN (c:form->bool) /\
                           (negative:form->bool) (p:form)} HAS_SIZE
                           (m:num)) [157]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfiable; NOT_EXISTS_THM; NOT_FORALL_THM]),6,5,3,8,10,21,37,115,118,117,156;
                  ?(c:form->bool) 
                      (m:num).
                      (c:form->bool) IN (N:(form->bool)->bool) /\
                      ~(pholds:(form->bool)->form->bool) (v:form->bool)
                       ((interp:(form->bool)->form) (c:form->bool)) /\
                      {(p:form) | 
                      (p:form) IN (c:form->bool) /\
                      (negative:form->bool) (p:form)} HAS_SIZE
                      (m:num) [158]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~psatisfiable (IMAGE interp s)")),6,5,4,3,8,10,21,37,115,118,117,157;
                  ?(m:num) (c:form->bool).
                      (c:form->bool) IN (N:(form->bool)->bool) /\
                      ~(pholds:(form->bool)->form->bool) (v:form->bool)
                       ((interp:(form->bool)->form) (c:form->bool)) /\
                      {(p:form) | 
                      (p:form) IN (c:form->bool) /\
                      (negative:form->bool) (p:form)} HAS_SIZE
                      (m:num) [159]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [SWAP_EXISTS_THM]),6,5,4,3,8,10,21,37,115,118,117,158;
                  !(m:num).
                      (!(m':num).
                           (m':num) < (m:num)
                           ==> ~
                           (?(c:form->bool).
                              (c:form->bool) IN (N:(form->bool)->bool) /\
                              ~
                              (pholds:(form->bool)->form->bool)
                              (v:form->bool)
                              (
                              (interp:(form->bool)->form)
                              (c:form->bool)) /\
                              {
                              (p:form) | 
                              (p:form) IN (c:form->bool) /\
                              (negative:form->bool) (p:form)} HAS_SIZE
                              (m':num)))
                      ==> (?(c:form->bool).
                              (c:form->bool) IN (N:(form->bool)->bool) /\
                              ~
                              (pholds:(form->bool)->form->bool)
                              (v:form->bool)
                              (
                              (interp:(form->bool)->form)
                              (c:form->bool)) /\
                              {
                              (p:form) | 
                              (p:form) IN (c:form->bool) /\
                              (negative:form->bool) (p:form)} HAS_SIZE
                              (m:num))
                      ==> (?(c1:form->bool) 
                              (c2:form->bool) 
                              (p:form).
                              (c1:form->bool) IN (s:(form->bool)->bool) /\
                              (c2:form->bool) IN (s:(form->bool)->bool) /\
                              ((allpositive:(form->bool)->bool)
                              (c1:form->bool) \/
                              (allpositive:(form->bool)->bool)
                              (c2:form->bool)) /\
                              (p:form) IN (c1:form->bool) /\
                              (~~ :form->form) (p:form) IN
                              (c2:form->bool) /\
                              ~
                              ((resolve:form->(form->bool)->(form->bool)->form->bool)
                              (p:form)
                              (c1:form->bool)
                              (c2:form->bool) IN
                              (s:(form->bool)->bool))) [160]
                  proof
                    let m be num;
                    assume !(m':num).
                               (m':num) < (m:num)
                               ==> ~(?(c:form->bool).
                                         (c:form->bool) IN
                                         (N:(form->bool)->bool) /\
                                         ~
                                         (pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         (
                                         (interp:(form->bool)->form)
                                         (c:form->bool)) /\
                                         {
                                         (p:form) | 
                                         (p:form) IN (c:form->bool) /\
                                         (negative:form->bool) (p:form)} HAS_SIZE
                                         (m':num)) [161];
                    !(k:form->bool).
                        {(p:form) | 
                        (p:form) IN (k:form->bool) /\
                        (negative:form->bool) (p:form)} HAS_SIZE
                        (m:num)
                        ==> ~(pholds:(form->bool)->form->bool)
                             (v:form->bool)
                             ((interp:(form->bool)->form)
                             (k:form->bool))
                        ==> (k:form->bool) IN (N:(form->bool)->bool)
                        ==> (?(c1:form->bool) 
                                (c2:form->bool) 
                                (p:form).
                                (c1:form->bool) IN
                                (s:(form->bool)->bool) /\
                                (c2:form->bool) IN
                                (s:(form->bool)->bool) /\
                                ((allpositive:(form->bool)->bool)
                                (c1:form->bool) \/
                                (allpositive:(form->bool)->bool)
                                (c2:form->bool)) /\
                                (p:form) IN (c1:form->bool) /\
                                (~~ :form->form) (p:form) IN
                                (c2:form->bool) /\
                                ~
                                ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                (p:form)
                                (c1:form->bool)
                                (c2:form->bool) IN
                                (s:(form->bool)->bool))) [162]
                    proof
                      let k be form->bool;
                      assume {(p:form) | (p:form) IN (k:form->bool) /\
                                         (negative:form->bool) (p:form)} HAS_SIZE
                             (m:num) [163];
                      assume ~(pholds:(form->bool)->form->bool)
                              (v:form->bool)
                              ((interp:(form->bool)->form)
                              (k:form->bool)) [164];
                      assume (k:form->bool) IN (N:(form->bool)->bool) [165];
                      !(r:form).
                          (r:form) IN (k:form->bool) /\
                          (negative:form->bool) (r:form)
                          ==> (?(c1:form->bool) 
                                  (c2:form->bool) 
                                  (p:form).
                                  (c1:form->bool) IN
                                  (s:(form->bool)->bool) /\
                                  (c2:form->bool) IN
                                  (s:(form->bool)->bool) /\
                                  ((!(p:form).
                                  (p:form) IN (c1:form->bool)
                                  ==> ~
                                  (negative:form->bool) (p:form)) \/
                                  (!(p:form).
                                  (p:form) IN (c2:form->bool)
                                  ==> ~
                                  (negative:form->bool) (p:form))) /\
                                  (p:form) IN (c1:form->bool) /\
                                  (~~ :form->form) (p:form) IN
                                  (c2:form->bool) /\
                                  ~
                                  ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                  (p:form)
                                  (c1:form->bool)
                                  (c2:form->bool) IN
                                  (s:(form->bool)->bool))) [166]
                      proof
                        let r be form;
                        (r:form) IN (k:form->bool)
                        ==> (?(q:form).
                                 (r:form) = (Not:form->form) (q:form))
                        ==> (?(c1:form->bool) 
                                 (c2:form->bool) 
                                 (p:form).
                                 (c1:form->bool) IN
                                 (s:(form->bool)->bool) /\
                                 (c2:form->bool) IN
                                 (s:(form->bool)->bool) /\
                                 ((!(p:form).
                                    (p:form) IN (c1:form->bool)
                                    ==> ~
                                    (?(q:form).
                                    (p:form) =
                                    (Not:form->form) (q:form))) \/
                                  (!(p:form).
                                    (p:form) IN (c2:form->bool)
                                    ==> ~
                                    (?(q:form).
                                    (p:form) =
                                    (Not:form->form) (q:form)))) /\
                                 (p:form) IN (c1:form->bool) /\
                                 (~~ :form->form) (p:form) IN
                                 (c2:form->bool) /\
                                 ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                   (p:form)
                                   (c1:form->bool)
                                   (c2:form->bool) IN
                                   (s:(form->bool)->bool))) [167]
                        proof
                          assume (r:form) IN (k:form->bool) [168];
                          !(l:form).
                              (Not:form->form) (l:form) IN
                              (k:form->bool)
                              ==> (?(c1:form->bool) 
                                      (c2:form->bool) 
                                      (p:form).
                                      (c1:form->bool) IN
                                      (s:(form->bool)->bool) /\
                                      (c2:form->bool) IN
                                      (s:(form->bool)->bool) /\
                                      ((!(p:form).
                                      (p:form) IN (c1:form->bool)
                                      ==> ~
                                      (?(q:form).
                                      (p:form) =
                                      (Not:form->form) (q:form))) \/
                                      (!(p:form).
                                      (p:form) IN (c2:form->bool)
                                      ==> ~
                                      (?(q:form).
                                      (p:form) =
                                      (Not:form->form) (q:form)))) /\
                                      (p:form) IN (c1:form->bool) /\
                                      (~~ :form->form) (p:form) IN
                                      (c2:form->bool) /\
                                      ~
                                      ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (p:form)
                                      (c1:form->bool)
                                      (c2:form->bool) IN
                                      (s:(form->bool)->bool))) [169]
                          proof
                            let l be form;
                            assume (Not:form->form) (l:form) IN
                                   (k:form->bool) [170];
                            (Not:form->form) (l:form) IN (k:form->bool)
                            ==> {(p:form) | 
                                (p:form) IN (k:form->bool) /\
                                (negative:form->bool) (p:form)} HAS_SIZE
                                (m:num)
                            ==> ~(pholds:(form->bool)->form->bool)
                                 (v:form->bool)
                                 ((interp:(form->bool)->form)
                                 (k:form->bool))
                            ==> (k:form->bool) IN
                                (N:(form->bool)->bool)
                            ==> (!(m':num).
                                     (m':num) < (m:num)
                                     ==> ~(?(c:form->bool).
                                          (c:form->bool) IN
                                          (N:(form->bool)->bool) /\
                                          ~
                                          (pholds:(form->bool)->form->bool)
                                          (v:form->bool)
                                          (
                                          (interp:(form->bool)->form)
                                          (c:form->bool)) /\
                                          {
                                          (p:form) | 
                                          (p:form) IN (c:form->bool) /\
                                          (negative:form->bool)
                                          (p:form)} HAS_SIZE
                                          (m':num)))
                            ==> (v:form->bool) HAS_SIZE (n:num)
                            ==> (v:form->bool) psatisfies
                                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                                (P:(form->bool)->bool)
                            ==> (!(m:num) (v:form->bool).
                                     (m:num) < (n:num) /\
                                     (v:form->bool) HAS_SIZE (m:num)
                                     ==> ~((v:form->bool) psatisfies
                                          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                          (interp:(form->bool)->form)
                                          (P:(form->bool)->bool)))
                            ==> ~(!(x:form->bool).
                                      ((x:form->bool) IN
                                       (N:(form->bool)->bool)) =
                                      ((x:form->bool) IN {}))
                            ==> ~(!(x:form->bool).
                                      ((x:form->bool) IN
                                       (P:(form->bool)->bool)) =
                                      ((x:form->bool) IN {}))
                            ==> (!(x:form->bool).
                                     ((x:form->bool) IN
                                      (s:(form->bool)->bool) /\
                                      ~(allpositive:(form->bool)->bool)
                                       (x:form->bool)) =
                                     ((x:form->bool) IN
                                      (N:(form->bool)->bool)))
                            ==> (!(x:form->bool).
                                     ((x:form->bool) IN
                                      (s:(form->bool)->bool) /\
                                      (allpositive:(form->bool)->bool)
                                      (x:form->bool)) =
                                     ((x:form->bool) IN
                                      (P:(form->bool)->bool)))
                            ==> (clause:(form->bool)->bool)
                                (k:form->bool) [171]
                            proof
                              assume (Not:form->form) (l:form) IN
                                     (k:form->bool) [172];
                              assume {(p:form) | (p:form) IN
                                                 (k:form->bool) /\
                                                 (negative:form->bool)
                                                 (p:form)} HAS_SIZE
                                     (m:num) [173];
                              assume ~(pholds:(form->bool)->form->bool)
                                      (v:form->bool)
                                      ((interp:(form->bool)->form)
                                      (k:form->bool)) [174];
                              assume (k:form->bool) IN
                                     (N:(form->bool)->bool) [175];
                              assume !(m':num).
                                         (m':num) < (m:num)
                                         ==> ~(?(c:form->bool).
                                                   (c:form->bool) IN
                                                   (N:(form->bool)->bool) /\
                                                   ~
                                                   (pholds:(form->bool)->form->bool)
                                                   (v:form->bool)
                                                   (
                                                   (interp:(form->bool)->form)
                                                   (c:form->bool)) /\
                                                   {
                                                   (p:form) | 
                                                   (p:form) IN
                                                   (c:form->bool) /\
                                                   (negative:form->bool)
                                                   (p:form)} HAS_SIZE
                                                   (m':num)) [176];
                              assume (v:form->bool) HAS_SIZE (n:num) [177];
                              assume (v:form->bool) psatisfies
                                     (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                     (interp:(form->bool)->form)
                                     (P:(form->bool)->bool) [178];
                              assume !(m:num) (v:form->bool).
                                         (m:num) < (n:num) /\
                                         (v:form->bool) HAS_SIZE
                                         (m:num)
                                         ==> ~((v:form->bool) psatisfies
                                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                               (interp:(form->bool)->form)
                                               (P:(form->bool)->bool)) [179];
                              assume ~(!(x:form->bool).
                                           ((x:form->bool) IN
                                            (N:(form->bool)->bool)) =
                                           ((x:form->bool) IN {})) [180];
                              assume ~(!(x:form->bool).
                                           ((x:form->bool) IN
                                            (P:(form->bool)->bool)) =
                                           ((x:form->bool) IN {})) [181];
                              assume !(x:form->bool).
                                         ((x:form->bool) IN
                                          (s:(form->bool)->bool) /\
                                          ~(allpositive:(form->bool)->bool)
                                           (x:form->bool)) =
                                         ((x:form->bool) IN
                                          (N:(form->bool)->bool)) [182];
                              assume !(x:form->bool).
                                         ((x:form->bool) IN
                                          (s:(form->bool)->bool) /\
                                          (allpositive:(form->bool)->bool)
                                          (x:form->bool)) =
                                         ((x:form->bool) IN
                                          (P:(form->bool)->bool)) [183];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),6,5,4,3,183,182,181,180,179,178,177,176,175,174,173,172;
                            (clause:(form->bool)->bool) (k:form->bool) [184]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,171;
                            (clause:(form->bool)->bool) (k:form->bool)
                            ==> (?(c1:form->bool) 
                                     (c2:form->bool) 
                                     (p:form).
                                     (c1:form->bool) IN
                                     (s:(form->bool)->bool) /\
                                     (c2:form->bool) IN
                                     (s:(form->bool)->bool) /\
                                     ((!(p:form).
                                        (p:form) IN (c1:form->bool)
                                        ==> ~
                                        (?(q:form).
                                        (p:form) =
                                        (Not:form->form) (q:form))) \/
                                      (!(p:form).
                                        (p:form) IN (c2:form->bool)
                                        ==> ~
                                        (?(q:form).
                                        (p:form) =
                                        (Not:form->form) (q:form)))) /\
                                     (p:form) IN (c1:form->bool) /\
                                     (~~ :form->form) (p:form) IN
                                     (c2:form->bool) /\
                                     ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                       (p:form)
                                       (c1:form->bool)
                                       (c2:form->bool) IN
                                       (s:(form->bool)->bool))) [185]
                            proof
                              assume (clause:(form->bool)->bool)
                                     (k:form->bool) [186];
                              (literal:form->bool)
                              ((Not:form->form) (l:form)) [187]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186;
                              (literal:form->bool)
                              ((Not:form->form) (l:form))
                              ==> (atom:form->bool) (l:form) [188]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [LEFT_IMP_EXISTS_THM; literal; Not_DEF; form_INJ; atom]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186;
                              (atom:form->bool) (l:form) [189]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal(Not l)") MP_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,187,188;
                              (atom:form->bool) (l:form)
                              ==> (?(c1:form->bool) 
                                       (c2:form->bool) 
                                       (p:form).
                                       (c1:form->bool) IN
                                       (s:(form->bool)->bool) /\
                                       (c2:form->bool) IN
                                       (s:(form->bool)->bool) /\
                                       ((!(p:form).
                                          (p:form) IN (c1:form->bool)
                                          ==> ~
                                          (?(q:form).
                                          (p:form) =
                                          (Not:form->form) (q:form))) \/
                                        (!(p:form).
                                          (p:form) IN (c2:form->bool)
                                          ==> ~
                                          (?(q:form).
                                          (p:form) =
                                          (Not:form->form) (q:form)))) /\
                                       (p:form) IN (c1:form->bool) /\
                                       (~~ :form->form) (p:form) IN
                                       (c2:form->bool) /\
                                       ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                         (p:form)
                                         (c1:form->bool)
                                         (c2:form->bool) IN
                                         (s:(form->bool)->bool))) [190]
                              proof
                                assume (atom:form->bool) (l:form) [191];
                                !(q:num) (l':(term)list).
                                    (l:form) =
                                    (Atom:num->(term)list->form)
                                    (q:num)
                                    (l':(term)list)
                                    ==> (pholds:(form->bool)->form->bool)
                                        (v:form->bool)
                                        (l:form)
                                    ==> (v:form->bool) (l:form) [192]
                                proof
                                  let q be num;
                                  let l' be (term)list;
                                  assume (l:form) =
                                         (Atom:num->(term)list->form)
                                         (q:num)
                                         (l':(term)list) [193];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [PHOLDS]),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,193;
                                (pholds:(form->bool)->form->bool)
                                (v:form->bool)
                                (l:form)
                                ==> (v:form->bool) (l:form) [194]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [ATOM]))),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,192;
                                ~((Not:form->form) (l:form) IN
                                  (k:form->bool) /\
                                  (pholds:(form->bool)->form->bool)
                                  (v:form->bool)
                                  ((Not:form->form) (l:form)))
                                ==> (v:form->bool) (l:form) [195]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PHOLDS]),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,194;
                                (!(p:form).
                                     ~((p:form) IN (k:form->bool) /\
                                       (pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       (p:form)))
                                ==> (v:form->bool) (l:form) [196]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Not l")))),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,195;
                                ~(pholds:(form->bool)->form->bool)
                                 (v:form->bool)
                                 ((interp:(form->bool)->form)
                                 (k:form->bool))
                                ==> (v:form->bool) (l:form) = (T:bool) [197]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP; CLAUSE_FINITE; NOT_EXISTS_THM]),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,196;
                                (v:form->bool) (l:form) = (T:bool) [198]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~pholds v (interp k)")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,197;
                                (v:form->bool) (l:form) = (T:bool)
                                ==> (?(c1:form->bool) 
                                         (c2:form->bool) 
                                         (p:form).
                                         (c1:form->bool) IN
                                         (s:(form->bool)->bool) /\
                                         (c2:form->bool) IN
                                         (s:(form->bool)->bool) /\
                                         ((!(p:form).
                                            (p:form) IN (c1:form->bool)
                                            ==> ~
                                            (?(q:form).
                                            (p:form) =
                                            (Not:form->form) (q:form))) \/
                                          (!(p:form).
                                            (p:form) IN (c2:form->bool)
                                            ==> ~
                                            (?(q:form).
                                            (p:form) =
                                            (Not:form->form) (q:form)))) /\
                                         (p:form) IN (c1:form->bool) /\
                                         (~~ :form->form) (p:form) IN
                                         (c2:form->bool) /\
                                         ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                           (p:form)
                                           (c1:form->bool)
                                           (c2:form->bool) IN
                                           (s:(form->bool)->bool))) [199]
                                proof
                                  assume (v:form->bool) (l:form) =
                                         (T:bool) [200];
                                  (v:form->bool) (l:form) = (T:bool)
                                  ==> (atom:form->bool) (l:form)
                                  ==> (clause:(form->bool)->bool)
                                      (k:form->bool)
                                  ==> (Not:form->form) (l:form) IN
                                      (k:form->bool)
                                  ==> {(p:form) | 
                                      (p:form) IN (k:form->bool) /\
                                      (negative:form->bool) (p:form)} HAS_SIZE
                                      (m:num)
                                  ==> ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       (k:form->bool))
                                  ==> (k:form->bool) IN
                                      (N:(form->bool)->bool)
                                  ==> (!(m':num).
                                           (m':num) < (m:num)
                                           ==> ~(?(c:form->bool).
                                                (c:form->bool) IN
                                                (N:(form->bool)->bool) /\
                                                ~
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (
                                                (interp:(form->bool)->form)
                                                (c:form->bool)) /\
                                                {
                                                (p:form) | 
                                                (p:form) IN
                                                (c:form->bool) /\
                                                (negative:form->bool)
                                                (p:form)} HAS_SIZE
                                                (m':num)))
                                  ==> (v:form->bool) HAS_SIZE 0
                                  ==> (v:form->bool) psatisfies
                                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                      (interp:(form->bool)->form)
                                      (P:(form->bool)->bool)
                                  ==> (!(m:num) (v:form->bool).
                                           (m:num) < 0 /\
                                           (v:form->bool) HAS_SIZE
                                           (m:num)
                                           ==> ~((v:form->bool) psatisfies
                                                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                (interp:(form->bool)->form)
                                                (P:(form->bool)->bool)))
                                  ==> (F:bool) [201]
                                  proof
                                    assume (v:form->bool) (l:form) =
                                           (T:bool) [202];
                                    assume (atom:form->bool) (l:form) [203];
                                    assume (clause:(form->bool)->bool)
                                           (k:form->bool) [204];
                                    assume (Not:form->form) (l:form) IN
                                           (k:form->bool) [205];
                                    assume {(p:form) | (p:form) IN
                                                       (k:form->bool) /\
                                                       (negative:form->bool)
                                                       (p:form)} HAS_SIZE
                                           (m:num) [206];
                                    assume ~(pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            ((interp:(form->bool)->form)
                                            (k:form->bool)) [207];
                                    assume (k:form->bool) IN
                                           (N:(form->bool)->bool) [208];
                                    assume !(m':num).
                                               (m':num) < (m:num)
                                               ==> ~(?(c:form->bool).
                                                         (c:form->bool) IN
                                                         (N:(form->bool)->bool) /\
                                                         ~
                                                         (pholds:(form->bool)->form->bool)
                                                         (v:form->bool)
                                                         (
                                                         (interp:(form->bool)->form)
                                                         (c:form->bool)) /\
                                                         {
                                                         (p:form) | 
                                                         (p:form) IN
                                                         (c:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                                         (m':num)) [209];
                                    assume (v:form->bool) HAS_SIZE 0 [210];
                                    assume (v:form->bool) psatisfies
                                           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                           (interp:(form->bool)->form)
                                           (P:(form->bool)->bool) [211];
                                    assume !(m:num) (v:form->bool).
                                               (m:num) < 0 /\
                                               (v:form->bool) HAS_SIZE
                                               (m:num)
                                               ==> ~((v:form->bool) psatisfies
                                                     (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                     (interp:(form->bool)->form)
                                                     (P:(form->bool)->bool)) [212];
                                    (l:form) IN (v:form->bool) [213]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN]),6,5,4,3,8,10,21,37,212,211,209,208,207,206,205,204,203,202;
                                    ((l:form) IN (v:form->bool)) =
                                    ((l:form) IN {})
                                    ==> (F:bool) [214]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IN_EMPTY]),6,5,4,3,8,10,21,37,212,211,209,208,207,206,205,204,203,202,213;
                                    ~(!(x:form).
                                          ((x:form) IN (v:form->bool)) =
                                          ((x:form) IN {})) [215]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "l:form")))),6,5,4,3,8,10,21,37,212,211,209,208,207,206,205,204,203,202,214;
                                    (v:form->bool) = {} ==> (F:bool) [216]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION]),6,5,4,3,8,10,21,37,212,211,209,208,207,206,205,204,203,202,215;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [HAS_SIZE_0]))),6,5,4,3,8,10,21,37,212,211,210,209,208,207,206,205,204,203,202,216;
                                  ~((n:num) = 0) [217]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,201;
                                  (n:num) - 1 < (n:num) [218]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "~(n = 0) ==> n - 1 < n"))),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,217;
                                  (v:form->bool) (l:form)
                                  ==> (atom:form->bool) (l:form)
                                  ==> (clause:(form->bool)->bool)
                                      (k:form->bool)
                                  ==> (Not:form->form) (l:form) IN
                                      (k:form->bool)
                                  ==> (FINITE:(form->bool)->bool)
                                      {(p:form) | 
                                      (p:form) IN (k:form->bool) /\
                                      (negative:form->bool) (p:form)} /\
                                      (CARD:(form->bool)->num)
                                      {(p:form) | 
                                      (p:form) IN (k:form->bool) /\
                                      (negative:form->bool) (p:form)} =
                                      (m:num)
                                  ==> ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       (k:form->bool))
                                  ==> (k:form->bool) IN
                                      (N:(form->bool)->bool)
                                  ==> (!(m':num).
                                           (m':num) < (m:num)
                                           ==> ~(?(c:form->bool).
                                                (c:form->bool) IN
                                                (N:(form->bool)->bool) /\
                                                ~
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (
                                                (interp:(form->bool)->form)
                                                (c:form->bool)) /\
                                                (FINITE:(form->bool)->bool)
                                                {
                                                (p:form) | 
                                                (p:form) IN
                                                (c:form->bool) /\
                                                (negative:form->bool)
                                                (p:form)} /\
                                                (CARD:(form->bool)->num)
                                                {
                                                (p:form) | 
                                                (p:form) IN
                                                (c:form->bool) /\
                                                (negative:form->bool)
                                                (p:form)} =
                                                (m':num)))
                                  ==> (FINITE:(form->bool)->bool)
                                      (v:form->bool) /\
                                      (CARD:(form->bool)->num)
                                      (v:form->bool) =
                                      (n:num)
                                  ==> (v:form->bool) psatisfies
                                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                      (interp:(form->bool)->form)
                                      (P:(form->bool)->bool)
                                  ==> (!(m:num) (v:form->bool).
                                           (m:num) < (n:num) /\
                                           (FINITE:(form->bool)->bool)
                                           (v:form->bool) /\
                                           (CARD:(form->bool)->num)
                                           (v:form->bool) =
                                           (m:num)
                                           ==> ~((v:form->bool) psatisfies
                                                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                (interp:(form->bool)->form)
                                                (P:(form->bool)->bool)))
                                  ==> (\(p:form).
                                           if (p:form) = (l:form)
                                           then (F:bool)
                                           else (v:form->bool) (p:form)) HAS_SIZE
                                      (n:num) - 1 [219]
                                  proof
                                    assume (v:form->bool) (l:form) [220];
                                    assume (atom:form->bool) (l:form) [221];
                                    assume (clause:(form->bool)->bool)
                                           (k:form->bool) [222];
                                    assume (Not:form->form) (l:form) IN
                                           (k:form->bool) [223];
                                    assume (FINITE:(form->bool)->bool)
                                           {(p:form) | (p:form) IN
                                                       (k:form->bool) /\
                                                       (negative:form->bool)
                                                       (p:form)} /\
                                           (CARD:(form->bool)->num)
                                           {(p:form) | (p:form) IN
                                                       (k:form->bool) /\
                                                       (negative:form->bool)
                                                       (p:form)} =
                                           (m:num) [224];
                                    assume ~(pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            ((interp:(form->bool)->form)
                                            (k:form->bool)) [225];
                                    assume (k:form->bool) IN
                                           (N:(form->bool)->bool) [226];
                                    assume !(m':num).
                                               (m':num) < (m:num)
                                               ==> ~(?(c:form->bool).
                                                         (c:form->bool) IN
                                                         (N:(form->bool)->bool) /\
                                                         ~
                                                         (pholds:(form->bool)->form->bool)
                                                         (v:form->bool)
                                                         (
                                                         (interp:(form->bool)->form)
                                                         (c:form->bool)) /\
                                                         (FINITE:(form->bool)->bool)
                                                         {
                                                         (p:form) | 
                                                         (p:form) IN
                                                         (c:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} /\
                                                         (CARD:(form->bool)->num)
                                                         {
                                                         (p:form) | 
                                                         (p:form) IN
                                                         (c:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} =
                                                         (m':num)) [227];
                                    assume (FINITE:(form->bool)->bool)
                                           (v:form->bool) /\
                                           (CARD:(form->bool)->num)
                                           (v:form->bool) =
                                           (n:num) [228];
                                    assume (v:form->bool) psatisfies
                                           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                           (interp:(form->bool)->form)
                                           (P:(form->bool)->bool) [229];
                                    assume !(m:num) (v:form->bool).
                                               (m:num) < (n:num) /\
                                               (FINITE:(form->bool)->bool)
                                               (v:form->bool) /\
                                               (CARD:(form->bool)->num)
                                               (v:form->bool) =
                                               (m:num)
                                               ==> ~((v:form->bool) psatisfies
                                                     (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                     (interp:(form->bool)->form)
                                                     (P:(form->bool)->bool)) [230];
                                    !(x:form).
                                        ((x:form) IN
                                         (\(p:form).
                                              if (p:form) = (l:form)
                                              then 
                                             (F:bool)
                                              else 
                                             (v:form->bool)
                                             (p:form))) =
                                        ((x:form) IN (v:form->bool) /\
                                         ~((x:form) = (l:form))) [231]
                                    proof
                                      let x be form;
                                      (x:form) = (l:form)
                                      ==> (F:bool) =
                                          ((v:form->bool) (x:form) /\
                                           ~(T:bool)) [232]
                                      proof
                                        assume (x:form) = (l:form) [233];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220,233;
                                      ~((x:form) = (l:form))
                                      ==> (v:form->bool) (x:form) =
                                          ((v:form->bool) (x:form) /\
                                           ~(F:bool)) [234]
                                      proof
                                        assume ~((x:form) = (l:form)) [235];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220,235;
                                      (if (x:form) = (l:form)
                                       then (F:bool)
                                       else (v:form->bool) (x:form)) =
                                      ((v:form->bool) (x:form) /\
                                       ~((x:form) = (l:form))) [236]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220,232,234;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220,236;
                                    (\(p:form).
                                         if (p:form) = (l:form)
                                         then (F:bool)
                                         else (v:form->bool) (p:form)) =
                                    (v:form->bool) DELETE (l:form) [237]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_DELETE]),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220,231;
                                    (if (l:form) IN (v:form->bool)
                                     then (n:num) - 1
                                     else (n:num)) =
                                    (n:num) - 1 [238]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN]),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220;
                                    (FINITE:(form->bool)->bool)
                                    ((v:form->bool) DELETE (l:form)) /\
                                    (CARD:(form->bool)->num)
                                    ((v:form->bool) DELETE (l:form)) =
                                    (n:num) - 1 [239]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_DELETE; CARD_DELETE]),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220,238;
                                    (FINITE:(form->bool)->bool)
                                    (\(p:form).
                                         if (p:form) = (l:form)
                                         then (F:bool)
                                         else (v:form->bool) (p:form)) /\
                                    (CARD:(form->bool)->num)
                                    (\(p:form).
                                         if (p:form) = (l:form)
                                         then (F:bool)
                                         else (v:form->bool) (p:form)) =
                                    (n:num) - 1 [240]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "(\\p:form. if p = l then F else v(p)) = v DELETE l")
  SUBST1_TAC),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220,237,239;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE]),6,5,4,3,8,10,21,37,230,229,228,227,226,225,224,223,222,221,220,240;
                                  (\(p:form).
                                       if (p:form) = (l:form)
                                       then (F:bool)
                                       else (v:form->bool) (p:form)) HAS_SIZE
                                  (n:num) - 1 [241]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,219;
                                  (n:num) - 1 < (n:num) /\
                                  (\(p:form).
                                       if (p:form) = (l:form)
                                       then (F:bool)
                                       else (v:form->bool) (p:form)) HAS_SIZE
                                  (n:num) - 1 [242]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,218,241;
                                  (!(j:form->bool).
                                       (j:form->bool) IN
                                       (P:(form->bool)->bool) /\
                                       (l:form) IN (j:form->bool)
                                       ==> (pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           ((j:form->bool) DELETE
                                            (l:form))))
                                  ==> (\(p:form).
                                           if (p:form) = (l:form)
                                           then 
                                          (F:bool)
                                           else 
                                          (v:form->bool) (p:form)) psatisfies
                                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                      (interp:(form->bool)->form)
                                      (P:(form->bool)->bool) [243]
                                  proof
                                    assume !(j:form->bool).
                                               (j:form->bool) IN
                                               (P:(form->bool)->bool) /\
                                               (l:form) IN
                                               (j:form->bool)
                                               ==> (pholds:(form->bool)->form->bool)
                                                   (v:form->bool)
                                                   ((interp:(form->bool)->form)
                                                   ((j:form->bool) DELETE
                                                    (l:form))) [244];
                                    !(p:form).
                                        (p:form) IN
                                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                        (P:(form->bool)->bool)
                                        ==> (pholds:(form->bool)->form->bool)
                                            (\(p:form).
                                                if 
                                               (p:form) = (l:form)
                                                then 
                                               (F:bool)
                                                else 
                                               (v:form->bool)
                                               (p:form))
                                            (p:form) [245]
                                    proof
                                      let p be form;
                                      !(c:form->bool).
                                          (p:form) =
                                          (interp:(form->bool)->form)
                                          (c:form->bool) /\
                                          (c:form->bool) IN
                                          (P:(form->bool)->bool)
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(p:form).
                                                  if 
                                                 (p:form) =
                                                 (l:form)
                                                  then 
                                                 (F:bool)
                                                  else 
                                                 (v:form->bool)
                                                 (p:form))
                                              ((interp:(form->bool)->form)
                                              (c:form->bool)) [246]
                                      proof
                                        let c be form->bool;
                                        (c:form->bool) IN
                                        (P:(form->bool)->bool)
                                        ==> (pholds:(form->bool)->form->bool)
                                            (\(p:form).
                                                 if (p:form) = (l:form)
                                                 then 
                                                (F:bool)
                                                 else 
                                                (v:form->bool)
                                                (p:form))
                                            ((interp:(form->bool)->form)
                                            (c:form->bool)) [247]
                                        proof
                                          assume (c:form->bool) IN
                                                 (P:(form->bool)->bool) [248];
                                          (c:form->bool) IN
                                          (P:(form->bool)->bool)
                                          ==> (v:form->bool) (l:form)
                                          ==> (atom:form->bool)
                                              (l:form)
                                          ==> (clause:(form->bool)->bool)
                                              (k:form->bool)
                                          ==> (Not:form->form) (l:form) IN
                                              (k:form->bool)
                                          ==> {(p:form) | 
                                              (p:form) IN
                                              (k:form->bool) /\
                                              (negative:form->bool)
                                              (p:form)} HAS_SIZE
                                              (m:num)
                                          ==> ~(pholds:(form->bool)->form->bool)
                                               (v:form->bool)
                                               ((interp:(form->bool)->form)
                                               (k:form->bool))
                                          ==> (k:form->bool) IN
                                              (N:(form->bool)->bool)
                                          ==> (!(m':num).
                                                   (m':num) < (m:num)
                                                   ==> ~(?(c:form->bool).
                                                        (c:form->bool) IN
                                                        (N:(form->bool)->bool) /\
                                                        ~
                                                        (pholds:(form->bool)->form->bool)
                                                        (v:form->bool)
                                                        (
                                                        (interp:(form->bool)->form)
                                                        (c:form->bool)) /\
                                                        {
                                                        (p:form) | 
                                                        (p:form) IN
                                                        (c:form->bool) /\
                                                        (negative:form->bool)
                                                        (p:form)} HAS_SIZE
                                                        (m':num)))
                                          ==> (v:form->bool) HAS_SIZE
                                              (n:num)
                                          ==> (v:form->bool) psatisfies
                                              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                              (interp:(form->bool)->form)
                                              (P:(form->bool)->bool)
                                          ==> (!(m:num) (v:form->bool).
                                                   (m:num) < (n:num) /\
                                                   (v:form->bool) HAS_SIZE
                                                   (m:num)
                                                   ==> ~((v:form->bool) psatisfies
                                                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                        (interp:(form->bool)->form)
                                                        (P:(form->bool)->bool)))
                                          ==> ~(!(x:form->bool).
                                                    ((x:form->bool) IN
                                                     (N:(form->bool)->bool)) =
                                                    ((x:form->bool) IN
                                                     {}))
                                          ==> ~(!(x:form->bool).
                                                    ((x:form->bool) IN
                                                     (P:(form->bool)->bool)) =
                                                    ((x:form->bool) IN
                                                     {}))
                                          ==> (!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (s:(form->bool)->bool) /\
                                                    ~(allpositive:(form->bool)->bool)
                                                     (x:form->bool)) =
                                                   ((x:form->bool) IN
                                                    (N:(form->bool)->bool)))
                                          ==> (!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (s:(form->bool)->bool) /\
                                                    (allpositive:(form->bool)->bool)
                                                    (x:form->bool)) =
                                                   ((x:form->bool) IN
                                                    (P:(form->bool)->bool)))
                                          ==> (clause:(form->bool)->bool)
                                              (c:form->bool) [249]
                                          proof
                                            assume (c:form->bool) IN
                                                   (P:(form->bool)->bool) [250];
                                            assume (v:form->bool)
                                                   (l:form) [251];
                                            assume (atom:form->bool)
                                                   (l:form) [252];
                                            assume (clause:(form->bool)->bool)
                                                   (k:form->bool) [253];
                                            assume (Not:form->form)
                                                   (l:form) IN
                                                   (k:form->bool) [254];
                                            assume {(p:form) | (p:form) IN
                                                               (k:form->bool) /\
                                                               (negative:form->bool)
                                                               (p:form)} HAS_SIZE
                                                   (m:num) [255];
                                            assume ~(pholds:(form->bool)->form->bool)
                                                    (v:form->bool)
                                                    ((interp:(form->bool)->form)
                                                    (k:form->bool)) [256];
                                            assume (k:form->bool) IN
                                                   (N:(form->bool)->bool) [257];
                                            assume !(m':num).
                                                       (m':num) <
                                                       (m:num)
                                                       ==> ~(?(c:form->bool).
                                                                 (c:form->bool) IN
                                                                 (N:(form->bool)->bool) /\
                                                                 ~
                                                                 (pholds:(form->bool)->form->bool)
                                                                 (v:form->bool)
                                                                 (
                                                                 (interp:(form->bool)->form)
                                                                 (c:form->bool)) /\
                                                                 {
                                                                 (p:form) | 
                                                                 (p:form) IN
                                                                 (c:form->bool) /\
                                                                 (negative:form->bool)
                                                                 (p:form)} HAS_SIZE
                                                                 (m':num)) [258];
                                            assume (v:form->bool) HAS_SIZE
                                                   (n:num) [259];
                                            assume (v:form->bool) psatisfies
                                                   (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                   (interp:(form->bool)->form)
                                                   (P:(form->bool)->bool) [260];
                                            assume !(m:num) (v:form->bool).
                                                       (m:num) <
                                                       (n:num) /\
                                                       (v:form->bool) HAS_SIZE
                                                       (m:num)
                                                       ==> ~((v:form->bool) psatisfies
                                                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                             (interp:(form->bool)->form)
                                                             (P:(form->bool)->bool)) [261];
                                            assume ~(!(x:form->bool).
                                                         ((x:form->bool) IN
                                                          (N:(form->bool)->bool)) =
                                                         ((x:form->bool) IN
                                                          {})) [262];
                                            assume ~(!(x:form->bool).
                                                         ((x:form->bool) IN
                                                          (P:(form->bool)->bool)) =
                                                         ((x:form->bool) IN
                                                          {})) [263];
                                            assume !(x:form->bool).
                                                       ((x:form->bool) IN
                                                        (s:(form->bool)->bool) /\
                                                        ~(allpositive:(form->bool)->bool)
                                                         (x:form->bool)) =
                                                       ((x:form->bool) IN
                                                        (N:(form->bool)->bool)) [264];
                                            assume !(x:form->bool).
                                                       ((x:form->bool) IN
                                                        (s:(form->bool)->bool) /\
                                                        (allpositive:(form->bool)->bool)
                                                        (x:form->bool)) =
                                                       ((x:form->bool) IN
                                                        (P:(form->bool)->bool)) [265];
                                          qed
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250;
                                          (clause:(form->bool)->bool)
                                          (c:form->bool) [266]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,249;
                                          (clause:(form->bool)->bool)
                                          (c:form->bool)
                                          ==> (clause:(form->bool)->bool)
                                              ((c:form->bool) DELETE
                                               (l:form)) [267]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [clause; IN_DELETE; FINITE_DELETE]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248;
                                          (clause:(form->bool)->bool)
                                          (c:form->bool) /\
                                          ((clause:(form->bool)->bool)
                                           (c:form->bool)
                                           ==> (clause:(form->bool)->bool)
                                               ((c:form->bool) DELETE
                                                (l:form))) [268]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,266,267;
                                          (clause:(form->bool)->bool)
                                          (c:form->bool) /\
                                          (clause:(form->bool)->bool)
                                          ((c:form->bool) DELETE
                                           (l:form)) [269]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,268;
                                          (clause:(form->bool)->bool)
                                          ((c:form->bool) DELETE
                                           (l:form))
                                          ==> (clause:(form->bool)->bool)
                                              (c:form->bool)
                                          ==> ((l:form) IN
                                               (c:form->bool)
                                               ==> (?(p:form).
                                                      (p:form) IN
                                                      (c:form->bool) DELETE
                                                      (l:form) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (v:form->bool)
                                                      (p:form)))
                                          ==> (?(p:form).
                                                   (p:form) IN
                                                   (c:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(p:form).
                                                      if 
                                                     (p:form) =
                                                     (l:form)
                                                      then 
                                                     (F:bool)
                                                      else 
                                                     (v:form->bool)
                                                     (p:form))
                                                   (p:form)) [270]
                                          proof
                                            assume (clause:(form->bool)->bool)
                                                   ((c:form->bool) DELETE
                                                    (l:form)) [271];
                                            assume (clause:(form->bool)->bool)
                                                   (c:form->bool) [272];
                                            (l:form) IN (c:form->bool)
                                            ==> ((l:form) IN
                                                 (c:form->bool)
                                                 ==> (?(p:form).
                                                        (p:form) IN
                                                        (c:form->bool) DELETE
                                                        (l:form) /\
                                                        (pholds:(form->bool)->form->bool)
                                                        (v:form->bool)
                                                        (p:form)))
                                            ==> (?(p:form).
                                                     (p:form) IN
                                                     (c:form->bool) /\
                                                     (pholds:(form->bool)->form->bool)
                                                     (\(p:form).
                                                        if 
                                                       (p:form) =
                                                       (l:form)
                                                        then 
                                                       (F:bool)
                                                        else 
                                                       (v:form->bool)
                                                       (p:form))
                                                     (p:form)) [273]
                                            proof
                                              assume (l:form) IN
                                                     (c:form->bool) [274];
                                              !(q:form).
                                                  (q:form) IN
                                                  (c:form->bool) DELETE
                                                  (l:form) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (q:form)
                                                  ==> (q:form) IN
                                                      (c:form->bool) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                      (q:form) [275]
                                              proof
                                                let q be form;
                                                ~((q:form) = (l:form))
                                                ==> (q:form) IN
                                                    (c:form->bool)
                                                ==> (pholds:(form->bool)->form->bool)
                                                    (v:form->bool)
                                                    (q:form)
                                                ==> (pholds:(form->bool)->form->bool)
                                                    (\(p:form).
                                                         if (p:form) =
                                                            (l:form)
                                                         then 
                                                        (F:bool)
                                                         else 
                                                        (v:form->bool)
                                                        (p:form))
                                                    (q:form) [276]
                                                proof
                                                  assume ~((q:form) =
                                                           (l:form)) [277];
                                                  assume (q:form) IN
                                                         (c:form->bool) [278];
                                                  ~((q:form) =
                                                    (l:form))
                                                  ==> (q:form) IN
                                                      (c:form->bool)
                                                  ==> (l:form) IN
                                                      (c:form->bool)
                                                  ==> (clause:(form->bool)->bool)
                                                      ((c:form->bool) DELETE
                                                       (l:form))
                                                  ==> (clause:(form->bool)->bool)
                                                      (c:form->bool)
                                                  ==> (c:form->bool) IN
                                                      (P:(form->bool)->bool)
                                                  ==> (v:form->bool)
                                                      (l:form)
                                                  ==> (atom:form->bool)
                                                      (l:form)
                                                  ==> (clause:(form->bool)->bool)
                                                      (k:form->bool)
                                                  ==> (Not:form->form)
                                                      (l:form) IN
                                                      (k:form->bool)
                                                  ==> {(p:form) | 
                                                      (p:form) IN
                                                      (k:form->bool) /\
                                                      (negative:form->bool)
                                                      (p:form)} HAS_SIZE
                                                      (m:num)
                                                  ==> ~(pholds:(form->bool)->form->bool)
                                                       (v:form->bool)
                                                       ((interp:(form->bool)->form)
                                                       (k:form->bool))
                                                  ==> (k:form->bool) IN
                                                      (N:(form->bool)->bool)
                                                  ==> (!(m':num).
                                                           (m':num) <
                                                           (m:num)
                                                           ==> ~
                                                           (?(c:form->bool).
                                                              (c:form->bool) IN
                                                              (N:(form->bool)->bool) /\
                                                              ~
                                                              (pholds:(form->bool)->form->bool)
                                                              (v:form->bool)
                                                              (
                                                              (interp:(form->bool)->form)
                                                              (c:form->bool)) /\
                                                              {
                                                              (p:form) | 
                                                              (p:form) IN
                                                              (c:form->bool) /\
                                                              (negative:form->bool)
                                                              (p:form)} HAS_SIZE
                                                              (m':num)))
                                                  ==> (v:form->bool) HAS_SIZE
                                                      (n:num)
                                                  ==> (v:form->bool) psatisfies
                                                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                      (interp:(form->bool)->form)
                                                      (P:(form->bool)->bool)
                                                  ==> (!(m:num) 
                                                           (v:form->bool).
                                                           (m:num) <
                                                           (n:num) /\
                                                           (v:form->bool) HAS_SIZE
                                                           (m:num)
                                                           ==> ~
                                                           ((v:form->bool) psatisfies
                                                            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                            (interp:(form->bool)->form)
                                                            (P:(form->bool)->bool)))
                                                  ==> ~(!(x:form->bool).
                                                            ((x:form->bool) IN
                                                             (N:(form->bool)->bool)) =
                                                            ((x:form->bool) IN
                                                             {}))
                                                  ==> ~(!(x:form->bool).
                                                            ((x:form->bool) IN
                                                             (P:(form->bool)->bool)) =
                                                            ((x:form->bool) IN
                                                             {}))
                                                  ==> (!(x:form->bool).
                                                           ((x:form->bool) IN
                                                            (s:(form->bool)->bool) /\
                                                            ~(allpositive:(form->bool)->bool)
                                                             (x:form->bool)) =
                                                           ((x:form->bool) IN
                                                            (N:(form->bool)->bool)))
                                                  ==> (!(x:form->bool).
                                                           ((x:form->bool) IN
                                                            (s:(form->bool)->bool) /\
                                                            (allpositive:(form->bool)->bool)
                                                            (x:form->bool)) =
                                                           ((x:form->bool) IN
                                                            (P:(form->bool)->bool)))
                                                  ==> (atom:form->bool)
                                                      (q:form) [279]
                                                  proof
                                                    assume ~((q:form) =
                                                             (l:form)) [280];
                                                    assume (q:form) IN
                                                           (c:form->bool) [281];
                                                    assume (l:form) IN
                                                           (c:form->bool) [282];
                                                    assume (clause:(form->bool)->bool)
                                                           ((c:form->bool) DELETE
                                                            (l:form)) [283];
                                                    assume (clause:(form->bool)->bool)
                                                           (c:form->bool) [284];
                                                    assume (c:form->bool) IN
                                                           (P:(form->bool)->bool) [285];
                                                    assume (v:form->bool)
                                                           (l:form) [286];
                                                    assume (atom:form->bool)
                                                           (l:form) [287];
                                                    assume (clause:(form->bool)->bool)
                                                           (k:form->bool) [288];
                                                    assume (Not:form->form)
                                                           (l:form) IN
                                                           (k:form->bool) [289];
                                                    assume {(p:form) | (p:form) IN
                                                                       (k:form->bool) /\
                                                                       (negative:form->bool)
                                                                       (p:form)} HAS_SIZE
                                                           (m:num) [290];
                                                    assume ~(pholds:(form->bool)->form->bool)
                                                            (v:form->bool)
                                                            ((interp:(form->bool)->form)
                                                            (k:form->bool)) [291];
                                                    assume (k:form->bool) IN
                                                           (N:(form->bool)->bool) [292];
                                                    assume !(m':num).
                                                               (m':num) <
                                                               (m:num)
                                                               ==> ~(?(c:form->bool).
                                                                       (c:form->bool) IN
                                                                       (N:(form->bool)->bool) /\
                                                                       ~
                                                                       (pholds:(form->bool)->form->bool)
                                                                       (v:form->bool)
                                                                       (
                                                                       (interp:(form->bool)->form)
                                                                       (c:form->bool)) /\
                                                                       {
                                                                       (p:form) | 
                                                                       (p:form) IN
                                                                       (c:form->bool) /\
                                                                       (negative:form->bool)
                                                                       (p:form)} HAS_SIZE
                                                                       (m':num)) [293];
                                                    assume (v:form->bool) HAS_SIZE
                                                           (n:num) [294];
                                                    assume (v:form->bool) psatisfies
                                                           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                           (interp:(form->bool)->form)
                                                           (P:(form->bool)->bool) [295];
                                                    assume !(m:num) (v:form->bool).
                                                               (m:num) <
                                                               (n:num) /\
                                                               (v:form->bool) HAS_SIZE
                                                               (m:num)
                                                               ==> ~((v:form->bool) psatisfies
                                                                     (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                                     (interp:(form->bool)->form)
                                                                     (P:(form->bool)->bool)) [296];
                                                    assume ~(!(x:form->bool).
                                                                 ((x:form->bool) IN
                                                                  (N:(form->bool)->bool)) =
                                                                 ((x:form->bool) IN
                                                                  {})) [297];
                                                    assume ~(!(x:form->bool).
                                                                 ((x:form->bool) IN
                                                                  (P:(form->bool)->bool)) =
                                                                 ((x:form->bool) IN
                                                                  {})) [298];
                                                    assume !(x:form->bool).
                                                               ((x:form->bool) IN
                                                                (s:(form->bool)->bool) /\
                                                                ~(allpositive:(form->bool)->bool)
                                                                 (x:form->bool)) =
                                                               ((x:form->bool) IN
                                                                (N:(form->bool)->bool)) [299];
                                                    assume !(x:form->bool).
                                                               ((x:form->bool) IN
                                                                (s:(form->bool)->bool) /\
                                                                (allpositive:(form->bool)->bool)
                                                                (x:form->bool)) =
                                                               ((x:form->bool) IN
                                                                (P:(form->bool)->bool)) [300];
                                                  qed
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [POSITIVE_LITERAL_ATOM; allpositive; clause]),6,5,4,3,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,285,284,283,282,281,280;
                                                  (atom:form->bool)
                                                  (q:form) [301]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,278,277,279;
                                                  (atom:form->bool)
                                                  (q:form)
                                                  ==> (v:form->bool)
                                                      (q:form)
                                                  ==> (if (q:form) =
                                                          (l:form)
                                                       then (F:bool)
                                                       else (T:bool)) [302]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,278,277;
                                                  (atom:form->bool)
                                                  (q:form)
                                                  ==> (pholds:(form->bool)->form->bool)
                                                      (v:form->bool)
                                                      (q:form)
                                                  ==> (pholds:(form->bool)->form->bool)
                                                      (\(p:form).
                                                           if (p:form) =
                                                              (l:form)
                                                           then 
                                                          (F:bool)
                                                           else 
                                                          (v:form->bool)
                                                          (p:form))
                                                      (q:form) [303]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [PHOLDS_ATOM]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,278,277,302;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "atom q") MP_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,278,277,301,303;
                                                ((q:form) IN
                                                 (c:form->bool) /\
                                                 ~((q:form) = (l:form))) /\
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (q:form)
                                                ==> (pholds:(form->bool)->form->bool)
                                                    (\(p:form).
                                                         if (p:form) =
                                                            (l:form)
                                                         then 
                                                        (F:bool)
                                                         else 
                                                        (v:form->bool)
                                                        (p:form))
                                                    (q:form) [304]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,276;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [IN_DELETE]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,304;
                                              !(p:form).
                                                  (p:form) IN
                                                  (c:form->bool) DELETE
                                                  (l:form) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (p:form)
                                                  ==> (p:form) IN
                                                      (c:form->bool) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                      (p:form) [305]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,275;
                                              (?(p:form).
                                                   (p:form) IN
                                                   (c:form->bool) DELETE
                                                   (l:form) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (v:form->bool)
                                                   (p:form))
                                              ==> (?(p:form).
                                                       (p:form) IN
                                                       (c:form->bool) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                       (p:form)) [306]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,305;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,274,306;
                                            ~((l:form) IN
                                              (c:form->bool))
                                            ==> ((l:form) IN
                                                 (c:form->bool)
                                                 ==> (?(p:form).
                                                        (p:form) IN
                                                        (c:form->bool) DELETE
                                                        (l:form) /\
                                                        (pholds:(form->bool)->form->bool)
                                                        (v:form->bool)
                                                        (p:form)))
                                            ==> (?(p:form).
                                                     (p:form) IN
                                                     (c:form->bool) /\
                                                     (pholds:(form->bool)->form->bool)
                                                     (\(p:form).
                                                        if 
                                                       (p:form) =
                                                       (l:form)
                                                        then 
                                                       (F:bool)
                                                        else 
                                                       (v:form->bool)
                                                       (p:form))
                                                     (p:form)) [307]
                                            proof
                                              assume ~((l:form) IN
                                                       (c:form->bool)) [308];
                                              !(q:form).
                                                  (q:form) IN
                                                  (c:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (q:form)
                                                  ==> (q:form) IN
                                                      (c:form->bool) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                      (q:form) [309]
                                              proof
                                                let q be form;
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (q:form)
                                                ==> (q:form) IN
                                                    (c:form->bool)
                                                ==> (q:form) IN
                                                    (c:form->bool) /\
                                                    (pholds:(form->bool)->form->bool)
                                                    (\(p:form).
                                                         if (p:form) =
                                                            (l:form)
                                                         then 
                                                        (F:bool)
                                                         else 
                                                        (v:form->bool)
                                                        (p:form))
                                                    (q:form) [310]
                                                proof
                                                  assume (pholds:(form->bool)->form->bool)
                                                         (v:form->bool)
                                                         (q:form) [311];
                                                  assume (q:form) IN
                                                         (c:form->bool) [312];
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (q:form)
                                                  ==> (q:form) IN
                                                      (c:form->bool)
                                                  ==> ~((l:form) IN
                                                        (c:form->bool))
                                                  ==> (clause:(form->bool)->bool)
                                                      ((c:form->bool) DELETE
                                                       (l:form))
                                                  ==> (clause:(form->bool)->bool)
                                                      (c:form->bool)
                                                  ==> (c:form->bool) IN
                                                      (P:(form->bool)->bool)
                                                  ==> (v:form->bool)
                                                      (l:form)
                                                  ==> (atom:form->bool)
                                                      (l:form)
                                                  ==> (clause:(form->bool)->bool)
                                                      (k:form->bool)
                                                  ==> (Not:form->form)
                                                      (l:form) IN
                                                      (k:form->bool)
                                                  ==> {(p:form) | 
                                                      (p:form) IN
                                                      (k:form->bool) /\
                                                      (negative:form->bool)
                                                      (p:form)} HAS_SIZE
                                                      (m:num)
                                                  ==> ~(pholds:(form->bool)->form->bool)
                                                       (v:form->bool)
                                                       ((interp:(form->bool)->form)
                                                       (k:form->bool))
                                                  ==> (k:form->bool) IN
                                                      (N:(form->bool)->bool)
                                                  ==> (!(m':num).
                                                           (m':num) <
                                                           (m:num)
                                                           ==> ~
                                                           (?(c:form->bool).
                                                              (c:form->bool) IN
                                                              (N:(form->bool)->bool) /\
                                                              ~
                                                              (pholds:(form->bool)->form->bool)
                                                              (v:form->bool)
                                                              (
                                                              (interp:(form->bool)->form)
                                                              (c:form->bool)) /\
                                                              {
                                                              (p:form) | 
                                                              (p:form) IN
                                                              (c:form->bool) /\
                                                              (negative:form->bool)
                                                              (p:form)} HAS_SIZE
                                                              (m':num)))
                                                  ==> (v:form->bool) HAS_SIZE
                                                      (n:num)
                                                  ==> (!(m:num) 
                                                           (v:form->bool).
                                                           (m:num) <
                                                           (n:num) /\
                                                           (v:form->bool) HAS_SIZE
                                                           (m:num)
                                                           ==> ~
                                                           ((v:form->bool) psatisfies
                                                            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                            (interp:(form->bool)->form)
                                                            (P:(form->bool)->bool)))
                                                  ==> ~(!(x:form->bool).
                                                            ((x:form->bool) IN
                                                             (N:(form->bool)->bool)) =
                                                            ((x:form->bool) IN
                                                             {}))
                                                  ==> ~(!(x:form->bool).
                                                            ((x:form->bool) IN
                                                             (P:(form->bool)->bool)) =
                                                            ((x:form->bool) IN
                                                             {}))
                                                  ==> (!(x:form->bool).
                                                           ((x:form->bool) IN
                                                            (s:(form->bool)->bool) /\
                                                            ~(allpositive:(form->bool)->bool)
                                                             (x:form->bool)) =
                                                           ((x:form->bool) IN
                                                            (N:(form->bool)->bool)))
                                                  ==> (!(x:form->bool).
                                                           ((x:form->bool) IN
                                                            (s:(form->bool)->bool) /\
                                                            (allpositive:(form->bool)->bool)
                                                            (x:form->bool)) =
                                                           ((x:form->bool) IN
                                                            (P:(form->bool)->bool)))
                                                  ==> (atom:form->bool)
                                                      (q:form) [313]
                                                  proof
                                                    assume (pholds:(form->bool)->form->bool)
                                                           (v:form->bool)
                                                           (q:form) [314];
                                                    assume (q:form) IN
                                                           (c:form->bool) [315];
                                                    assume ~((l:form) IN
                                                             (c:form->bool)) [316];
                                                    assume (clause:(form->bool)->bool)
                                                           ((c:form->bool) DELETE
                                                            (l:form)) [317];
                                                    assume (clause:(form->bool)->bool)
                                                           (c:form->bool) [318];
                                                    assume (c:form->bool) IN
                                                           (P:(form->bool)->bool) [319];
                                                    assume (v:form->bool)
                                                           (l:form) [320];
                                                    assume (atom:form->bool)
                                                           (l:form) [321];
                                                    assume (clause:(form->bool)->bool)
                                                           (k:form->bool) [322];
                                                    assume (Not:form->form)
                                                           (l:form) IN
                                                           (k:form->bool) [323];
                                                    assume {(p:form) | (p:form) IN
                                                                       (k:form->bool) /\
                                                                       (negative:form->bool)
                                                                       (p:form)} HAS_SIZE
                                                           (m:num) [324];
                                                    assume ~(pholds:(form->bool)->form->bool)
                                                            (v:form->bool)
                                                            ((interp:(form->bool)->form)
                                                            (k:form->bool)) [325];
                                                    assume (k:form->bool) IN
                                                           (N:(form->bool)->bool) [326];
                                                    assume !(m':num).
                                                               (m':num) <
                                                               (m:num)
                                                               ==> ~(?(c:form->bool).
                                                                       (c:form->bool) IN
                                                                       (N:(form->bool)->bool) /\
                                                                       ~
                                                                       (pholds:(form->bool)->form->bool)
                                                                       (v:form->bool)
                                                                       (
                                                                       (interp:(form->bool)->form)
                                                                       (c:form->bool)) /\
                                                                       {
                                                                       (p:form) | 
                                                                       (p:form) IN
                                                                       (c:form->bool) /\
                                                                       (negative:form->bool)
                                                                       (p:form)} HAS_SIZE
                                                                       (m':num)) [327];
                                                    assume (v:form->bool) HAS_SIZE
                                                           (n:num) [328];
                                                    assume !(m:num) (v:form->bool).
                                                               (m:num) <
                                                               (n:num) /\
                                                               (v:form->bool) HAS_SIZE
                                                               (m:num)
                                                               ==> ~((v:form->bool) psatisfies
                                                                     (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                                     (interp:(form->bool)->form)
                                                                     (P:(form->bool)->bool)) [329];
                                                    assume ~(!(x:form->bool).
                                                                 ((x:form->bool) IN
                                                                  (N:(form->bool)->bool)) =
                                                                 ((x:form->bool) IN
                                                                  {})) [330];
                                                    assume ~(!(x:form->bool).
                                                                 ((x:form->bool) IN
                                                                  (P:(form->bool)->bool)) =
                                                                 ((x:form->bool) IN
                                                                  {})) [331];
                                                    assume !(x:form->bool).
                                                               ((x:form->bool) IN
                                                                (s:(form->bool)->bool) /\
                                                                ~(allpositive:(form->bool)->bool)
                                                                 (x:form->bool)) =
                                                               ((x:form->bool) IN
                                                                (N:(form->bool)->bool)) [332];
                                                    assume !(x:form->bool).
                                                               ((x:form->bool) IN
                                                                (s:(form->bool)->bool) /\
                                                                (allpositive:(form->bool)->bool)
                                                                (x:form->bool)) =
                                                               ((x:form->bool) IN
                                                                (P:(form->bool)->bool)) [333];
                                                  qed
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [POSITIVE_LITERAL_ATOM; allpositive; clause]),6,5,4,3,333,332,331,330,329,328,327,326,325,324,323,322,321,320,319,318,317,316,315,314;
                                                  (atom:form->bool)
                                                  (q:form) [334]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,312,311,313;
                                                  (q:form) = (l:form)
                                                  ==> (atom:form->bool)
                                                      (q:form)
                                                  ==> (F:bool) [335]
                                                  proof
                                                    assume (q:form) =
                                                           (l:form) [336];
                                                    (F:bool) [337]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PHOLDS_ATOM]),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,312,311,336;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,312,311,336,337;
                                                  ~((q:form) =
                                                    (l:form))
                                                  ==> (atom:form->bool)
                                                      (q:form)
                                                  ==> (v:form->bool)
                                                      (q:form) [338]
                                                  proof
                                                    assume ~((q:form) =
                                                             (l:form)) [339];
                                                    (atom:form->bool)
                                                    (q:form)
                                                    ==> (v:form->bool)
                                                        (q:form) [340]
                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PHOLDS_ATOM]),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,312,311,339;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,312,311,339,340;
                                                  (atom:form->bool)
                                                  (q:form)
                                                  ==> (if (q:form) =
                                                          (l:form)
                                                       then (F:bool)
                                                       else (v:form->bool)
                                                            (q:form)) [341]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,312,311,335,338;
                                                  (atom:form->bool)
                                                  (q:form)
                                                  ==> (q:form) IN
                                                      (c:form->bool) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (\(p:form).
                                                           if (p:form) =
                                                              (l:form)
                                                           then 
                                                          (F:bool)
                                                           else 
                                                          (v:form->bool)
                                                          (p:form))
                                                      (q:form) [342]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_ATOM]),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,312,311,341;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "atom q") MP_TAC),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,312,311,334,342;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,310;
                                              !(p:form).
                                                  (p:form) IN
                                                  (c:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (p:form)
                                                  ==> (p:form) IN
                                                      (c:form->bool) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                      (p:form) [343]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,309;
                                              (?(p:form).
                                                   (p:form) IN
                                                   (c:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (v:form->bool)
                                                   (p:form))
                                              ==> (?(p:form).
                                                       (p:form) IN
                                                       (c:form->bool) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                       (p:form)) [344]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,343;
                                              (pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              (c:form->bool))
                                              ==> (?(p:form).
                                                       (p:form) IN
                                                       (c:form->bool) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                       (p:form)) [345]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP; CLAUSE_FINITE]),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,344;
                                              ((interp:(form->bool)->form)
                                               (c:form->bool) =
                                               (interp:(form->bool)->form)
                                               (c:form->bool) /\
                                               (c:form->bool) IN
                                               (P:(form->bool)->bool)
                                               ==> (pholds:(form->bool)->form->bool)
                                                   (v:form->bool)
                                                   ((interp:(form->bool)->form)
                                                   (c:form->bool)))
                                              ==> (?(p:form).
                                                       (p:form) IN
                                                       (c:form->bool) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                       (p:form)) [346]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,345;
                                              (!(x:form->bool).
                                                   (interp:(form->bool)->form)
                                                   (c:form->bool) =
                                                   (interp:(form->bool)->form)
                                                   (x:form->bool) /\
                                                   (x:form->bool) IN
                                                   (P:(form->bool)->bool)
                                                   ==> (pholds:(form->bool)->form->bool)
                                                       (v:form->bool)
                                                       ((interp:(form->bool)->form)
                                                       (c:form->bool)))
                                              ==> (?(p:form).
                                                       (p:form) IN
                                                       (c:form->bool) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                       (p:form)) [347]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "c:form->bool")))),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,346;
                                              ((interp:(form->bool)->form)
                                               (c:form->bool) IN
                                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                               (interp:(form->bool)->form)
                                               (P:(form->bool)->bool)
                                               ==> (pholds:(form->bool)->form->bool)
                                                   (v:form->bool)
                                                   ((interp:(form->bool)->form)
                                                   (c:form->bool)))
                                              ==> (?(p:form).
                                                       (p:form) IN
                                                       (c:form->bool) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                       (p:form)) [348]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM]),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,347;
                                              (!(p:form).
                                                   (p:form) IN
                                                   (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                   (interp:(form->bool)->form)
                                                   (P:(form->bool)->bool)
                                                   ==> (pholds:(form->bool)->form->bool)
                                                       (v:form->bool)
                                                       (p:form))
                                              ==> (?(p:form).
                                                       (p:form) IN
                                                       (c:form->bool) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                       (p:form)) [349]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "interp c")))),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,348;
                                              (v:form->bool) psatisfies
                                              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                              (interp:(form->bool)->form)
                                              (P:(form->bool)->bool)
                                              ==> (?(p:form).
                                                       (p:form) IN
                                                       (c:form->bool) /\
                                                       (pholds:(form->bool)->form->bool)
                                                       (\(p:form).
                                                          if 
                                                         (p:form) =
                                                         (l:form)
                                                          then 
                                                         (F:bool)
                                                          else 
                                                         (v:form->bool)
                                                         (p:form))
                                                       (p:form)) [350]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfies]),6,5,4,3,8,10,21,37,115,117,161,165,164,163,170,186,191,200,248,272,271,308,349;
                                              ?(p:form).
                                                  (p:form) IN
                                                  (c:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (\(p:form).
                                                       if (p:form) =
                                                          (l:form)
                                                       then 
                                                      (F:bool)
                                                       else 
                                                      (v:form->bool)
                                                      (p:form))
                                                  (p:form) [351]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "v psatisfies IMAGE interp P")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,308,350;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,308,351;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "l:form IN c")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,272,271,273,307;
                                          (clause:(form->bool)->bool)
                                          (c:form->bool) /\
                                          (clause:(form->bool)->bool)
                                          ((c:form->bool) DELETE
                                           (l:form))
                                          ==> ((l:form) IN
                                               (c:form->bool)
                                               ==> (?(p:form).
                                                      (p:form) IN
                                                      (c:form->bool) DELETE
                                                      (l:form) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (v:form->bool)
                                                      (p:form)))
                                          ==> (?(p:form).
                                                   (p:form) IN
                                                   (c:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(p:form).
                                                      if 
                                                     (p:form) =
                                                     (l:form)
                                                      then 
                                                     (F:bool)
                                                      else 
                                                     (v:form->bool)
                                                     (p:form))
                                                   (p:form)) [352]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,270;
                                          ((FINITE:(form->bool)->bool)
                                           (c:form->bool) /\
                                           (!(p:form).
                                                (p:form) IN
                                                (c:form->bool)
                                                ==> (literal:form->bool)
                                                    (p:form))) /\
                                          (FINITE:(form->bool)->bool)
                                          ((c:form->bool) DELETE
                                           (l:form)) /\
                                          (!(p:form).
                                               (p:form) IN
                                               (c:form->bool) DELETE
                                               (l:form)
                                               ==> (literal:form->bool)
                                                   (p:form))
                                          ==> ((l:form) IN
                                               (c:form->bool)
                                               ==> (?(p:form).
                                                      (p:form) IN
                                                      (c:form->bool) DELETE
                                                      (l:form) /\
                                                      (pholds:(form->bool)->form->bool)
                                                      (v:form->bool)
                                                      (p:form)))
                                          ==> (?(p:form).
                                                   (p:form) IN
                                                   (c:form->bool) /\
                                                   (pholds:(form->bool)->form->bool)
                                                   (\(p:form).
                                                      if 
                                                     (p:form) =
                                                     (l:form)
                                                      then 
                                                     (F:bool)
                                                      else 
                                                     (v:form->bool)
                                                     (p:form))
                                                   (p:form)) [353]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM clause]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,352;
                                          (clause:(form->bool)->bool)
                                          (c:form->bool) /\
                                          (clause:(form->bool)->bool)
                                          ((c:form->bool) DELETE
                                           (l:form))
                                          ==> ((l:form) IN
                                               (c:form->bool)
                                               ==> (pholds:(form->bool)->form->bool)
                                                   (v:form->bool)
                                                   ((interp:(form->bool)->form)
                                                   ((c:form->bool) DELETE
                                                    (l:form))))
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(p:form).
                                                   if (p:form) =
                                                      (l:form)
                                                   then 
                                                  (F:bool)
                                                   else 
                                                  (v:form->bool)
                                                  (p:form))
                                              ((interp:(form->bool)->form)
                                              (c:form->bool)) [354]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [clause; PHOLDS_INTERP]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,353;
                                          ((l:form) IN (c:form->bool)
                                           ==> (pholds:(form->bool)->form->bool)
                                               (v:form->bool)
                                               ((interp:(form->bool)->form)
                                               ((c:form->bool) DELETE
                                                (l:form))))
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(p:form).
                                                   if (p:form) =
                                                      (l:form)
                                                   then 
                                                  (F:bool)
                                                   else 
                                                  (v:form->bool)
                                                  (p:form))
                                              ((interp:(form->bool)->form)
                                              (c:form->bool)) [355]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause c /\\ clause(c DELETE l)") MP_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,269,354;
                                          ((c:form->bool) IN
                                           (P:(form->bool)->bool) /\
                                           (l:form) IN (c:form->bool)
                                           ==> (pholds:(form->bool)->form->bool)
                                               (v:form->bool)
                                               ((interp:(form->bool)->form)
                                               ((c:form->bool) DELETE
                                                (l:form))))
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(p:form).
                                                   if (p:form) =
                                                      (l:form)
                                                   then 
                                                  (F:bool)
                                                   else 
                                                  (v:form->bool)
                                                  (p:form))
                                              ((interp:(form->bool)->form)
                                              (c:form->bool)) [356]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,248,355;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "c:form->bool")))),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,244,248,356;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC CONJUNCT2)),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,244,247;
                                      !(x:form->bool).
                                          (p:form) =
                                          (interp:(form->bool)->form)
                                          (x:form->bool) /\
                                          (x:form->bool) IN
                                          (P:(form->bool)->bool)
                                          ==> (pholds:(form->bool)->form->bool)
                                              (\(p:form).
                                                  if 
                                                 (p:form) =
                                                 (l:form)
                                                  then 
                                                 (F:bool)
                                                  else 
                                                 (v:form->bool)
                                                 (p:form))
                                              ((interp:(form->bool)->form)
                                              (x:form->bool)) [357]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "c:form->bool")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,244,246;
                                      (?(x:form->bool).
                                           (p:form) =
                                           (interp:(form->bool)->form)
                                           (x:form->bool) /\
                                           (x:form->bool) IN
                                           (P:(form->bool)->bool))
                                      ==> (pholds:(form->bool)->form->bool)
                                          (\(p:form).
                                               if (p:form) = (l:form)
                                               then 
                                              (F:bool)
                                               else 
                                              (v:form->bool)
                                              (p:form))
                                          (p:form) [358]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,244,357;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,244,358;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfies]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,244,245;
                                  (!(j:form->bool).
                                       ~((j:form->bool) IN
                                         (P:(form->bool)->bool) /\
                                         (l:form) IN (j:form->bool) /\
                                         ~(pholds:(form->bool)->form->bool)
                                          (v:form->bool)
                                          ((interp:(form->bool)->form)
                                          ((j:form->bool) DELETE
                                           (l:form)))))
                                  ==> (\(p:form).
                                           if (p:form) = (l:form)
                                           then 
                                          (F:bool)
                                           else 
                                          (v:form->bool) (p:form)) psatisfies
                                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                      (interp:(form->bool)->form)
                                      (P:(form->bool)->bool) [359]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b /\\ ~c) <=> a /\\ b ==> c")]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,243;
                                  ~(?(j:form->bool).
                                        (j:form->bool) IN
                                        (P:(form->bool)->bool) /\
                                        (l:form) IN (j:form->bool) /\
                                        ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         ((j:form->bool) DELETE
                                          (l:form))))
                                  ==> (\(p:form).
                                           if (p:form) = (l:form)
                                           then 
                                          (F:bool)
                                           else 
                                          (v:form->bool) (p:form)) psatisfies
                                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                      (interp:(form->bool)->form)
                                      (P:(form->bool)->bool) [360]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,359;
                                  ~((\(p:form).
                                         if (p:form) = (l:form)
                                         then (F:bool)
                                         else (v:form->bool) (p:form)) psatisfies
                                    (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                    (P:(form->bool)->bool))
                                  ==> (?(j:form->bool).
                                           (j:form->bool) IN
                                           (P:(form->bool)->bool) /\
                                           (l:form) IN (j:form->bool) /\
                                           ~(pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            ((interp:(form->bool)->form)
                                            ((j:form->bool) DELETE
                                             (l:form)))) [361]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "~a ==> b <=> ~b ==> a")]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,360;
                                  ((n:num) - 1 < (n:num) /\
                                   (\(p:form).
                                        if (p:form) = (l:form)
                                        then (F:bool)
                                        else (v:form->bool) (p:form)) HAS_SIZE
                                   (n:num) - 1
                                   ==> ~((\(p:form).
                                              if 
                                             (p:form) = (l:form)
                                              then 
                                             (F:bool)
                                              else 
                                             (v:form->bool)
                                             (p:form)) psatisfies
                                         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                         (interp:(form->bool)->form)
                                         (P:(form->bool)->bool)))
                                  ==> (?(j:form->bool).
                                           (j:form->bool) IN
                                           (P:(form->bool)->bool) /\
                                           (l:form) IN (j:form->bool) /\
                                           ~(pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            ((interp:(form->bool)->form)
                                            ((j:form->bool) DELETE
                                             (l:form)))) [362]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,242,361;
                                  ?(j:form->bool).
                                      (j:form->bool) IN
                                      (P:(form->bool)->bool) /\
                                      (l:form) IN (j:form->bool) /\
                                      ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       ((j:form->bool) DELETE (l:form))) [363]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "n - 1";
        parse_term "\\p:form. if p = l then F else v(p)"]))),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,362;
                                  !(j:form->bool).
                                      ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       ((j:form->bool) DELETE (l:form)))
                                      ==> (l:form) IN (j:form->bool)
                                      ==> (j:form->bool) IN
                                          (P:(form->bool)->bool)
                                      ==> (?(c1:form->bool) 
                                              (c2:form->bool) 
                                              (p:form).
                                              (c1:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              (c2:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              ((!(p:form).
                                              (p:form) IN
                                              (c1:form->bool)
                                              ==> ~
                                              (?(q:form).
                                              (p:form) =
                                              (Not:form->form) (q:form))) \/
                                              (!(p:form).
                                              (p:form) IN
                                              (c2:form->bool)
                                              ==> ~
                                              (?(q:form).
                                              (p:form) =
                                              (Not:form->form) (q:form)))) /\
                                              (p:form) IN
                                              (c1:form->bool) /\
                                              (~~ :form->form) (p:form) IN
                                              (c2:form->bool) /\
                                              ~
                                              ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (p:form)
                                              (c1:form->bool)
                                              (c2:form->bool) IN
                                              (s:(form->bool)->bool))) [364]
                                  proof
                                    let j be form->bool;
                                    assume ~(pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            ((interp:(form->bool)->form)
                                            ((j:form->bool) DELETE
                                             (l:form))) [365];
                                    assume (l:form) IN (j:form->bool) [366];
                                    assume (j:form->bool) IN
                                           (P:(form->bool)->bool) [367];
                                    ~(pholds:(form->bool)->form->bool)
                                     (v:form->bool)
                                     ((interp:(form->bool)->form)
                                     ((j:form->bool) DELETE (l:form)))
                                    ==> (l:form) IN (j:form->bool)
                                    ==> (j:form->bool) IN
                                        (P:(form->bool)->bool)
                                    ==> (v:form->bool) (l:form)
                                    ==> (atom:form->bool) (l:form)
                                    ==> (clause:(form->bool)->bool)
                                        (k:form->bool)
                                    ==> (Not:form->form) (l:form) IN
                                        (k:form->bool)
                                    ==> {(p:form) | 
                                        (p:form) IN (k:form->bool) /\
                                        (negative:form->bool) (p:form)} HAS_SIZE
                                        (m:num)
                                    ==> ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         (k:form->bool))
                                    ==> (k:form->bool) IN
                                        (N:(form->bool)->bool)
                                    ==> (!(m':num).
                                             (m':num) < (m:num)
                                             ==> ~
                                             (?(c:form->bool).
                                                (c:form->bool) IN
                                                (N:(form->bool)->bool) /\
                                                ~
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (
                                                (interp:(form->bool)->form)
                                                (c:form->bool)) /\
                                                {
                                                (p:form) | 
                                                (p:form) IN
                                                (c:form->bool) /\
                                                (negative:form->bool)
                                                (p:form)} HAS_SIZE
                                                (m':num)))
                                    ==> (v:form->bool) HAS_SIZE (n:num)
                                    ==> (v:form->bool) psatisfies
                                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                        (P:(form->bool)->bool)
                                    ==> (!(m:num) 
                                             (v:form->bool).
                                             (m:num) < (n:num) /\
                                             (v:form->bool) HAS_SIZE
                                             (m:num)
                                             ==> ~
                                             ((v:form->bool) psatisfies
                                              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                              (interp:(form->bool)->form)
                                              (P:(form->bool)->bool)))
                                    ==> ~(!(x:form->bool).
                                              ((x:form->bool) IN
                                               (N:(form->bool)->bool)) =
                                              ((x:form->bool) IN {}))
                                    ==> ~(!(x:form->bool).
                                              ((x:form->bool) IN
                                               (P:(form->bool)->bool)) =
                                              ((x:form->bool) IN {}))
                                    ==> (!(x:form->bool).
                                             ((x:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              ~(allpositive:(form->bool)->bool)
                                               (x:form->bool)) =
                                             ((x:form->bool) IN
                                              (N:(form->bool)->bool)))
                                    ==> (!(x:form->bool).
                                             ((x:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              (allpositive:(form->bool)->bool)
                                              (x:form->bool)) =
                                             ((x:form->bool) IN
                                              (P:(form->bool)->bool)))
                                    ==> (j:form->bool) IN
                                        (s:(form->bool)->bool) [368]
                                    proof
                                      assume ~(pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              ((j:form->bool) DELETE
                                               (l:form))) [369];
                                      assume (l:form) IN (j:form->bool) [370];
                                      assume (j:form->bool) IN
                                             (P:(form->bool)->bool) [371];
                                      assume (v:form->bool) (l:form) [372];
                                      assume (atom:form->bool) (l:form) [373];
                                      assume (clause:(form->bool)->bool)
                                             (k:form->bool) [374];
                                      assume (Not:form->form) (l:form) IN
                                             (k:form->bool) [375];
                                      assume {(p:form) | (p:form) IN
                                                         (k:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                             (m:num) [376];
                                      assume ~(pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              (k:form->bool)) [377];
                                      assume (k:form->bool) IN
                                             (N:(form->bool)->bool) [378];
                                      assume !(m':num).
                                                 (m':num) < (m:num)
                                                 ==> ~(?(c:form->bool).
                                                         (c:form->bool) IN
                                                         (N:(form->bool)->bool) /\
                                                         ~
                                                         (pholds:(form->bool)->form->bool)
                                                         (v:form->bool)
                                                         (
                                                         (interp:(form->bool)->form)
                                                         (c:form->bool)) /\
                                                         {
                                                         (p:form) | 
                                                         (p:form) IN
                                                         (c:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                                         (m':num)) [379];
                                      assume (v:form->bool) HAS_SIZE
                                             (n:num) [380];
                                      assume (v:form->bool) psatisfies
                                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                             (interp:(form->bool)->form)
                                             (P:(form->bool)->bool) [381];
                                      assume !(m:num) (v:form->bool).
                                                 (m:num) < (n:num) /\
                                                 (v:form->bool) HAS_SIZE
                                                 (m:num)
                                                 ==> ~((v:form->bool) psatisfies
                                                       (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                       (interp:(form->bool)->form)
                                                       (P:(form->bool)->bool)) [382];
                                      assume ~(!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (N:(form->bool)->bool)) =
                                                   ((x:form->bool) IN
                                                    {})) [383];
                                      assume ~(!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (P:(form->bool)->bool)) =
                                                   ((x:form->bool) IN
                                                    {})) [384];
                                      assume !(x:form->bool).
                                                 ((x:form->bool) IN
                                                  (s:(form->bool)->bool) /\
                                                  ~(allpositive:(form->bool)->bool)
                                                   (x:form->bool)) =
                                                 ((x:form->bool) IN
                                                  (N:(form->bool)->bool)) [385];
                                      assume !(x:form->bool).
                                                 ((x:form->bool) IN
                                                  (s:(form->bool)->bool) /\
                                                  (allpositive:(form->bool)->bool)
                                                  (x:form->bool)) =
                                                 ((x:form->bool) IN
                                                  (P:(form->bool)->bool)) [386];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [allpositive]),6,5,4,3,386,385,384,383,382,381,380,379,378,377,376,375,374,373,372,371,370,369;
                                    (j:form->bool) IN
                                    (s:(form->bool)->bool) [387]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,368;
                                    ~(pholds:(form->bool)->form->bool)
                                     (v:form->bool)
                                     ((interp:(form->bool)->form)
                                     ((j:form->bool) DELETE (l:form)))
                                    ==> (l:form) IN (j:form->bool)
                                    ==> (j:form->bool) IN
                                        (P:(form->bool)->bool)
                                    ==> (v:form->bool) (l:form)
                                    ==> (atom:form->bool) (l:form)
                                    ==> (clause:(form->bool)->bool)
                                        (k:form->bool)
                                    ==> (Not:form->form) (l:form) IN
                                        (k:form->bool)
                                    ==> {(p:form) | 
                                        (p:form) IN (k:form->bool) /\
                                        (negative:form->bool) (p:form)} HAS_SIZE
                                        (m:num)
                                    ==> ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         (k:form->bool))
                                    ==> (k:form->bool) IN
                                        (N:(form->bool)->bool)
                                    ==> (!(m':num).
                                             (m':num) < (m:num)
                                             ==> ~
                                             (?(c:form->bool).
                                                (c:form->bool) IN
                                                (N:(form->bool)->bool) /\
                                                ~
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (
                                                (interp:(form->bool)->form)
                                                (c:form->bool)) /\
                                                {
                                                (p:form) | 
                                                (p:form) IN
                                                (c:form->bool) /\
                                                (negative:form->bool)
                                                (p:form)} HAS_SIZE
                                                (m':num)))
                                    ==> (v:form->bool) HAS_SIZE (n:num)
                                    ==> (v:form->bool) psatisfies
                                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                        (P:(form->bool)->bool)
                                    ==> (!(m:num) 
                                             (v:form->bool).
                                             (m:num) < (n:num) /\
                                             (v:form->bool) HAS_SIZE
                                             (m:num)
                                             ==> ~
                                             ((v:form->bool) psatisfies
                                              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                              (interp:(form->bool)->form)
                                              (P:(form->bool)->bool)))
                                    ==> ~(!(x:form->bool).
                                              ((x:form->bool) IN
                                               (N:(form->bool)->bool)) =
                                              ((x:form->bool) IN {}))
                                    ==> ~(!(x:form->bool).
                                              ((x:form->bool) IN
                                               (P:(form->bool)->bool)) =
                                              ((x:form->bool) IN {}))
                                    ==> (!(x:form->bool).
                                             ((x:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              ~(allpositive:(form->bool)->bool)
                                               (x:form->bool)) =
                                             ((x:form->bool) IN
                                              (N:(form->bool)->bool)))
                                    ==> (!(x:form->bool).
                                             ((x:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              (allpositive:(form->bool)->bool)
                                              (x:form->bool)) =
                                             ((x:form->bool) IN
                                              (P:(form->bool)->bool)))
                                    ==> (k:form->bool) IN
                                        (s:(form->bool)->bool) [388]
                                    proof
                                      assume ~(pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              ((j:form->bool) DELETE
                                               (l:form))) [389];
                                      assume (l:form) IN (j:form->bool) [390];
                                      assume (j:form->bool) IN
                                             (P:(form->bool)->bool) [391];
                                      assume (v:form->bool) (l:form) [392];
                                      assume (atom:form->bool) (l:form) [393];
                                      assume (clause:(form->bool)->bool)
                                             (k:form->bool) [394];
                                      assume (Not:form->form) (l:form) IN
                                             (k:form->bool) [395];
                                      assume {(p:form) | (p:form) IN
                                                         (k:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                             (m:num) [396];
                                      assume ~(pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              (k:form->bool)) [397];
                                      assume (k:form->bool) IN
                                             (N:(form->bool)->bool) [398];
                                      assume !(m':num).
                                                 (m':num) < (m:num)
                                                 ==> ~(?(c:form->bool).
                                                         (c:form->bool) IN
                                                         (N:(form->bool)->bool) /\
                                                         ~
                                                         (pholds:(form->bool)->form->bool)
                                                         (v:form->bool)
                                                         (
                                                         (interp:(form->bool)->form)
                                                         (c:form->bool)) /\
                                                         {
                                                         (p:form) | 
                                                         (p:form) IN
                                                         (c:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                                         (m':num)) [399];
                                      assume (v:form->bool) HAS_SIZE
                                             (n:num) [400];
                                      assume (v:form->bool) psatisfies
                                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                             (interp:(form->bool)->form)
                                             (P:(form->bool)->bool) [401];
                                      assume !(m:num) (v:form->bool).
                                                 (m:num) < (n:num) /\
                                                 (v:form->bool) HAS_SIZE
                                                 (m:num)
                                                 ==> ~((v:form->bool) psatisfies
                                                       (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                       (interp:(form->bool)->form)
                                                       (P:(form->bool)->bool)) [402];
                                      assume ~(!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (N:(form->bool)->bool)) =
                                                   ((x:form->bool) IN
                                                    {})) [403];
                                      assume ~(!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (P:(form->bool)->bool)) =
                                                   ((x:form->bool) IN
                                                    {})) [404];
                                      assume !(x:form->bool).
                                                 ((x:form->bool) IN
                                                  (s:(form->bool)->bool) /\
                                                  ~(allpositive:(form->bool)->bool)
                                                   (x:form->bool)) =
                                                 ((x:form->bool) IN
                                                  (N:(form->bool)->bool)) [405];
                                      assume !(x:form->bool).
                                                 ((x:form->bool) IN
                                                  (s:(form->bool)->bool) /\
                                                  (allpositive:(form->bool)->bool)
                                                  (x:form->bool)) =
                                                 ((x:form->bool) IN
                                                  (P:(form->bool)->bool)) [406];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [allpositive]),6,5,4,3,406,405,404,403,402,401,400,399,398,397,396,395,394,393,392,391,390,389;
                                    (k:form->bool) IN
                                    (s:(form->bool)->bool) [407]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,388;
                                    ~(pholds:(form->bool)->form->bool)
                                     (v:form->bool)
                                     ((interp:(form->bool)->form)
                                     ((j:form->bool) DELETE (l:form)))
                                    ==> (l:form) IN (j:form->bool)
                                    ==> (j:form->bool) IN
                                        (P:(form->bool)->bool)
                                    ==> (v:form->bool) (l:form)
                                    ==> (atom:form->bool) (l:form)
                                    ==> (clause:(form->bool)->bool)
                                        (k:form->bool)
                                    ==> (Not:form->form) (l:form) IN
                                        (k:form->bool)
                                    ==> {(p:form) | 
                                        (p:form) IN (k:form->bool) /\
                                        (negative:form->bool) (p:form)} HAS_SIZE
                                        (m:num)
                                    ==> ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         (k:form->bool))
                                    ==> (k:form->bool) IN
                                        (N:(form->bool)->bool)
                                    ==> (!(m':num).
                                             (m':num) < (m:num)
                                             ==> ~
                                             (?(c:form->bool).
                                                (c:form->bool) IN
                                                (N:(form->bool)->bool) /\
                                                ~
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (
                                                (interp:(form->bool)->form)
                                                (c:form->bool)) /\
                                                {
                                                (p:form) | 
                                                (p:form) IN
                                                (c:form->bool) /\
                                                (negative:form->bool)
                                                (p:form)} HAS_SIZE
                                                (m':num)))
                                    ==> (v:form->bool) HAS_SIZE (n:num)
                                    ==> (v:form->bool) psatisfies
                                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                        (P:(form->bool)->bool)
                                    ==> (!(m:num) 
                                             (v:form->bool).
                                             (m:num) < (n:num) /\
                                             (v:form->bool) HAS_SIZE
                                             (m:num)
                                             ==> ~
                                             ((v:form->bool) psatisfies
                                              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                              (interp:(form->bool)->form)
                                              (P:(form->bool)->bool)))
                                    ==> ~(!(x:form->bool).
                                              ((x:form->bool) IN
                                               (N:(form->bool)->bool)) =
                                              ((x:form->bool) IN {}))
                                    ==> ~(!(x:form->bool).
                                              ((x:form->bool) IN
                                               (P:(form->bool)->bool)) =
                                              ((x:form->bool) IN {}))
                                    ==> (!(x:form->bool).
                                             ((x:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              ~(allpositive:(form->bool)->bool)
                                               (x:form->bool)) =
                                             ((x:form->bool) IN
                                              (N:(form->bool)->bool)))
                                    ==> (!(x:form->bool).
                                             ((x:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              (allpositive:(form->bool)->bool)
                                              (x:form->bool)) =
                                             ((x:form->bool) IN
                                              (P:(form->bool)->bool)))
                                    ==> (!(p:form).
                                             (p:form) IN (j:form->bool)
                                             ==> 
                                             (positive:form->bool)
                                             (p:form)) \/
                                        (!(p:form).
                                             (p:form) IN (k:form->bool)
                                             ==> 
                                             (positive:form->bool)
                                             (p:form)) [408]
                                    proof
                                      assume ~(pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              ((j:form->bool) DELETE
                                               (l:form))) [409];
                                      assume (l:form) IN (j:form->bool) [410];
                                      assume (j:form->bool) IN
                                             (P:(form->bool)->bool) [411];
                                      assume (v:form->bool) (l:form) [412];
                                      assume (atom:form->bool) (l:form) [413];
                                      assume (clause:(form->bool)->bool)
                                             (k:form->bool) [414];
                                      assume (Not:form->form) (l:form) IN
                                             (k:form->bool) [415];
                                      assume {(p:form) | (p:form) IN
                                                         (k:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                             (m:num) [416];
                                      assume ~(pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              (k:form->bool)) [417];
                                      assume (k:form->bool) IN
                                             (N:(form->bool)->bool) [418];
                                      assume !(m':num).
                                                 (m':num) < (m:num)
                                                 ==> ~(?(c:form->bool).
                                                         (c:form->bool) IN
                                                         (N:(form->bool)->bool) /\
                                                         ~
                                                         (pholds:(form->bool)->form->bool)
                                                         (v:form->bool)
                                                         (
                                                         (interp:(form->bool)->form)
                                                         (c:form->bool)) /\
                                                         {
                                                         (p:form) | 
                                                         (p:form) IN
                                                         (c:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                                         (m':num)) [419];
                                      assume (v:form->bool) HAS_SIZE
                                             (n:num) [420];
                                      assume (v:form->bool) psatisfies
                                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                             (interp:(form->bool)->form)
                                             (P:(form->bool)->bool) [421];
                                      assume !(m:num) (v:form->bool).
                                                 (m:num) < (n:num) /\
                                                 (v:form->bool) HAS_SIZE
                                                 (m:num)
                                                 ==> ~((v:form->bool) psatisfies
                                                       (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                       (interp:(form->bool)->form)
                                                       (P:(form->bool)->bool)) [422];
                                      assume ~(!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (N:(form->bool)->bool)) =
                                                   ((x:form->bool) IN
                                                    {})) [423];
                                      assume ~(!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (P:(form->bool)->bool)) =
                                                   ((x:form->bool) IN
                                                    {})) [424];
                                      assume !(x:form->bool).
                                                 ((x:form->bool) IN
                                                  (s:(form->bool)->bool) /\
                                                  ~(allpositive:(form->bool)->bool)
                                                   (x:form->bool)) =
                                                 ((x:form->bool) IN
                                                  (N:(form->bool)->bool)) [425];
                                      assume !(x:form->bool).
                                                 ((x:form->bool) IN
                                                  (s:(form->bool)->bool) /\
                                                  (allpositive:(form->bool)->bool)
                                                  (x:form->bool)) =
                                                 ((x:form->bool) IN
                                                  (P:(form->bool)->bool)) [426];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [allpositive]),6,5,4,3,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409;
                                    (!(p:form).
                                         (p:form) IN (j:form->bool)
                                         ==> (positive:form->bool)
                                             (p:form)) \/
                                    (!(p:form).
                                         (p:form) IN (k:form->bool)
                                         ==> (positive:form->bool)
                                             (p:form)) [427]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,408;
                                    (negative:form->bool) (l:form)
                                    ==> (@(q:form).
                                             (Not:form->form) (q:form) =
                                             (l:form)) IN
                                        (k:form->bool) [428]
                                    proof
                                      assume (negative:form->bool)
                                             (l:form) [429];
                                      (negative:form->bool) (l:form)
                                      ==> ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           ((j:form->bool) DELETE
                                            (l:form)))
                                      ==> (l:form) IN (j:form->bool)
                                      ==> (j:form->bool) IN
                                          (P:(form->bool)->bool)
                                      ==> (v:form->bool) (l:form)
                                      ==> (atom:form->bool) (l:form)
                                      ==> (clause:(form->bool)->bool)
                                          (k:form->bool)
                                      ==> (Not:form->form) (l:form) IN
                                          (k:form->bool)
                                      ==> {(p:form) | 
                                          (p:form) IN (k:form->bool) /\
                                          (negative:form->bool)
                                          (p:form)} HAS_SIZE
                                          (m:num)
                                      ==> ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           (k:form->bool))
                                      ==> (k:form->bool) IN
                                          (N:(form->bool)->bool)
                                      ==> (!(m':num).
                                               (m':num) < (m:num)
                                               ==> ~
                                               (?(c:form->bool).
                                                  (c:form->bool) IN
                                                  (N:(form->bool)->bool) /\
                                                  ~
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (
                                                  (interp:(form->bool)->form)
                                                  (c:form->bool)) /\
                                                  {
                                                  (p:form) | 
                                                  (p:form) IN
                                                  (c:form->bool) /\
                                                  (negative:form->bool)
                                                  (p:form)} HAS_SIZE
                                                  (m':num)))
                                      ==> (v:form->bool) HAS_SIZE
                                          (n:num)
                                      ==> (v:form->bool) psatisfies
                                          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                          (interp:(form->bool)->form)
                                          (P:(form->bool)->bool)
                                      ==> (!(m:num) 
                                               (v:form->bool).
                                               (m:num) < (n:num) /\
                                               (v:form->bool) HAS_SIZE
                                               (m:num)
                                               ==> ~
                                               ((v:form->bool) psatisfies
                                                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                (interp:(form->bool)->form)
                                                (P:(form->bool)->bool)))
                                      ==> ~(!(x:form->bool).
                                                ((x:form->bool) IN
                                                 (N:(form->bool)->bool)) =
                                                ((x:form->bool) IN {}))
                                      ==> ~(!(x:form->bool).
                                                ((x:form->bool) IN
                                                 (P:(form->bool)->bool)) =
                                                ((x:form->bool) IN {}))
                                      ==> (!(x:form->bool).
                                               ((x:form->bool) IN
                                                (s:(form->bool)->bool) /\
                                                ~(allpositive:(form->bool)->bool)
                                                 (x:form->bool)) =
                                               ((x:form->bool) IN
                                                (N:(form->bool)->bool)))
                                      ==> (!(x:form->bool).
                                               ((x:form->bool) IN
                                                (s:(form->bool)->bool) /\
                                                (allpositive:(form->bool)->bool)
                                                (x:form->bool)) =
                                               ((x:form->bool) IN
                                                (P:(form->bool)->bool)))
                                      ==> (@(q:form).
                                               (Not:form->form)
                                               (q:form) =
                                               (l:form)) IN
                                          (k:form->bool) [430]
                                      proof
                                        assume (negative:form->bool)
                                               (l:form) [431];
                                        assume ~(pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                ((interp:(form->bool)->form)
                                                ((j:form->bool) DELETE
                                                 (l:form))) [432];
                                        assume (l:form) IN
                                               (j:form->bool) [433];
                                        assume (j:form->bool) IN
                                               (P:(form->bool)->bool) [434];
                                        assume (v:form->bool) (l:form) [435];
                                        assume (atom:form->bool)
                                               (l:form) [436];
                                        assume (clause:(form->bool)->bool)
                                               (k:form->bool) [437];
                                        assume (Not:form->form)
                                               (l:form) IN
                                               (k:form->bool) [438];
                                        assume {(p:form) | (p:form) IN
                                                           (k:form->bool) /\
                                                           (negative:form->bool)
                                                           (p:form)} HAS_SIZE
                                               (m:num) [439];
                                        assume ~(pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                ((interp:(form->bool)->form)
                                                (k:form->bool)) [440];
                                        assume (k:form->bool) IN
                                               (N:(form->bool)->bool) [441];
                                        assume !(m':num).
                                                   (m':num) < (m:num)
                                                   ==> ~(?(c:form->bool).
                                                           (c:form->bool) IN
                                                           (N:(form->bool)->bool) /\
                                                           ~
                                                           (pholds:(form->bool)->form->bool)
                                                           (v:form->bool)
                                                           (
                                                           (interp:(form->bool)->form)
                                                           (c:form->bool)) /\
                                                           {
                                                           (p:form) | 
                                                           (p:form) IN
                                                           (c:form->bool) /\
                                                           (negative:form->bool)
                                                           (p:form)} HAS_SIZE
                                                           (m':num)) [442];
                                        assume (v:form->bool) HAS_SIZE
                                               (n:num) [443];
                                        assume (v:form->bool) psatisfies
                                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                               (interp:(form->bool)->form)
                                               (P:(form->bool)->bool) [444];
                                        assume !(m:num) (v:form->bool).
                                                   (m:num) < (n:num) /\
                                                   (v:form->bool) HAS_SIZE
                                                   (m:num)
                                                   ==> ~((v:form->bool) psatisfies
                                                         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                         (interp:(form->bool)->form)
                                                         (P:(form->bool)->bool)) [445];
                                        assume ~(!(x:form->bool).
                                                     ((x:form->bool) IN
                                                      (N:(form->bool)->bool)) =
                                                     ((x:form->bool) IN
                                                      {})) [446];
                                        assume ~(!(x:form->bool).
                                                     ((x:form->bool) IN
                                                      (P:(form->bool)->bool)) =
                                                     ((x:form->bool) IN
                                                      {})) [447];
                                        assume !(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (s:(form->bool)->bool) /\
                                                    ~(allpositive:(form->bool)->bool)
                                                     (x:form->bool)) =
                                                   ((x:form->bool) IN
                                                    (N:(form->bool)->bool)) [448];
                                        assume !(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (s:(form->bool)->bool) /\
                                                    (allpositive:(form->bool)->bool)
                                                    (x:form->bool)) =
                                                   ((x:form->bool) IN
                                                    (P:(form->bool)->bool)) [449];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [allpositive; positive]),6,5,4,3,449,448,447,446,445,444,443,442,441,440,439,438,437,436,435,434,433,432,431;
                                      (@(q:form).
                                           (Not:form->form) (q:form) =
                                           (l:form)) IN
                                      (k:form->bool) [450]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,429,430;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,429,450;
                                    ~(negative:form->bool) (l:form)
                                    ==> (Not:form->form) (l:form) IN
                                        (k:form->bool) [451]
                                    proof
                                      assume ~(negative:form->bool)
                                              (l:form) [452];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,452;
                                    (if (negative:form->bool) (l:form)
                                     then @(q:form).
                                              (Not:form->form) (q:form) =
                                              (l:form)
                                     else (Not:form->form) (l:form)) IN
                                    (k:form->bool) [453]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,428,451;
                                    ~(pholds:(form->bool)->form->bool)
                                     (v:form->bool)
                                     ((interp:(form->bool)->form)
                                     ((j:form->bool) DELETE (l:form)))
                                    ==> (l:form) IN (j:form->bool)
                                    ==> (j:form->bool) IN
                                        (P:(form->bool)->bool)
                                    ==> (v:form->bool) (l:form) =
                                        (T:bool)
                                    ==> (atom:form->bool) (l:form)
                                    ==> (clause:(form->bool)->bool)
                                        (k:form->bool)
                                    ==> (Not:form->form) (l:form) IN
                                        (k:form->bool)
                                    ==> {(p:form) | 
                                        (p:form) IN (k:form->bool) /\
                                        (negative:form->bool) (p:form)} HAS_SIZE
                                        0
                                    ==> ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         (k:form->bool))
                                    ==> (k:form->bool) IN
                                        (N:(form->bool)->bool)
                                    ==> (!(m':num).
                                             (m':num) < 0
                                             ==> ~
                                             (?(c:form->bool).
                                                (c:form->bool) IN
                                                (N:(form->bool)->bool) /\
                                                ~
                                                (pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                (
                                                (interp:(form->bool)->form)
                                                (c:form->bool)) /\
                                                {
                                                (p:form) | 
                                                (p:form) IN
                                                (c:form->bool) /\
                                                (negative:form->bool)
                                                (p:form)} HAS_SIZE
                                                (m':num)))
                                    ==> (F:bool) [454]
                                    proof
                                      assume ~(pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              ((j:form->bool) DELETE
                                               (l:form))) [455];
                                      assume (l:form) IN (j:form->bool) [456];
                                      assume (j:form->bool) IN
                                             (P:(form->bool)->bool) [457];
                                      assume (v:form->bool) (l:form) =
                                             (T:bool) [458];
                                      assume (atom:form->bool) (l:form) [459];
                                      assume (clause:(form->bool)->bool)
                                             (k:form->bool) [460];
                                      assume (Not:form->form) (l:form) IN
                                             (k:form->bool) [461];
                                      assume {(p:form) | (p:form) IN
                                                         (k:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                             0 [462];
                                      assume ~(pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              ((interp:(form->bool)->form)
                                              (k:form->bool)) [463];
                                      assume (k:form->bool) IN
                                             (N:(form->bool)->bool) [464];
                                      assume !(m':num).
                                                 (m':num) < 0
                                                 ==> ~(?(c:form->bool).
                                                         (c:form->bool) IN
                                                         (N:(form->bool)->bool) /\
                                                         ~
                                                         (pholds:(form->bool)->form->bool)
                                                         (v:form->bool)
                                                         (
                                                         (interp:(form->bool)->form)
                                                         (c:form->bool)) /\
                                                         {
                                                         (p:form) | 
                                                         (p:form) IN
                                                         (c:form->bool) /\
                                                         (negative:form->bool)
                                                         (p:form)} HAS_SIZE
                                                         (m':num)) [465];
                                      ?(q:form).
                                          (Not:form->form) (l:form) =
                                          (Not:form->form) (q:form) [466]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),6,5,4,3,8,10,21,37,115,118,117,465,464,463,461,460,459,458,457,456,455;
                                      ~((Not:form->form) (l:form) IN
                                        {(p:form) | 
                                        (p:form) IN (k:form->bool) /\
                                        (negative:form->bool) (p:form)})
                                      ==> (F:bool) [467]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; negative]),6,5,4,3,8,10,21,37,115,118,117,465,464,463,461,460,459,458,457,456,455,466;
                                      ~(!(x:form).
                                            ~((x:form) IN
                                              {(p:form) | 
                                              (p:form) IN
                                              (k:form->bool) /\
                                              (negative:form->bool)
                                              (p:form)})) [468]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Not l")))),6,5,4,3,8,10,21,37,115,118,117,465,464,463,461,460,459,458,457,456,455,467;
                                      {(p:form) | (p:form) IN
                                                  (k:form->bool) /\
                                                  (negative:form->bool)
                                                  (p:form)} =
                                      {}
                                      ==> (F:bool) [469]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY]),6,5,4,3,8,10,21,37,115,118,117,465,464,463,461,460,459,458,457,456,455,468;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [HAS_SIZE_0]))),6,5,4,3,8,10,21,37,115,118,117,465,464,463,462,461,460,459,458,457,456,455,469;
                                    ~((m:num) = 0) [470]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,454;
                                    (m:num) - 1 < (m:num) [471]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "~(n = 0) ==> n - 1 < n"))),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,470;
                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                    (l:form)
                                    (j:form->bool)
                                    (k:form->bool) IN
                                    (s:(form->bool)->bool)
                                    ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                        (k:form->bool) IN
                                        (N:(form->bool)->bool) /\
                                        ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                         (k:form->bool))) /\
                                        {(p:form) | 
                                        (p:form) IN
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                        (k:form->bool) /\
                                        (negative:form->bool) (p:form)} HAS_SIZE
                                        (m:num) - 1 [472]
                                    proof
                                      assume (resolve:form->(form->bool)->(form->bool)->form->bool)
                                             (l:form)
                                             (j:form->bool)
                                             (k:form->bool) IN
                                             (s:(form->bool)->bool) [473];
                                      (resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (s:(form->bool)->bool)
                                      ==> (l:form) IN (j:form->bool)
                                      ==> (j:form->bool) IN
                                          (P:(form->bool)->bool)
                                      ==> (v:form->bool) (l:form)
                                      ==> (atom:form->bool) (l:form)
                                      ==> (clause:(form->bool)->bool)
                                          (k:form->bool)
                                      ==> (Not:form->form) (l:form) IN
                                          (k:form->bool)
                                      ==> {(p:form) | 
                                          (p:form) IN (k:form->bool) /\
                                          (negative:form->bool)
                                          (p:form)} HAS_SIZE
                                          (m:num)
                                      ==> (k:form->bool) IN
                                          (N:(form->bool)->bool)
                                      ==> (!(m':num).
                                               (m':num) < (m:num)
                                               ==> ~
                                               (?(c:form->bool).
                                                  (c:form->bool) IN
                                                  (N:(form->bool)->bool) /\
                                                  ~
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (
                                                  (interp:(form->bool)->form)
                                                  (c:form->bool)) /\
                                                  {
                                                  (p:form) | 
                                                  (p:form) IN
                                                  (c:form->bool) /\
                                                  (negative:form->bool)
                                                  (p:form)} HAS_SIZE
                                                  (m':num)))
                                      ==> (v:form->bool) HAS_SIZE
                                          (n:num)
                                      ==> (v:form->bool) psatisfies
                                          (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                          (interp:(form->bool)->form)
                                          (P:(form->bool)->bool)
                                      ==> (!(m:num) 
                                               (v:form->bool).
                                               (m:num) < (n:num) /\
                                               (v:form->bool) HAS_SIZE
                                               (m:num)
                                               ==> ~
                                               ((v:form->bool) psatisfies
                                                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                (interp:(form->bool)->form)
                                                (P:(form->bool)->bool)))
                                      ==> ~(!(x:form->bool).
                                                ((x:form->bool) IN
                                                 (N:(form->bool)->bool)) =
                                                ((x:form->bool) IN {}))
                                      ==> ~(!(x:form->bool).
                                                ((x:form->bool) IN
                                                 (P:(form->bool)->bool)) =
                                                ((x:form->bool) IN {}))
                                      ==> (!(x:form->bool).
                                               ((x:form->bool) IN
                                                (s:(form->bool)->bool) /\
                                                ~(allpositive:(form->bool)->bool)
                                                 (x:form->bool)) =
                                               ((x:form->bool) IN
                                                (N:(form->bool)->bool)))
                                      ==> (!(x:form->bool).
                                               ((x:form->bool) IN
                                                (s:(form->bool)->bool) /\
                                                (allpositive:(form->bool)->bool)
                                                (x:form->bool)) =
                                               ((x:form->bool) IN
                                                (P:(form->bool)->bool)))
                                      ==> (clause:(form->bool)->bool)
                                          (j:form->bool) [474]
                                      proof
                                        assume (resolve:form->(form->bool)->(form->bool)->form->bool)
                                               (l:form)
                                               (j:form->bool)
                                               (k:form->bool) IN
                                               (s:(form->bool)->bool) [475];
                                        assume (l:form) IN
                                               (j:form->bool) [476];
                                        assume (j:form->bool) IN
                                               (P:(form->bool)->bool) [477];
                                        assume (v:form->bool) (l:form) [478];
                                        assume (atom:form->bool)
                                               (l:form) [479];
                                        assume (clause:(form->bool)->bool)
                                               (k:form->bool) [480];
                                        assume (Not:form->form)
                                               (l:form) IN
                                               (k:form->bool) [481];
                                        assume {(p:form) | (p:form) IN
                                                           (k:form->bool) /\
                                                           (negative:form->bool)
                                                           (p:form)} HAS_SIZE
                                               (m:num) [482];
                                        assume (k:form->bool) IN
                                               (N:(form->bool)->bool) [483];
                                        assume !(m':num).
                                                   (m':num) < (m:num)
                                                   ==> ~(?(c:form->bool).
                                                           (c:form->bool) IN
                                                           (N:(form->bool)->bool) /\
                                                           ~
                                                           (pholds:(form->bool)->form->bool)
                                                           (v:form->bool)
                                                           (
                                                           (interp:(form->bool)->form)
                                                           (c:form->bool)) /\
                                                           {
                                                           (p:form) | 
                                                           (p:form) IN
                                                           (c:form->bool) /\
                                                           (negative:form->bool)
                                                           (p:form)} HAS_SIZE
                                                           (m':num)) [484];
                                        assume (v:form->bool) HAS_SIZE
                                               (n:num) [485];
                                        assume (v:form->bool) psatisfies
                                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                               (interp:(form->bool)->form)
                                               (P:(form->bool)->bool) [486];
                                        assume !(m:num) (v:form->bool).
                                                   (m:num) < (n:num) /\
                                                   (v:form->bool) HAS_SIZE
                                                   (m:num)
                                                   ==> ~((v:form->bool) psatisfies
                                                         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                         (interp:(form->bool)->form)
                                                         (P:(form->bool)->bool)) [487];
                                        assume ~(!(x:form->bool).
                                                     ((x:form->bool) IN
                                                      (N:(form->bool)->bool)) =
                                                     ((x:form->bool) IN
                                                      {})) [488];
                                        assume ~(!(x:form->bool).
                                                     ((x:form->bool) IN
                                                      (P:(form->bool)->bool)) =
                                                     ((x:form->bool) IN
                                                      {})) [489];
                                        assume !(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (s:(form->bool)->bool) /\
                                                    ~(allpositive:(form->bool)->bool)
                                                     (x:form->bool)) =
                                                   ((x:form->bool) IN
                                                    (N:(form->bool)->bool)) [490];
                                        assume !(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (s:(form->bool)->bool) /\
                                                    (allpositive:(form->bool)->bool)
                                                    (x:form->bool)) =
                                                   ((x:form->bool) IN
                                                    (P:(form->bool)->bool)) [491];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),6,5,4,3,491,490,489,488,487,486,485,484,483,482,481,480,479,478,477,476,475;
                                      (clause:(form->bool)->bool)
                                      (j:form->bool) [492]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,200,367,366,473,474;
                                      (clause:(form->bool)->bool)
                                      (j:form->bool)
                                      ==> ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           ((j:form->bool) DELETE
                                            (l:form)))
                                      ==> ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           (k:form->bool))
                                      ==> ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                           (k:form->bool))) [493]
                                      proof
                                        assume (clause:(form->bool)->bool)
                                               (j:form->bool) [494];
                                        ~(?(p:form).
                                              ((p:form) IN
                                               (j:form->bool) /\
                                               ~((p:form) = (l:form))) /\
                                              (pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              (p:form))
                                        ==> ~(?(p:form).
                                                  (p:form) IN
                                                  (k:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (p:form))
                                        ==> ~(?(p:form).
                                                  ((p:form) IN
                                                   (j:form->bool) /\
                                                   ~((p:form) =
                                                    (l:form)) \/
                                                   (p:form) IN
                                                   (k:form->bool) /\
                                                   ~((p:form) =
                                                    (~~ :form->form)
                                                    (l:form))) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (p:form)) [495]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,200,367,366,473,494;
                                        ~(?(p:form).
                                              (p:form) IN
                                              (j:form->bool) DELETE
                                              (l:form) /\
                                              (pholds:(form->bool)->form->bool)
                                              (v:form->bool)
                                              (p:form))
                                        ==> ~(?(p:form).
                                                  (p:form) IN
                                                  (k:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (p:form))
                                        ==> ~(?(p:form).
                                                  (p:form) IN
                                                  (resolve:form->(form->bool)->(form->bool)->form->bool)
                                                  (l:form)
                                                  (j:form->bool)
                                                  (k:form->bool) /\
                                                  (pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  (p:form)) [496]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE]),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,200,367,366,473,494,495;
                                        ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         ((j:form->bool) DELETE
                                          (l:form)))
                                        ==> ~(pholds:(form->bool)->form->bool)
                                             (v:form->bool)
                                             ((interp:(form->bool)->form)
                                             (k:form->bool))
                                        ==> ~(pholds:(form->bool)->form->bool)
                                             (v:form->bool)
                                             ((interp:(form->bool)->form)
                                             ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (l:form)
                                              (j:form->bool)
                                             (k:form->bool))) [497]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP; CLAUSE_FINITE; RESOLVE_CLAUSE; FINITE_DELETE]),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,200,367,366,473,494,496;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,200,367,366,473,494,497;
                                      ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       ((j:form->bool) DELETE (l:form)))
                                      ==> ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           (k:form->bool))
                                      ==> ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                           (k:form->bool))) [498]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause j") ASSUME_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,200,367,366,473,492,493;
                                      ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       (k:form->bool))
                                      ==> ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                           (k:form->bool))) [499]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~pholds v (interp (j DELETE l))")),6,5,4,3,8,10,21,37,115,118,117,161,165,163,170,186,191,200,367,366,365,473,498;
                                      ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                       (k:form->bool))) [500]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~pholds v (interp k)")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,499;
                                      ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                       (k:form->bool)))
                                      ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                          (k:form->bool) IN
                                          (N:(form->bool)->bool) /\
                                          ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                           (k:form->bool))) /\
                                          {(p:form) | 
                                          (p:form) IN
                                          (resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                          (k:form->bool) /\
                                          (negative:form->bool)
                                          (p:form)} HAS_SIZE
                                          (m:num) - 1 [501]
                                      proof
                                        assume ~(pholds:(form->bool)->form->bool)
                                                (v:form->bool)
                                                ((interp:(form->bool)->form)
                                                ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                                 (l:form)
                                                 (j:form->bool)
                                                (k:form->bool))) [502];
                                        ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                          (k:form->bool) IN
                                          (P:(form->bool)->bool)) [503]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [psatisfies; IN_IMAGE]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502;
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                        (k:form->bool) IN
                                        (s:(form->bool)->bool)
                                        ==> ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (l:form)
                                              (j:form->bool)
                                              (k:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              (allpositive:(form->bool)->bool)
                                              ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                               (l:form)
                                               (j:form->bool)
                                              (k:form->bool)))
                                        ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                            (k:form->bool) IN
                                            (s:(form->bool)->bool) /\
                                            ~(allpositive:(form->bool)->bool)
                                             ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (l:form)
                                              (j:form->bool)
                                             (k:form->bool)) [504]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC TAUT),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,502;
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                        (k:form->bool) IN
                                        (s:(form->bool)->bool)
                                        ==> ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (l:form)
                                              (j:form->bool)
                                              (k:form->bool) IN
                                              {(c:form->bool) | 
                                              (c:form->bool) IN
                                              (s:(form->bool)->bool) /\
                                              (allpositive:(form->bool)->bool)
                                              (c:form->bool)})
                                        ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                            (k:form->bool) IN
                                            {(c:form->bool) | 
                                            (c:form->bool) IN
                                            (s:(form->bool)->bool) /\
                                            ~(allpositive:(form->bool)->bool)
                                             (c:form->bool)} [505]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,502,504;
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                        (k:form->bool) IN
                                        (s:(form->bool)->bool)
                                        ==> ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (l:form)
                                              (j:form->bool)
                                              (k:form->bool) IN
                                              (P:(form->bool)->bool))
                                        ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                            (k:form->bool) IN
                                            (N:(form->bool)->bool) [506]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["P"; "N"]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,502,505;
                                        ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                          (k:form->bool) IN
                                          (P:(form->bool)->bool))
                                        ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                            (k:form->bool) IN
                                            (N:(form->bool)->bool) [507]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "resolve l j k IN s")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,506;
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                        (k:form->bool) IN
                                        (N:(form->bool)->bool) [508]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(resolve l j k IN P)") MP_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,503,507;
                                        (negative:form->bool) (l:form)
                                        ==> (@(q:form).
                                                 (Not:form->form)
                                                 (q:form) =
                                                 (l:form)) =
                                            (Not:form->form) (l:form) [509]
                                        proof
                                          assume (negative:form->bool)
                                                 (l:form) [510];
                                          (negative:form->bool)
                                          (l:form)
                                          ==> ~(pholds:(form->bool)->form->bool)
                                               (v:form->bool)
                                               ((interp:(form->bool)->form)
                                               ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                                (l:form)
                                                (j:form->bool)
                                               (k:form->bool)))
                                          ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                                              (l:form)
                                              (j:form->bool)
                                              (k:form->bool) IN
                                              (s:(form->bool)->bool)
                                          ==> ~(pholds:(form->bool)->form->bool)
                                               (v:form->bool)
                                               ((interp:(form->bool)->form)
                                               ((j:form->bool) DELETE
                                                (l:form)))
                                          ==> (l:form) IN
                                              (j:form->bool)
                                          ==> (j:form->bool) IN
                                              (P:(form->bool)->bool)
                                          ==> (v:form->bool) (l:form)
                                          ==> (atom:form->bool)
                                              (l:form)
                                          ==> (clause:(form->bool)->bool)
                                              (k:form->bool)
                                          ==> (Not:form->form) (l:form) IN
                                              (k:form->bool)
                                          ==> {(p:form) | 
                                              (p:form) IN
                                              (k:form->bool) /\
                                              (negative:form->bool)
                                              (p:form)} HAS_SIZE
                                              (m:num)
                                          ==> ~(pholds:(form->bool)->form->bool)
                                               (v:form->bool)
                                               ((interp:(form->bool)->form)
                                               (k:form->bool))
                                          ==> (k:form->bool) IN
                                              (N:(form->bool)->bool)
                                          ==> (!(m':num).
                                                   (m':num) < (m:num)
                                                   ==> ~
                                                   (?(c:form->bool).
                                                      (c:form->bool) IN
                                                      (N:(form->bool)->bool) /\
                                                      ~
                                                      (pholds:(form->bool)->form->bool)
                                                      (v:form->bool)
                                                      (
                                                      (interp:(form->bool)->form)
                                                      (c:form->bool)) /\
                                                      {
                                                      (p:form) | 
                                                      (p:form) IN
                                                      (c:form->bool) /\
                                                      (negative:form->bool)
                                                      (p:form)} HAS_SIZE
                                                      (m':num)))
                                          ==> (v:form->bool) HAS_SIZE
                                              (n:num)
                                          ==> (v:form->bool) psatisfies
                                              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                              (interp:(form->bool)->form)
                                              (P:(form->bool)->bool)
                                          ==> (!(m:num) 
                                                   (v:form->bool).
                                                   (m:num) < (n:num) /\
                                                   (v:form->bool) HAS_SIZE
                                                   (m:num)
                                                   ==> ~
                                                   ((v:form->bool) psatisfies
                                                    (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                    (interp:(form->bool)->form)
                                                    (P:(form->bool)->bool)))
                                          ==> ~(!(x:form->bool).
                                                    ((x:form->bool) IN
                                                     (N:(form->bool)->bool)) =
                                                    ((x:form->bool) IN
                                                     {}))
                                          ==> ~(!(x:form->bool).
                                                    ((x:form->bool) IN
                                                     (P:(form->bool)->bool)) =
                                                    ((x:form->bool) IN
                                                     {}))
                                          ==> (!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (s:(form->bool)->bool) /\
                                                    ~(allpositive:(form->bool)->bool)
                                                     (x:form->bool)) =
                                                   ((x:form->bool) IN
                                                    (N:(form->bool)->bool)))
                                          ==> (!(x:form->bool).
                                                   ((x:form->bool) IN
                                                    (s:(form->bool)->bool) /\
                                                    (allpositive:(form->bool)->bool)
                                                    (x:form->bool)) =
                                                   ((x:form->bool) IN
                                                    (P:(form->bool)->bool)))
                                          ==> (@(q:form).
                                                   (Not:form->form)
                                                   (q:form) =
                                                   (l:form)) =
                                              (Not:form->form) (l:form) [511]
                                          proof
                                            assume (negative:form->bool)
                                                   (l:form) [512];
                                            assume ~(pholds:(form->bool)->form->bool)
                                                    (v:form->bool)
                                                    ((interp:(form->bool)->form)
                                                    ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                                     (l:form)
                                                     (j:form->bool)
                                                    (k:form->bool))) [513];
                                            assume (resolve:form->(form->bool)->(form->bool)->form->bool)
                                                   (l:form)
                                                   (j:form->bool)
                                                   (k:form->bool) IN
                                                   (s:(form->bool)->bool) [514];
                                            assume ~(pholds:(form->bool)->form->bool)
                                                    (v:form->bool)
                                                    ((interp:(form->bool)->form)
                                                    ((j:form->bool) DELETE
                                                     (l:form))) [515];
                                            assume (l:form) IN
                                                   (j:form->bool) [516];
                                            assume (j:form->bool) IN
                                                   (P:(form->bool)->bool) [517];
                                            assume (v:form->bool)
                                                   (l:form) [518];
                                            assume (atom:form->bool)
                                                   (l:form) [519];
                                            assume (clause:(form->bool)->bool)
                                                   (k:form->bool) [520];
                                            assume (Not:form->form)
                                                   (l:form) IN
                                                   (k:form->bool) [521];
                                            assume {(p:form) | (p:form) IN
                                                               (k:form->bool) /\
                                                               (negative:form->bool)
                                                               (p:form)} HAS_SIZE
                                                   (m:num) [522];
                                            assume ~(pholds:(form->bool)->form->bool)
                                                    (v:form->bool)
                                                    ((interp:(form->bool)->form)
                                                    (k:form->bool)) [523];
                                            assume (k:form->bool) IN
                                                   (N:(form->bool)->bool) [524];
                                            assume !(m':num).
                                                       (m':num) <
                                                       (m:num)
                                                       ==> ~(?(c:form->bool).
                                                               (c:form->bool) IN
                                                               (N:(form->bool)->bool) /\
                                                               ~
                                                               (pholds:(form->bool)->form->bool)
                                                               (v:form->bool)
                                                               (
                                                               (interp:(form->bool)->form)
                                                               (c:form->bool)) /\
                                                               {
                                                               (p:form) | 
                                                               (p:form) IN
                                                               (c:form->bool) /\
                                                               (negative:form->bool)
                                                               (p:form)} HAS_SIZE
                                                               (m':num)) [525];
                                            assume (v:form->bool) HAS_SIZE
                                                   (n:num) [526];
                                            assume (v:form->bool) psatisfies
                                                   (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                   (interp:(form->bool)->form)
                                                   (P:(form->bool)->bool) [527];
                                            assume !(m:num) (v:form->bool).
                                                       (m:num) <
                                                       (n:num) /\
                                                       (v:form->bool) HAS_SIZE
                                                       (m:num)
                                                       ==> ~((v:form->bool) psatisfies
                                                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                             (interp:(form->bool)->form)
                                                             (P:(form->bool)->bool)) [528];
                                            assume ~(!(x:form->bool).
                                                         ((x:form->bool) IN
                                                          (N:(form->bool)->bool)) =
                                                         ((x:form->bool) IN
                                                          {})) [529];
                                            assume ~(!(x:form->bool).
                                                         ((x:form->bool) IN
                                                          (P:(form->bool)->bool)) =
                                                         ((x:form->bool) IN
                                                          {})) [530];
                                            assume !(x:form->bool).
                                                       ((x:form->bool) IN
                                                        (s:(form->bool)->bool) /\
                                                        ~(allpositive:(form->bool)->bool)
                                                         (x:form->bool)) =
                                                       ((x:form->bool) IN
                                                        (N:(form->bool)->bool)) [531];
                                            assume !(x:form->bool).
                                                       ((x:form->bool) IN
                                                        (s:(form->bool)->bool) /\
                                                        (allpositive:(form->bool)->bool)
                                                        (x:form->bool)) =
                                                       ((x:form->bool) IN
                                                        (P:(form->bool)->bool)) [532];
                                          qed
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [allpositive; positive]),6,5,4,3,532,531,530,529,528,527,526,525,524,523,522,521,520,519,518,517,516,515,514,513,512;
                                          (@(q:form).
                                               (Not:form->form)
                                               (q:form) =
                                               (l:form)) =
                                          (Not:form->form) (l:form) [533]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,510,511;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,510,533;
                                        ~(negative:form->bool) (l:form)
                                        ==> (Not:form->form) (l:form) =
                                            (Not:form->form) (l:form) [534]
                                        proof
                                          assume ~(negative:form->bool)
                                                  (l:form) [535];
                                        qed
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,535;
                                        (if (negative:form->bool)
                                            (l:form)
                                         then @(q:form).
                                                  (Not:form->form)
                                                  (q:form) =
                                                  (l:form)
                                         else (Not:form->form) (l:form)) =
                                        (Not:form->form) (l:form) [536]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,509,534;
                                        (~~ :form->form) (l:form) =
                                        (Not:form->form) (l:form) [537]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [negate]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,536;
                                        ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                         (k:form->bool)))
                                        ==> (resolve:form->(form->bool)->(form->bool)->form->bool)
                                            (l:form)
                                            (j:form->bool)
                                            (k:form->bool) IN
                                            (s:(form->bool)->bool)
                                        ==> ~(pholds:(form->bool)->form->bool)
                                             (v:form->bool)
                                             ((interp:(form->bool)->form)
                                             ((j:form->bool) DELETE
                                              (l:form)))
                                        ==> (l:form) IN (j:form->bool)
                                        ==> (j:form->bool) IN
                                            (P:(form->bool)->bool)
                                        ==> (v:form->bool) (l:form)
                                        ==> (atom:form->bool) (l:form)
                                        ==> (clause:(form->bool)->bool)
                                            (k:form->bool)
                                        ==> (Not:form->form) (l:form) IN
                                            (k:form->bool)
                                        ==> {(p:form) | 
                                            (p:form) IN (k:form->bool) /\
                                            (negative:form->bool)
                                            (p:form)} HAS_SIZE
                                            (m:num)
                                        ==> ~(pholds:(form->bool)->form->bool)
                                             (v:form->bool)
                                             ((interp:(form->bool)->form)
                                             (k:form->bool))
                                        ==> (k:form->bool) IN
                                            (N:(form->bool)->bool)
                                        ==> (!(m':num).
                                                 (m':num) < (m:num)
                                                 ==> ~
                                                 (?(c:form->bool).
                                                    (c:form->bool) IN
                                                    (N:(form->bool)->bool) /\
                                                    ~
                                                    (pholds:(form->bool)->form->bool)
                                                    (v:form->bool)
                                                    (
                                                    (interp:(form->bool)->form)
                                                    (c:form->bool)) /\
                                                    {
                                                    (p:form) | 
                                                    (p:form) IN
                                                    (c:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} HAS_SIZE
                                                    (m':num)))
                                        ==> (v:form->bool) HAS_SIZE
                                            (n:num)
                                        ==> (v:form->bool) psatisfies
                                            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                            (interp:(form->bool)->form)
                                            (P:(form->bool)->bool)
                                        ==> (!(m:num) 
                                                 (v:form->bool).
                                                 (m:num) < (n:num) /\
                                                 (v:form->bool) HAS_SIZE
                                                 (m:num)
                                                 ==> ~
                                                 ((v:form->bool) psatisfies
                                                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                  (interp:(form->bool)->form)
                                                  (P:(form->bool)->bool)))
                                        ==> ~(!(x:form->bool).
                                                  ((x:form->bool) IN
                                                   (N:(form->bool)->bool)) =
                                                  ((x:form->bool) IN
                                                   {}))
                                        ==> ~(!(x:form->bool).
                                                  ((x:form->bool) IN
                                                   (P:(form->bool)->bool)) =
                                                  ((x:form->bool) IN
                                                   {}))
                                        ==> (!(x:form->bool).
                                                 ((x:form->bool) IN
                                                  (s:(form->bool)->bool) /\
                                                  ~(allpositive:(form->bool)->bool)
                                                   (x:form->bool)) =
                                                 ((x:form->bool) IN
                                                  (N:(form->bool)->bool)))
                                        ==> (!(x:form->bool).
                                                 ((x:form->bool) IN
                                                  (s:(form->bool)->bool) /\
                                                  (allpositive:(form->bool)->bool)
                                                  (x:form->bool)) =
                                                 ((x:form->bool) IN
                                                  (P:(form->bool)->bool)))
                                        ==> (!(x:form).
                                                 (((x:form) IN
                                                   (j:form->bool) /\
                                                   ~((x:form) =
                                                    (l:form)) \/
                                                   (x:form) IN
                                                   (k:form->bool) /\
                                                   ~((x:form) =
                                                    (Not:form->form)
                                                    (l:form))) /\
                                                  (negative:form->bool)
                                                  (x:form)) =
                                                 (((x:form) IN
                                                   (k:form->bool) /\
                                                   (negative:form->bool)
                                                   (x:form)) /\
                                                  ~((x:form) =
                                                    (Not:form->form)
                                                    (l:form)))) [538]
                                        proof
                                          assume ~(pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  ((interp:(form->bool)->form)
                                                  ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                                   (l:form)
                                                   (j:form->bool)
                                                  (k:form->bool))) [539];
                                          assume (resolve:form->(form->bool)->(form->bool)->form->bool)
                                                 (l:form)
                                                 (j:form->bool)
                                                 (k:form->bool) IN
                                                 (s:(form->bool)->bool) [540];
                                          assume ~(pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  ((interp:(form->bool)->form)
                                                  ((j:form->bool) DELETE
                                                   (l:form))) [541];
                                          assume (l:form) IN
                                                 (j:form->bool) [542];
                                          assume (j:form->bool) IN
                                                 (P:(form->bool)->bool) [543];
                                          assume (v:form->bool)
                                                 (l:form) [544];
                                          assume (atom:form->bool)
                                                 (l:form) [545];
                                          assume (clause:(form->bool)->bool)
                                                 (k:form->bool) [546];
                                          assume (Not:form->form)
                                                 (l:form) IN
                                                 (k:form->bool) [547];
                                          assume {(p:form) | (p:form) IN
                                                             (k:form->bool) /\
                                                             (negative:form->bool)
                                                             (p:form)} HAS_SIZE
                                                 (m:num) [548];
                                          assume ~(pholds:(form->bool)->form->bool)
                                                  (v:form->bool)
                                                  ((interp:(form->bool)->form)
                                                  (k:form->bool)) [549];
                                          assume (k:form->bool) IN
                                                 (N:(form->bool)->bool) [550];
                                          assume !(m':num).
                                                     (m':num) < (m:num)
                                                     ==> ~(?(c:form->bool).
                                                             (c:form->bool) IN
                                                             (N:(form->bool)->bool) /\
                                                             ~
                                                             (pholds:(form->bool)->form->bool)
                                                             (v:form->bool)
                                                             (
                                                             (interp:(form->bool)->form)
                                                             (c:form->bool)) /\
                                                             {
                                                             (p:form) | 
                                                             (p:form) IN
                                                             (c:form->bool) /\
                                                             (negative:form->bool)
                                                             (p:form)} HAS_SIZE
                                                             (m':num)) [551];
                                          assume (v:form->bool) HAS_SIZE
                                                 (n:num) [552];
                                          assume (v:form->bool) psatisfies
                                                 (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                 (interp:(form->bool)->form)
                                                 (P:(form->bool)->bool) [553];
                                          assume !(m:num) (v:form->bool).
                                                     (m:num) < (n:num) /\
                                                     (v:form->bool) HAS_SIZE
                                                     (m:num)
                                                     ==> ~((v:form->bool) psatisfies
                                                           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                                           (interp:(form->bool)->form)
                                                           (P:(form->bool)->bool)) [554];
                                          assume ~(!(x:form->bool).
                                                       ((x:form->bool) IN
                                                        (N:(form->bool)->bool)) =
                                                       ((x:form->bool) IN
                                                        {})) [555];
                                          assume ~(!(x:form->bool).
                                                       ((x:form->bool) IN
                                                        (P:(form->bool)->bool)) =
                                                       ((x:form->bool) IN
                                                        {})) [556];
                                          assume !(x:form->bool).
                                                     ((x:form->bool) IN
                                                      (s:(form->bool)->bool) /\
                                                      ~(allpositive:(form->bool)->bool)
                                                       (x:form->bool)) =
                                                     ((x:form->bool) IN
                                                      (N:(form->bool)->bool)) [557];
                                          assume !(x:form->bool).
                                                     ((x:form->bool) IN
                                                      (s:(form->bool)->bool) /\
                                                      (allpositive:(form->bool)->bool)
                                                      (x:form->bool)) =
                                                     ((x:form->bool) IN
                                                      (P:(form->bool)->bool)) [558];
                                          !(x:form).
                                              (((x:form) IN
                                                (j:form->bool) /\
                                                ~((x:form) = (l:form)) \/
                                                (x:form) IN
                                                (k:form->bool) /\
                                                ~((x:form) =
                                                  (Not:form->form)
                                                  (l:form))) /\
                                               (negative:form->bool)
                                               (x:form)) =
                                              (((x:form) IN
                                                (k:form->bool) /\
                                                (negative:form->bool)
                                                (x:form)) /\
                                               ~((x:form) =
                                                 (Not:form->form)
                                                 (l:form))) [559]
                                          proof
                                            let x be form;
                                            (x:form) IN (j:form->bool)
                                            ==> (positive:form->bool)
                                                (x:form) [560]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [allpositive]),6,5,4,3,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544,543,542,541,540,539;
                                            (x:form) IN (j:form->bool)
                                            ==> ~(negative:form->bool)
                                                 (x:form) [561]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM positive]),6,5,4,3,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544,543,542,541,540,539,560;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a ==> ~e) ==> ((a /\\ b \\/ c /\\ d) /\\ e <=> (c /\\ e) /\\ d)"))),6,5,4,3,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544,543,542,541,540,539,561;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),6,5,4,3,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544,543,542,541,540,539,559;
                                        !(x:form).
                                            (((x:form) IN
                                              (j:form->bool) /\
                                              ~((x:form) = (l:form)) \/
                                              (x:form) IN
                                              (k:form->bool) /\
                                              ~((x:form) =
                                                (Not:form->form)
                                                (l:form))) /\
                                             (negative:form->bool)
                                             (x:form)) =
                                            (((x:form) IN
                                              (k:form->bool) /\
                                              (negative:form->bool)
                                              (x:form)) /\
                                             ~((x:form) =
                                               (Not:form->form)
                                               (l:form))) [562]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_ELIM_THM])),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,538;
                                        !(x:form).
                                            (((x:form) IN
                                              (j:form->bool) /\
                                              ~((x:form) = (l:form)) \/
                                              (x:form) IN
                                              (k:form->bool) /\
                                              ~((x:form) =
                                                (~~ :form->form)
                                                (l:form))) /\
                                             (negative:form->bool)
                                             (x:form)) =
                                            (((x:form) IN
                                              (k:form->bool) /\
                                              (negative:form->bool)
                                              (x:form)) /\
                                             ~((x:form) =
                                               (Not:form->form)
                                               (l:form))) [563]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~~l = Not l") SUBST1_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,537,562;
                                        {(p:form) | (p:form) IN
                                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                                    (l:form)
                                                    (j:form->bool)
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} =
                                        {(p:form) | (p:form) IN
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} DELETE
                                        (Not:form->form) (l:form) [564]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_DELETE; IN_ELIM_THM; resolve; IN_UNION]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,563;
                                        (FINITE:(form->bool)->bool)
                                        (k:form->bool) /\
                                        {(p:form) | (p:form) IN
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} SUBSET
                                        (k:form->bool) [565]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CLAUSE_FINITE; SUBSET; IN_ELIM_THM]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502;
                                        ?(t:form->bool).
                                            (FINITE:(form->bool)->bool)
                                            (t:form->bool) /\
                                            {(p:form) | 
                                            (p:form) IN (k:form->bool) /\
                                            (negative:form->bool)
                                            (p:form)} SUBSET
                                            (t:form->bool) [566]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:form->bool")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,565;
                                        (FINITE:(form->bool)->bool)
                                        {(p:form) | (p:form) IN
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} [567]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,566;
                                        (FINITE:(form->bool)->bool)
                                        {(p:form) | (p:form) IN
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)}
                                        ==> (if (Not:form->form)
                                                (l:form) IN
                                                {(p:form) | 
                                                (p:form) IN
                                                (k:form->bool) /\
                                                (negative:form->bool)
                                                (p:form)}
                                             then (CARD:(form->bool)->num)
                                                  {(p:form) | 
                                                  (p:form) IN
                                                  (k:form->bool) /\
                                                  (negative:form->bool)
                                                  (p:form)} -
                                                  1
                                             else (CARD:(form->bool)->num)
                                                  {(p:form) | 
                                                  (p:form) IN
                                                  (k:form->bool) /\
                                                  (negative:form->bool)
                                                  (p:form)}) =
                                            (m:num) - 1 [568]
                                        proof
                                          assume (FINITE:(form->bool)->bool)
                                                 {(p:form) | (p:form) IN
                                                             (k:form->bool) /\
                                                             (negative:form->bool)
                                                             (p:form)} [569];
                                          (FINITE:(form->bool)->bool)
                                          {(p:form) | (p:form) IN
                                                      (k:form->bool) /\
                                                      (negative:form->bool)
                                                      (p:form)} /\
                                          (CARD:(form->bool)->num)
                                          {(p:form) | (p:form) IN
                                                      (k:form->bool) /\
                                                      (negative:form->bool)
                                                      (p:form)} =
                                          (m:num)
                                          ==> (if (Not:form->form)
                                                  (l:form) IN
                                                  {(p:form) | 
                                                  (p:form) IN
                                                  (k:form->bool) /\
                                                  (negative:form->bool)
                                                  (p:form)}
                                               then (m:num) - 1
                                               else (m:num)) =
                                              (m:num) - 1 [570]
                                          proof
                                            assume (FINITE:(form->bool)->bool)
                                                   {(p:form) | (p:form) IN
                                                               (k:form->bool) /\
                                                               (negative:form->bool)
                                                               (p:form)} /\
                                                   (CARD:(form->bool)->num)
                                                   {(p:form) | (p:form) IN
                                                               (k:form->bool) /\
                                                               (negative:form->bool)
                                                               (p:form)} =
                                                   (m:num) [571];
                                            (Not:form->form) (l:form) IN
                                            (k:form->bool) /\
                                            (negative:form->bool)
                                            ((Not:form->form) (l:form))
                                            ==> (m:num) - 1 =
                                                (m:num) - 1 [572]
                                            proof
                                              assume (Not:form->form)
                                                     (l:form) IN
                                                     (k:form->bool) /\
                                                     (negative:form->bool)
                                                     ((Not:form->form)
                                                     (l:form)) [573];
                                            qed
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,170,186,191,200,367,366,365,473,502,569,571,573;
                                            ~((Not:form->form) (l:form) IN
                                              (k:form->bool) /\
                                              (negative:form->bool)
                                              ((Not:form->form)
                                              (l:form)))
                                            ==> (m:num) = (m:num) - 1 [574]
                                            proof
                                              assume ~((Not:form->form)
                                                       (l:form) IN
                                                       (k:form->bool) /\
                                                       (negative:form->bool)
                                                       ((Not:form->form)
                                                       (l:form))) [575];
                                              (m:num) = (m:num) - 1 [576]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [negative]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,170,186,191,200,367,366,365,473,502,569,571,575;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,170,186,191,200,367,366,365,473,502,569,571,575,576;
                                            (if (Not:form->form)
                                                (l:form) IN
                                                (k:form->bool) /\
                                                (negative:form->bool)
                                                ((Not:form->form)
                                                (l:form))
                                             then (m:num) - 1
                                             else (m:num)) =
                                            (m:num) - 1 [577]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,170,186,191,200,367,366,365,473,502,569,571,572,574;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,170,186,191,200,367,366,365,473,502,569,571,577;
                                          {(p:form) | (p:form) IN
                                                      (k:form->bool) /\
                                                      (negative:form->bool)
                                                      (p:form)} HAS_SIZE
                                          (m:num)
                                          ==> (if (Not:form->form)
                                                  (l:form) IN
                                                  {(p:form) | 
                                                  (p:form) IN
                                                  (k:form->bool) /\
                                                  (negative:form->bool)
                                                  (p:form)}
                                               then (CARD:(form->bool)->num)
                                                    {(p:form) | 
                                                    (p:form) IN
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} -
                                                    1
                                               else (CARD:(form->bool)->num)
                                                    {(p:form) | 
                                                    (p:form) IN
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)}) =
                                              (m:num) - 1 [578]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HAS_SIZE]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,170,186,191,200,367,366,365,473,502,569,570;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "{p | p IN k /\\ negative p} HAS_SIZE m")),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,569,578;
                                        (FINITE:(form->bool)->bool)
                                        {(p:form) | (p:form) IN
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)}
                                        ==> {(p:form) | 
                                            (p:form) IN (k:form->bool) /\
                                            (negative:form->bool)
                                            (p:form)} DELETE
                                            (Not:form->form) (l:form) HAS_SIZE
                                            (m:num) - 1 [579]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HAS_SIZE; CARD_DELETE; FINITE_DELETE]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,568;
                                        {(p:form) | (p:form) IN
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} DELETE
                                        (Not:form->form) (l:form) HAS_SIZE
                                        (m:num) - 1 [580]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {p | p IN k /\\ negative p}") MP_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,567,579;
                                        {(p:form) | (p:form) IN
                                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                                    (l:form)
                                                    (j:form->bool)
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} HAS_SIZE
                                        (m:num) - 1 [581]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{p | p IN resolve l j k /\\ negative p} =\n                {p | p IN k /\\ negative p} DELETE (Not l)")
  SUBST1_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,564,580;
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                        (k:form->bool) IN
                                        (N:(form->bool)->bool) /\
                                        {(p:form) | (p:form) IN
                                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                                    (l:form)
                                                    (j:form->bool)
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} HAS_SIZE
                                        (m:num) - 1 [582]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,508,581;
                                        (resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                        (k:form->bool) IN
                                        (N:(form->bool)->bool) /\
                                        ~(pholds:(form->bool)->form->bool)
                                         (v:form->bool)
                                         ((interp:(form->bool)->form)
                                         ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                         (k:form->bool))) /\
                                        {(p:form) | (p:form) IN
                                                    (resolve:form->(form->bool)->(form->bool)->form->bool)
                                                    (l:form)
                                                    (j:form->bool)
                                                    (k:form->bool) /\
                                                    (negative:form->bool)
                                                    (p:form)} HAS_SIZE
                                        (m:num) - 1 [583]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,582;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,502,583;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~pholds v (interp (resolve l j k))") ASSUME_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,473,500,501;
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (N:(form->bool)->bool) /\
                                      ~(pholds:(form->bool)->form->bool)
                                       (v:form->bool)
                                       ((interp:(form->bool)->form)
                                       ((resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (l:form)
                                        (j:form->bool)
                                       (k:form->bool))) /\
                                      {(p:form) | 
                                      (p:form) IN
                                      (resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) /\
                                      (negative:form->bool) (p:form)} HAS_SIZE
                                      (m:num) - 1)
                                    ==> ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                          (k:form->bool) IN
                                          (s:(form->bool)->bool)) [584]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "~a ==> ~b <=> b ==> a")]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,472;
                                    (!(c:form->bool).
                                         ~((c:form->bool) IN
                                           (N:(form->bool)->bool) /\
                                           ~(pholds:(form->bool)->form->bool)
                                            (v:form->bool)
                                            ((interp:(form->bool)->form)
                                            (c:form->bool)) /\
                                           {(p:form) | 
                                           (p:form) IN (c:form->bool) /\
                                           (negative:form->bool)
                                           (p:form)} HAS_SIZE
                                           (m:num) - 1))
                                    ==> ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                          (k:form->bool) IN
                                          (s:(form->bool)->bool)) [585]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "resolve l j k")))),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,584;
                                    ~(?(c:form->bool).
                                          (c:form->bool) IN
                                          (N:(form->bool)->bool) /\
                                          ~(pholds:(form->bool)->form->bool)
                                           (v:form->bool)
                                           ((interp:(form->bool)->form)
                                           (c:form->bool)) /\
                                          {(p:form) | 
                                          (p:form) IN (c:form->bool) /\
                                          (negative:form->bool)
                                          (p:form)} HAS_SIZE
                                          (m:num) - 1)
                                    ==> ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                          (l:form)
                                          (j:form->bool)
                                          (k:form->bool) IN
                                          (s:(form->bool)->bool)) [586]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,585;
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (s:(form->bool)->bool)) [587]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM
  (fun th -> then_ (MP_TAC (SPEC (parse_term "m - 1") th)) ANTS_TAC)),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,471,586;
                                    (if (negative:form->bool) (l:form)
                                     then @(q:form).
                                              (Not:form->form) (q:form) =
                                              (l:form)
                                     else (Not:form->form) (l:form)) IN
                                    (k:form->bool) /\
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (s:(form->bool)->bool)) [588]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,453,587;
                                    (l:form) IN (j:form->bool) /\
                                    (~~ :form->form) (l:form) IN
                                    (k:form->bool) /\
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (s:(form->bool)->bool)) [589]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [negate]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,588;
                                    ((!(p:form).
                                          (p:form) IN (j:form->bool)
                                          ==> (positive:form->bool)
                                              (p:form)) \/
                                     (!(p:form).
                                          (p:form) IN (k:form->bool)
                                          ==> (positive:form->bool)
                                              (p:form))) /\
                                    (l:form) IN (j:form->bool) /\
                                    (~~ :form->form) (l:form) IN
                                    (k:form->bool) /\
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (s:(form->bool)->bool)) [590]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,427,589;
                                    (k:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    ((!(p:form).
                                          (p:form) IN (j:form->bool)
                                          ==> (positive:form->bool)
                                              (p:form)) \/
                                     (!(p:form).
                                          (p:form) IN (k:form->bool)
                                          ==> (positive:form->bool)
                                              (p:form))) /\
                                    (l:form) IN (j:form->bool) /\
                                    (~~ :form->form) (l:form) IN
                                    (k:form->bool) /\
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (s:(form->bool)->bool)) [591]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,407,590;
                                    (j:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    (k:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    ((!(p:form).
                                          (p:form) IN (j:form->bool)
                                          ==> (positive:form->bool)
                                              (p:form)) \/
                                     (!(p:form).
                                          (p:form) IN (k:form->bool)
                                          ==> (positive:form->bool)
                                              (p:form))) /\
                                    (l:form) IN (j:form->bool) /\
                                    (~~ :form->form) (l:form) IN
                                    (k:form->bool) /\
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (s:(form->bool)->bool)) [592]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,387,591;
                                    (j:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    (k:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    ((!(p:form).
                                          (p:form) IN (j:form->bool)
                                          ==> ~(?(q:form).
                                                (p:form) =
                                                (Not:form->form)
                                                (q:form))) \/
                                     (!(p:form).
                                          (p:form) IN (k:form->bool)
                                          ==> ~(?(q:form).
                                                (p:form) =
                                                (Not:form->form)
                                                (q:form)))) /\
                                    (l:form) IN (j:form->bool) /\
                                    (~~ :form->form) (l:form) IN
                                    (k:form->bool) /\
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (l:form)
                                      (j:form->bool)
                                      (k:form->bool) IN
                                      (s:(form->bool)->bool)) [593]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM negative; GSYM positive]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,592;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "j:form->bool"; parse_term "k:form->bool"; parse_term "l:form"]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,367,366,365,593;
                                  (?(j:form->bool).
                                       (j:form->bool) IN
                                       (P:(form->bool)->bool) /\
                                       (l:form) IN (j:form->bool) /\
                                       ~(pholds:(form->bool)->form->bool)
                                        (v:form->bool)
                                        ((interp:(form->bool)->form)
                                        ((j:form->bool) DELETE
                                         (l:form))))
                                  ==> (?(c1:form->bool) 
                                           (c2:form->bool) 
                                           (p:form).
                                           (c1:form->bool) IN
                                           (s:(form->bool)->bool) /\
                                           (c2:form->bool) IN
                                           (s:(form->bool)->bool) /\
                                           ((!(p:form).
                                              (p:form) IN
                                              (c1:form->bool)
                                              ==> ~
                                              (?(q:form).
                                              (p:form) =
                                              (Not:form->form) (q:form))) \/
                                            (!(p:form).
                                              (p:form) IN
                                              (c2:form->bool)
                                              ==> ~
                                              (?(q:form).
                                              (p:form) =
                                              (Not:form->form) (q:form)))) /\
                                           (p:form) IN (c1:form->bool) /\
                                           (~~ :form->form) (p:form) IN
                                           (c2:form->bool) /\
                                           ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                             (p:form)
                                             (c1:form->bool)
                                             (c2:form->bool) IN
                                             (s:(form->bool)->bool))) [594]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "j:form->bool") STRIP_ASSUME_TAC)),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,364;
                                  ?(c1:form->bool) 
                                      (c2:form->bool) 
                                      (p:form).
                                      (c1:form->bool) IN
                                      (s:(form->bool)->bool) /\
                                      (c2:form->bool) IN
                                      (s:(form->bool)->bool) /\
                                      ((!(p:form).
                                            (p:form) IN (c1:form->bool)
                                            ==> ~
                                            (?(q:form).
                                              (p:form) =
                                              (Not:form->form) (q:form))) \/
                                       (!(p:form).
                                            (p:form) IN (c2:form->bool)
                                            ==> ~
                                            (?(q:form).
                                              (p:form) =
                                              (Not:form->form) (q:form)))) /\
                                      (p:form) IN (c1:form->bool) /\
                                      (~~ :form->form) (p:form) IN
                                      (c2:form->bool) /\
                                      ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                        (p:form)
                                        (c1:form->bool)
                                        (c2:form->bool) IN
                                        (s:(form->bool)->bool)) [595]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?j. j IN P /\\ l IN j /\\ ~(pholds v (interp (j DELETE l)))")
  MP_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,363,594;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,200,595;
                                ?(c1:form->bool) 
                                    (c2:form->bool) 
                                    (p:form).
                                    (c1:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    (c2:form->bool) IN
                                    (s:(form->bool)->bool) /\
                                    ((!(p:form).
                                          (p:form) IN (c1:form->bool)
                                          ==> ~
                                          (?(q:form).
                                            (p:form) =
                                            (Not:form->form) (q:form))) \/
                                     (!(p:form).
                                          (p:form) IN (c2:form->bool)
                                          ==> ~
                                          (?(q:form).
                                            (p:form) =
                                            (Not:form->form) (q:form)))) /\
                                    (p:form) IN (c1:form->bool) /\
                                    (~~ :form->form) (p:form) IN
                                    (c2:form->bool) /\
                                    ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                      (p:form)
                                      (c1:form->bool)
                                      (c2:form->bool) IN
                                      (s:(form->bool)->bool)) [596]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "v(l:form) = T") ASSUME_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,198,199;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,191,596;
                              ?(c1:form->bool) 
                                  (c2:form->bool) 
                                  (p:form).
                                  (c1:form->bool) IN
                                  (s:(form->bool)->bool) /\
                                  (c2:form->bool) IN
                                  (s:(form->bool)->bool) /\
                                  ((!(p:form).
                                        (p:form) IN (c1:form->bool)
                                        ==> ~
                                        (?(q:form).
                                          (p:form) =
                                          (Not:form->form) (q:form))) \/
                                   (!(p:form).
                                        (p:form) IN (c2:form->bool)
                                        ==> ~
                                        (?(q:form).
                                          (p:form) =
                                          (Not:form->form) (q:form)))) /\
                                  (p:form) IN (c1:form->bool) /\
                                  (~~ :form->form) (p:form) IN
                                  (c2:form->bool) /\
                                  ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                    (p:form)
                                    (c1:form->bool)
                                    (c2:form->bool) IN
                                    (s:(form->bool)->bool)) [597]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "atom l") ASSUME_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,189,190;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,186,597;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause k") ASSUME_TAC),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,170,184,185;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "l:form") SUBST_ALL_TAC)),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,168,169;
                        (r:form) IN (k:form->bool) /\
                        (?(q:form).
                             (r:form) = (Not:form->form) (q:form))
                        ==> (?(c1:form->bool) 
                                 (c2:form->bool) 
                                 (p:form).
                                 (c1:form->bool) IN
                                 (s:(form->bool)->bool) /\
                                 (c2:form->bool) IN
                                 (s:(form->bool)->bool) /\
                                 ((!(p:form).
                                    (p:form) IN (c1:form->bool)
                                    ==> ~
                                    (?(q:form).
                                    (p:form) =
                                    (Not:form->form) (q:form))) \/
                                  (!(p:form).
                                    (p:form) IN (c2:form->bool)
                                    ==> ~
                                    (?(q:form).
                                    (p:form) =
                                    (Not:form->form) (q:form)))) /\
                                 (p:form) IN (c1:form->bool) /\
                                 (~~ :form->form) (p:form) IN
                                 (c2:form->bool) /\
                                 ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                   (p:form)
                                   (c1:form->bool)
                                   (c2:form->bool) IN
                                   (s:(form->bool)->bool))) [598]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,167;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [negative]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,598;
                      (?(p:form).
                           (p:form) IN (k:form->bool) /\
                           (negative:form->bool) (p:form))
                      ==> (?(c1:form->bool) 
                               (c2:form->bool) 
                               (p:form).
                               (c1:form->bool) IN
                               (s:(form->bool)->bool) /\
                               (c2:form->bool) IN
                               (s:(form->bool)->bool) /\
                               ((!(p:form).
                                  (p:form) IN (c1:form->bool)
                                  ==> ~
                                  (negative:form->bool) (p:form)) \/
                                (!(p:form).
                                  (p:form) IN (c2:form->bool)
                                  ==> ~
                                  (negative:form->bool) (p:form))) /\
                               (p:form) IN (c1:form->bool) /\
                               (~~ :form->form) (p:form) IN
                               (c2:form->bool) /\
                               ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                 (p:form)
                                 (c1:form->bool)
                                 (c2:form->bool) IN
                                 (s:(form->bool)->bool))) [599]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:form") MP_TAC)),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,166;
                      ~(allpositive:(form->bool)->bool) (k:form->bool)
                      ==> (?(c1:form->bool) 
                               (c2:form->bool) 
                               (p:form).
                               (c1:form->bool) IN
                               (s:(form->bool)->bool) /\
                               (c2:form->bool) IN
                               (s:(form->bool)->bool) /\
                               ((allpositive:(form->bool)->bool)
                                (c1:form->bool) \/
                                (allpositive:(form->bool)->bool)
                                (c2:form->bool)) /\
                               (p:form) IN (c1:form->bool) /\
                               (~~ :form->form) (p:form) IN
                               (c2:form->bool) /\
                               ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                 (p:form)
                                 (c1:form->bool)
                                 (c2:form->bool) IN
                                 (s:(form->bool)->bool))) [600]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [allpositive; NOT_FORALL_THM; NOT_IMP; positive]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,599;
                      (k:form->bool) IN (s:(form->bool)->bool) /\
                      ~(allpositive:(form->bool)->bool) (k:form->bool)
                      ==> (?(c1:form->bool) 
                               (c2:form->bool) 
                               (p:form).
                               (c1:form->bool) IN
                               (s:(form->bool)->bool) /\
                               (c2:form->bool) IN
                               (s:(form->bool)->bool) /\
                               ((allpositive:(form->bool)->bool)
                                (c1:form->bool) \/
                                (allpositive:(form->bool)->bool)
                                (c2:form->bool)) /\
                               (p:form) IN (c1:form->bool) /\
                               (~~ :form->form) (p:form) IN
                               (c2:form->bool) /\
                               ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                 (p:form)
                                 (c1:form->bool)
                                 (c2:form->bool) IN
                                 (s:(form->bool)->bool))) [601]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,600;
                      (k:form->bool) IN
                      {(c:form->bool) | 
                      (c:form->bool) IN (s:(form->bool)->bool) /\
                      ~(allpositive:(form->bool)->bool) (c:form->bool)}
                      ==> (?(c1:form->bool) 
                               (c2:form->bool) 
                               (p:form).
                               (c1:form->bool) IN
                               (s:(form->bool)->bool) /\
                               (c2:form->bool) IN
                               (s:(form->bool)->bool) /\
                               ((allpositive:(form->bool)->bool)
                                (c1:form->bool) \/
                                (allpositive:(form->bool)->bool)
                                (c2:form->bool)) /\
                               (p:form) IN (c1:form->bool) /\
                               (~~ :form->form) (p:form) IN
                               (c2:form->bool) /\
                               ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                 (p:form)
                                 (c1:form->bool)
                                 (c2:form->bool) IN
                                 (s:(form->bool)->bool))) [602]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,601;
                      (k:form->bool) IN (N:(form->bool)->bool)
                      ==> (?(c1:form->bool) 
                               (c2:form->bool) 
                               (p:form).
                               (c1:form->bool) IN
                               (s:(form->bool)->bool) /\
                               (c2:form->bool) IN
                               (s:(form->bool)->bool) /\
                               ((allpositive:(form->bool)->bool)
                                (c1:form->bool) \/
                                (allpositive:(form->bool)->bool)
                                (c2:form->bool)) /\
                               (p:form) IN (c1:form->bool) /\
                               (~~ :form->form) (p:form) IN
                               (c2:form->bool) /\
                               ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                                 (p:form)
                                 (c1:form->bool)
                                 (c2:form->bool) IN
                                 (s:(form->bool)->bool))) [603]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "N"),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,602;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "(k:form->bool) IN N"))),6,5,4,3,8,10,21,37,115,118,117,161,165,164,163,603;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:form->bool") STRIP_ASSUME_TAC)),6,5,4,3,8,10,21,37,115,118,117,161,162;
                  (?(m:num).
                       (?(c:form->bool).
                            (c:form->bool) IN (N:(form->bool)->bool) /\
                            ~(pholds:(form->bool)->form->bool)
                             (v:form->bool)
                             ((interp:(form->bool)->form)
                             (c:form->bool)) /\
                            {(p:form) | 
                            (p:form) IN (c:form->bool) /\
                            (negative:form->bool) (p:form)} HAS_SIZE
                            (m:num)) /\
                       (!(m':num).
                            (m':num) < (m:num)
                            ==> ~
                            (?(c:form->bool).
                              (c:form->bool) IN (N:(form->bool)->bool) /\
                              ~
                              (pholds:(form->bool)->form->bool)
                              (v:form->bool)
                              (
                              (interp:(form->bool)->form)
                              (c:form->bool)) /\
                              {
                              (p:form) | 
                              (p:form) IN (c:form->bool) /\
                              (negative:form->bool) (p:form)} HAS_SIZE
                              (m':num))))
                  ==> (?(c1:form->bool) 
                           (c2:form->bool) 
                           (p:form).
                           (c1:form->bool) IN (s:(form->bool)->bool) /\
                           (c2:form->bool) IN (s:(form->bool)->bool) /\
                           ((allpositive:(form->bool)->bool)
                            (c1:form->bool) \/
                            (allpositive:(form->bool)->bool)
                            (c2:form->bool)) /\
                           (p:form) IN (c1:form->bool) /\
                           (~~ :form->form) (p:form) IN (c2:form->bool) /\
                           ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                             (p:form)
                             (c1:form->bool)
                             (c2:form->bool) IN
                             (s:(form->bool)->bool))) [604]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "m:num") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),6,5,4,3,8,10,21,37,115,118,117,160;
                  (?(m:num) (c:form->bool).
                       (c:form->bool) IN (N:(form->bool)->bool) /\
                       ~(pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        ((interp:(form->bool)->form) (c:form->bool)) /\
                       {(p:form) | 
                       (p:form) IN (c:form->bool) /\
                       (negative:form->bool) (p:form)} HAS_SIZE
                       (m:num))
                  ==> (?(c1:form->bool) 
                           (c2:form->bool) 
                           (p:form).
                           (c1:form->bool) IN (s:(form->bool)->bool) /\
                           (c2:form->bool) IN (s:(form->bool)->bool) /\
                           ((allpositive:(form->bool)->bool)
                            (c1:form->bool) \/
                            (allpositive:(form->bool)->bool)
                            (c2:form->bool)) /\
                           (p:form) IN (c1:form->bool) /\
                           (~~ :form->form) (p:form) IN (c2:form->bool) /\
                           ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                             (p:form)
                             (c1:form->bool)
                             (c2:form->bool) IN
                             (s:(form->bool)->bool))) [605]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),6,5,4,3,8,10,21,37,115,118,117,604;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?m c. c IN N /\\\n                      ~(pholds v (interp c)) /\\\n                      {p | p IN c /\\ negative p} HAS_SIZE m")
  MP_TAC),6,5,4,3,8,10,21,37,115,118,117,159,605;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:form->bool") STRIP_ASSUME_TAC)),6,5,4,3,8,10,21,37,115,116;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),6,5,4,3,8,10,21,37,114;
            (?(n:num).
                 (?(v:form->bool).
                      (v:form->bool) psatisfies
                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                      (P:(form->bool)->bool) /\
                      (v:form->bool) HAS_SIZE (n:num)) /\
                 (!(m:num) 
                      (v:form->bool).
                      (m:num) < (n:num) /\
                      (v:form->bool) HAS_SIZE (m:num)
                      ==> ~
                      ((v:form->bool) psatisfies
                       (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                       (P:(form->bool)->bool))))
            ==> (?(c1:form->bool) 
                     (c2:form->bool) 
                     (p:form).
                     (c1:form->bool) IN (s:(form->bool)->bool) /\
                     (c2:form->bool) IN (s:(form->bool)->bool) /\
                     ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                      (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                     (p:form) IN (c1:form->bool) /\
                     (~~ :form->form) (p:form) IN (c2:form->bool) /\
                     ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                       (p:form)
                       (c1:form->bool)
                       (c2:form->bool) IN
                       (s:(form->bool)->bool))) [606]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") MP_TAC)),6,5,4,3,8,10,21,37,113;
            (?(n:num).
                 (?(v:form->bool).
                      (v:form->bool) psatisfies
                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                      (P:(form->bool)->bool) /\
                      (v:form->bool) HAS_SIZE (n:num)) /\
                 (!(m:num) 
                      (v:form->bool).
                      (m:num) < (n:num)
                      ==> ~
                      ((v:form->bool) psatisfies
                       (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                       (P:(form->bool)->bool) /\
                       (v:form->bool) HAS_SIZE (m:num))))
            ==> (?(c1:form->bool) 
                     (c2:form->bool) 
                     (p:form).
                     (c1:form->bool) IN (s:(form->bool)->bool) /\
                     (c2:form->bool) IN (s:(form->bool)->bool) /\
                     ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                      (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                     (p:form) IN (c1:form->bool) /\
                     (~~ :form->form) (p:form) IN (c2:form->bool) /\
                     ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                       (p:form)
                       (c1:form->bool)
                       (c2:form->bool) IN
                       (s:(form->bool)->bool))) [607]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a ==> ~(b /\\ c) <=> a /\\ c ==> ~b")]),6,5,4,3,8,10,21,37,606;
            (?(n:num).
                 (?(v:form->bool).
                      (v:form->bool) psatisfies
                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                      (P:(form->bool)->bool) /\
                      (v:form->bool) HAS_SIZE (n:num)) /\
                 (!(m:num).
                      (m:num) < (n:num)
                      ==> ~
                      (?(v:form->bool).
                        (v:form->bool) psatisfies
                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                        (P:(form->bool)->bool) /\
                        (v:form->bool) HAS_SIZE (m:num))))
            ==> (?(c1:form->bool) 
                     (c2:form->bool) 
                     (p:form).
                     (c1:form->bool) IN (s:(form->bool)->bool) /\
                     (c2:form->bool) IN (s:(form->bool)->bool) /\
                     ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                      (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                     (p:form) IN (c1:form->bool) /\
                     (~~ :form->form) (p:form) IN (c2:form->bool) /\
                     ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                       (p:form)
                       (c1:form->bool)
                       (c2:form->bool) IN
                       (s:(form->bool)->bool))) [608]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; RIGHT_IMP_FORALL_THM]),6,5,4,3,8,10,21,37,607;
            (?(n:num) (v:form->bool).
                 (v:form->bool) psatisfies
                 (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                 (P:(form->bool)->bool) /\
                 (v:form->bool) HAS_SIZE (n:num))
            ==> (?(c1:form->bool) 
                     (c2:form->bool) 
                     (p:form).
                     (c1:form->bool) IN (s:(form->bool)->bool) /\
                     (c2:form->bool) IN (s:(form->bool)->bool) /\
                     ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                      (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                     (p:form) IN (c1:form->bool) /\
                     (~~ :form->form) (p:form) IN (c2:form->bool) /\
                     ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                       (p:form)
                       (c1:form->bool)
                       (c2:form->bool) IN
                       (s:(form->bool)->bool))) [609]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),6,5,4,3,8,10,21,37,608;
            ?(c1:form->bool) 
                (c2:form->bool) 
                (p:form).
                (c1:form->bool) IN (s:(form->bool)->bool) /\
                (c2:form->bool) IN (s:(form->bool)->bool) /\
                ((allpositive:(form->bool)->bool) (c1:form->bool) \/
                 (allpositive:(form->bool)->bool) (c2:form->bool)) /\
                (p:form) IN (c1:form->bool) /\
                (~~ :form->form) (p:form) IN (c2:form->bool) /\
                ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                  (p:form)
                  (c1:form->bool)
                  (c2:form->bool) IN
                  (s:(form->bool)->bool)) [610]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?n v. v psatisfies (IMAGE interp P) /\\ v HAS_SIZE n") MP_TAC),6,5,4,3,8,10,21,37,112,609;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,37,610;
          ?(c1:form->bool) 
              (c2:form->bool) 
              (p:form).
              (c1:form->bool) IN (s:(form->bool)->bool) /\
              (c2:form->bool) IN (s:(form->bool)->bool) /\
              ((allpositive:(form->bool)->bool) (c1:form->bool) \/
               (allpositive:(form->bool)->bool) (c2:form->bool)) /\
              (p:form) IN (c1:form->bool) /\
              (~~ :form->form) (p:form) IN (c2:form->bool) /\
              ~((resolve:form->(form->bool)->(form->bool)->form->bool)
                (p:form)
                (c1:form->bool)
                (c2:form->bool) IN
                (s:(form->bool)->bool)) [611]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(N:(form->bool)->bool = {})") ASSUME_TAC),6,5,4,3,8,10,21,35,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,3,8,10,21,611;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(P:(form->bool)->bool = {})") ASSUME_TAC),6,5,4,3,8,10,19,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "N = {c | c IN s /\\ ~(allpositive c)}")),6,5,4,3,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "P = {c | c IN s /\\ allpositive c}")),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Inductive definition of *positive* propositional resolution.              *)
(* ------------------------------------------------------------------------- *)

let pposresproof_RULES,pposresproof_INDUCT,pposresproof_CASES =
 new_inductive_definition
  `(!cl. cl IN hyps ==> pposresproof hyps cl) /\
   (!p cl1 cl2.
       pposresproof hyps cl1 /\ pposresproof hyps cl2 /\
       (allpositive cl1 \/ allpositive cl2) /\
       p IN cl1 /\ ~~p IN cl2
      ==> pposresproof hyps (resolve p cl1 cl2))`;;

(* ------------------------------------------------------------------------- *)
(* Its completeness.                                                         *)
(* ------------------------------------------------------------------------- *)

let POSRESPROOF_FINITE = Miz3_inline.prove
 (`!hyps. FINITE hyps /\ (!cl. cl IN hyps ==> clause cl)
        ==> FINITE {cl | pposresproof hyps cl}`,
  ("@binding:Logic/positive.ml:314:4:POSRESPROOF_FINITE:0", {miz|forall hyps.
    FINITE hyps /\ (forall cl. cl IN hyps ==> clause cl)
    ==> FINITE {cl | pposresproof hyps cl}
proof
  let hyps be (form->bool)->bool;
  assume FINITE hyps /\ (forall cl. cl IN hyps ==> clause cl) [hyp];
  exists t. FINITE t /\ {cl | pposresproof hyps cl} SUBSET t [sufficient]
  proof
    take {t | t SUBSET UNIONS hyps};
    thus FINITE {t | t SUBSET UNIONS hyps}
    proof
      now [sufficient5]
        assume forall cl.
            cl IN hyps ==> FINITE cl /\ (forall p. p IN cl ==> literal p) [hyp2];
        thus FINITE (UNIONS hyps) by ASM_SIMP_TAC [FINITE_UNIONS], hyp, hyp2;
      end;
      FINITE (UNIONS hyps) [sufficient4] by RULE_ASSUM_TAC (REWRITE_RULE [clause]), hyp, sufficient5;
    qed by MATCH_MP_TAC FINITE_POWERSET, sufficient4;
    thus {cl | pposresproof hyps cl} SUBSET {t | t SUBSET UNIONS hyps}
    proof
      (forall cl. cl IN hyps ==> (forall x. x IN cl ==> x IN UNIONS hyps)) /\
      (forall p cl1 cl2.
           (forall x. x IN cl1 ==> x IN UNIONS hyps) /\
           (forall x. x IN cl2 ==> x IN UNIONS hyps) /\
           (allpositive cl1 \/ allpositive cl2) /\
           p IN cl1 /\
           ~~ p IN cl2
           ==> (forall x. x IN resolve p cl1 cl2 ==> x IN UNIONS hyps)) [sufficient3]
      proof
        thus forall cl. cl IN hyps ==> (forall x. x IN cl ==> x IN UNIONS hyps) by MESON_TAC [IN_UNIONS], hyp;
        thus forall p cl1 cl2.
            (forall x. x IN cl1 ==> x IN UNIONS hyps) /\
            (forall x. x IN cl2 ==> x IN UNIONS hyps) /\
            (allpositive cl1 \/ allpositive cl2) /\
            p IN cl1 /\
            ~~ p IN cl2
            ==> (forall x. x IN resolve p cl1 cl2 ==> x IN UNIONS hyps) by (REWRITE_TAC [resolve; IN_UNION; IN_DELETE] THEN MESON_TAC []), hyp;
      end;
      forall x.
          pposresproof hyps x ==> (forall x'. x' IN x ==> x' IN UNIONS hyps) [sufficient2] by MATCH_MP_TAC pposresproof_INDUCT, sufficient3;
    qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient2;
  end;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let PPOSRESPROOF_REFUTATION_COMPLETE_FINITE = Miz3_inline.prove
 (`FINITE hyps /\
   (!cl. cl IN hyps ==> clause cl) /\
   ~(psatisfiable {interp cl | cl IN hyps})
   ==> pposresproof hyps {}`,
  ("@binding:Logic/positive.ml:327:4:PPOSRESPROOF_REFUTATION_COMPLETE_FINITE:0", {miz|parameter hyps be (form->bool)->bool;
FINITE hyps /\
(forall cl. cl IN hyps ==> clause cl) /\
~psatisfiable {interp cl | cl IN hyps}
==> pposresproof hyps {}
proof
  assume FINITE hyps /\
  (forall cl. cl IN hyps ==> clause cl) /\
  ~psatisfiable {interp cl | cl IN hyps} [hyp];
  FINITE {cl | pposresproof hyps cl} ==> pposresproof hyps {} [sufficient2]
  proof
    assume FINITE {cl | pposresproof hyps cl} [hyp2];
    ~psatisfiable (IMAGE interp {cl | pposresproof hyps cl}) [fact]
    proof
      {interp cl | cl IN hyps} SUBSET
      IMAGE interp {cl | pposresproof hyps cl} [sufficient11] by (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC [pposresproof_RULES]), hyp, hyp2;
      psatisfiable (IMAGE interp {cl | pposresproof hyps cl})
      ==> psatisfiable {interp cl | cl IN hyps} [sufficient10] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] PSATISFIABLE_MONO), sufficient11;
      ~psatisfiable {interp cl | cl IN hyps}
      ==> ~psatisfiable (IMAGE interp {cl | pposresproof hyps cl}) [sufficient9] by REWRITE_TAC [TAUT `~a ==> ~b <=> b ==> a`], sufficient10;
    qed by MATCH_MP_TAC, sufficient9, hyp;
    ~(exists c1 c2 p.
          pposresproof hyps c1 /\
          pposresproof hyps c2 /\
          (allpositive c1 \/ allpositive c2) /\
          p IN c1 /\
          ~~ p IN c2 /\
          ~pposresproof hyps (resolve p c1 c2)) /\
    (forall c. pposresproof hyps c ==> clause c) [sufficient7]
    proof
      thus ~(exists c1 c2 p.
            pposresproof hyps c1 /\
            pposresproof hyps c2 /\
            (allpositive c1 \/ allpositive c2) /\
            p IN c1 /\
            ~~ p IN c2 /\
            ~pposresproof hyps (resolve p c1 c2)) by MESON_TAC [pposresproof_RULES], hyp, hyp2, fact;
      thus forall c. pposresproof hyps c ==> clause c
      proof
        (forall cl. cl IN hyps ==> clause cl) /\
        (forall p cl1 cl2.
             clause cl1 /\
             clause cl2 /\
             (allpositive cl1 \/ allpositive cl2) /\
             p IN cl1 /\
             ~~ p IN cl2
             ==> clause (resolve p cl1 cl2)) [sufficient8] by ASM_SIMP_TAC [RESOLVE_CLAUSE], hyp;
      qed by MATCH_MP_TAC pposresproof_INDUCT, sufficient8;
    end;
    ((forall c. pposresproof hyps c ==> clause c) /\ ~pposresproof hyps {}
     ==> (exists c1 c2 p.
              pposresproof hyps c1 /\
              pposresproof hyps c2 /\
              (allpositive c1 \/ allpositive c2) /\
              p IN c1 /\
              ~~ p IN c2 /\
              ~pposresproof hyps (resolve p c1 c2)))
    ==> pposresproof hyps {} [sufficient6] by MATCH_MP_TAC (TAUT `~c /\ a ==> (a /\ ~b ==> c) ==> b`), sufficient7;
    ((forall c. c IN {cl | pposresproof hyps cl} ==> clause c) /\
     ~({} IN {cl | pposresproof hyps cl})
     ==> (exists c1 c2 p.
              c1 IN {cl | pposresproof hyps cl} /\
              c2 IN {cl | pposresproof hyps cl} /\
              (allpositive c1 \/ allpositive c2) /\
              p IN c1 /\
              ~~ p IN c2 /\
              ~(resolve p c1 c2 IN {cl | pposresproof hyps cl})))
    ==> pposresproof hyps {} [sufficient5] by REWRITE_TAC [IN_ELIM_THM], sufficient6;
    ((forall c. c IN {cl | pposresproof hyps cl} ==> clause c) /\
     ~psatisfiable (IMAGE interp {cl | pposresproof hyps cl}) /\
     ~({} IN {cl | pposresproof hyps cl})
     ==> (exists c1 c2 p.
              c1 IN {cl | pposresproof hyps cl} /\
              c2 IN {cl | pposresproof hyps cl} /\
              (allpositive c1 \/ allpositive c2) /\
              p IN c1 /\
              ~~ p IN c2 /\
              ~(resolve p c1 c2 IN {cl | pposresproof hyps cl})))
    ==> pposresproof hyps {} [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, fact, sufficient5;
    (FINITE {cl | pposresproof hyps cl} /\
     (forall c. c IN {cl | pposresproof hyps cl} ==> clause c) /\
     ~psatisfiable (IMAGE interp {cl | pposresproof hyps cl}) /\
     ~({} IN {cl | pposresproof hyps cl})
     ==> (exists c1 c2 p.
              c1 IN {cl | pposresproof hyps cl} /\
              c2 IN {cl | pposresproof hyps cl} /\
              (allpositive c1 \/ allpositive c2) /\
              p IN c1 /\
              ~~ p IN c2 /\
              ~(resolve p c1 c2 IN {cl | pposresproof hyps cl})))
    ==> pposresproof hyps {} [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
  qed by MP_TAC (SPEC `{cl | pposresproof hyps cl}` PRESOLUTION_LEMMA), hyp, hyp2, sufficient3;
  (FINITE hyps /\ (forall cl. cl IN hyps ==> clause cl)
   ==> FINITE {cl | pposresproof hyps cl})
  ==> pposresproof hyps {} [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC `hyps:(form->bool)->bool` POSRESPROOF_FINITE), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lift to the non-finite case by compactness.                               *)
(* ------------------------------------------------------------------------- *)

let PPOSRESPROOF_MONO = Miz3_inline.prove
 (`!hyps1 hyps2 c.
        pposresproof hyps1 c /\ hyps1 SUBSET hyps2 ==> pposresproof hyps2 c`,
  ("@binding:Logic/positive.ml:354:4:PPOSRESPROOF_MONO:0", {miz|forall hyps1 hyps2 c.
    pposresproof hyps1 c /\ hyps1 SUBSET hyps2 ==> pposresproof hyps2 c
proof
  let hyps1 be (form->bool)->bool;
  (forall cl.
       cl IN hyps1
       ==> (forall hyps2. hyps1 SUBSET hyps2 ==> pposresproof hyps2 cl)) /\
  (forall p cl1 cl2.
       (forall hyps2. hyps1 SUBSET hyps2 ==> pposresproof hyps2 cl1) /\
       (forall hyps2. hyps1 SUBSET hyps2 ==> pposresproof hyps2 cl2) /\
       (allpositive cl1 \/ allpositive cl2) /\
       p IN cl1 /\
       ~~ p IN cl2
       ==> (forall hyps2.
                hyps1 SUBSET hyps2
                ==> pposresproof hyps2 (resolve p cl1 cl2))) [sufficient3] by MESON_TAC [pposresproof_RULES; SUBSET];
  forall c.
      pposresproof hyps1 c
      ==> (forall hyps2. hyps1 SUBSET hyps2 ==> pposresproof hyps2 c) [sufficient2] by MATCH_MP_TAC pposresproof_INDUCT, sufficient3;
  forall c hyps2.
      pposresproof hyps1 c /\ hyps1 SUBSET hyps2 ==> pposresproof hyps2 c [sufficient] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient2;
qed by GEN_REWRITE_TAC I [SWAP_FORALL_THM], sufficient;
|miz}));;

let PPOSRESPROOF_REFUTATION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\
   ~(psatisfiable {interp cl | cl IN hyps})
   ==> pposresproof hyps {}`,
  ("@binding:Logic/positive.ml:362:4:PPOSRESPROOF_REFUTATION_COMPLETE:0", {miz|parameter hyps be (form->bool)->bool;
(forall cl. cl IN hyps ==> clause cl) /\
~psatisfiable {interp cl | cl IN hyps}
==> pposresproof hyps {}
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
    thus exists hyps1. pposresproof hyps1 {} /\ hyps1 SUBSET hyps
    proof
      exists h. FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h} [first]
      proof
        FINITE t /\ t SUBSET IMAGE interp hyps [sufficient5] by ASM_REWRITE_TAC [GSYM IMAGE_CLAUSE], hyp2, hyp3;
        exists h. FINITE h /\ h SUBSET hyps /\ t SUBSET IMAGE interp h [sufficient4] by MATCH_MP_TAC FINITE_SUBSET_IMAGE_IMP, sufficient5;
      qed by REWRITE_TAC [IMAGE_CLAUSE], sufficient4;
      (exists h. FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h})
      ==> (exists hyps1. pposresproof hyps1 {} /\ hyps1 SUBSET hyps) [second]
      proof
        forall h.
            FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h}
            ==> pposresproof h {} [sufficient7]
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
        qed by MATCH_MP_TAC PPOSRESPROOF_REFUTATION_COMPLETE_FINITE, sufficient8;
        forall h.
            FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h}
            ==> pposresproof h {} /\ h SUBSET hyps [sufficient6] by SIMP_TAC [], part, part2, hyp2, hyp3, hyp4, sufficient7;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient6;
    qed by SUBGOAL_THEN
      `?h. FINITE h /\ h SUBSET hyps /\ t SUBSET {interp cl | cl IN h}`
      MP_TAC, part, part2, hyp2, hyp3, hyp4, first, second;
  end;
  (exists t.
       FINITE t /\ t SUBSET {interp cl | cl IN hyps} /\ ~psatisfiable t)
  ==> (exists hyps1. pposresproof hyps1 {} /\ hyps1 SUBSET hyps) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `t:form->bool` STRIP_ASSUME_TAC), part, part2, sufficient3;
  exists hyps1. pposresproof hyps1 {} /\ hyps1 SUBSET hyps [sufficient] by MATCH_MP_TAC, sufficient2, fact;
qed by MATCH_MP_TAC PPOSRESPROOF_MONO, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Generalization to semantic resolution at the propositional level.         *)
(* ------------------------------------------------------------------------- *)

let psemresproof_RULES,psemresproof_INDUCT,psemresproof_CASES =
 new_inductive_definition
  `(!cl. cl IN hyps ==> psemresproof v hyps cl) /\
   (!p cl1 cl2.
       psemresproof v hyps cl1 /\ psemresproof v hyps cl2 /\
       (~pholds v (interp cl1) \/ ~pholds v (interp cl2)) /\
       p IN cl1 /\ ~~p IN cl2
      ==> psemresproof v hyps (resolve p cl1 cl2))`;;

(* ------------------------------------------------------------------------- *)
(* Proof by propositional variable flipping.                                 *)
(* ------------------------------------------------------------------------- *)

let propflip = new_definition
 `propflip w p = if (negative p = pholds w p) then p else ~~p`;;

let PHOLDS_LITERAL_PROPFLIP = Miz3_inline.prove
 (`!p w. literal(p) ==> (pholds w p <=> pholds (\x. F) (propflip w p))`,
  ("@binding:Logic/positive.ml:402:4:PHOLDS_LITERAL_PROPFLIP:0", {miz|!p w. literal p ==> pholds w p = pholds (\x. F) (propflip w p) [1]
proof
  !q l w p. p = Atom q l ==> pholds w p = pholds (\x. F) (propflip w p) [2]
  proof
    let q be num;
    let l be (term)list;
    let w be form->bool;
    let p be form;
    assume p = Atom q l [3];
    ~w (Atom q l) ==> w (Atom q l) = pholds (\x. F) (Atom q l) [4]
    proof
      assume ~w (Atom q l) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS]),3,5;
    w (Atom q l) ==> T = pholds (\x. F) (~~ (Atom q l)) [6]
    proof
      assume w (Atom q l) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS]),3,7;
    w (Atom q l) =
    pholds (\x. F) (if ~w (Atom q l) then Atom q l else ~~ (Atom q l)) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,6;
    w (Atom q l) =
    pholds (\x. F)
    (if negative (Atom q l) = w (Atom q l) then Atom q l else ~~ (Atom q l)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM]),3,8;
    pholds w (Atom q l) =
    pholds (\x. F)
    (if negative (Atom q l) = pholds w (Atom q l)
     then Atom q l
     else ~~ (Atom q l)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PHOLDS]),3,9;
    pholds w (Atom q l) = pholds (\x. F) (propflip w (Atom q l)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [propflip]),3,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,11;
  !q p q' l w.
      p = Not q
      ==> q = Atom q' l
      ==> pholds w p = pholds (\x. F) (propflip w p) [12]
  proof
    let q p be form;
    let q' be num;
    let l be (term)list;
    let w be form->bool;
    assume p = Not q [13];
    assume q = Atom q' l [14];
    ~w (Atom q' l) ==> T = pholds (\x. F) (Not (Atom q' l)) [15]
    proof
      assume ~w (Atom q' l) [16];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS]),14,13,16;
    w (Atom q' l) ==> ~T = pholds (\x. F) (~~ (Not (Atom q' l))) [17]
    proof
      assume w (Atom q' l) [18];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS]),14,13,18;
    ~w (Atom q' l) =
    pholds (\x. F)
    (if ~w (Atom q' l) then Not (Atom q' l) else ~~ (Not (Atom q' l))) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),14,13,15,17;
    ~w (Atom q' l) =
    pholds (\x. F)
    (if negative (Not (Atom q' l)) = ~w (Atom q' l)
     then Not (Atom q' l)
     else ~~ (Not (Atom q' l))) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM]),14,13,19;
    pholds w (Not (Atom q' l)) =
    pholds (\x. F)
    (if negative (Not (Atom q' l)) = pholds w (Not (Atom q' l))
     then Not (Atom q' l)
     else ~~ (Not (Atom q' l))) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PHOLDS]),14,13,20;
    pholds w (Not (Atom q' l)) = pholds (\x. F) (propflip w (Not (Atom q' l))) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [propflip]),14,13,21;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),14,13,22;
  !p w.
      (?q l. p = Atom q l) \/ (?q. (?q' l. q = Atom q' l) /\ p = Not q)
      ==> pholds w p = pholds (\x. F) (propflip w p) [23]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [literal; ATOM]),23;
|miz}));;

let PROPFLIP_INVOLUTE = Miz3_inline.prove
 (`!w p. literal p ==> (propflip w (propflip w p) = p)`,
  ("@binding:Logic/positive.ml:409:4:PROPFLIP_INVOLUTE:0", {miz|forall w p. literal p ==> propflip w (propflip w p) = p
proof
  forall w p.
      (exists q l. p = Atom q l) \/
      (exists q. (exists q' l. q = Atom q' l) /\ p = Not q)
      ==> propflip w (propflip w p) = p [sufficient]
  proof
    now [first]
      let q be num;
      let l be (term)list;
      let w be form->bool;
      let p be form;
      assume p = Atom q l [hyp];
      thus propflip w (propflip w p) = p
      proof
        propflip w (propflip w (Atom q l)) = Atom q l [sufficient2]
        proof
          (if negative
              (if negative (Atom q l) <=> pholds w (Atom q l)
               then Atom q l
               else ~~ (Atom q l)) <=>
              pholds w
              (if negative (Atom q l) <=> pholds w (Atom q l)
               then Atom q l
               else ~~ (Atom q l))
           then if negative (Atom q l) <=> pholds w (Atom q l)
                then Atom q l
                else ~~ (Atom q l)
           else ~~
                (if negative (Atom q l) <=> pholds w (Atom q l)
                 then Atom q l
                 else ~~ (Atom q l))) =
          Atom q l [sufficient3]
          proof
            (if negative
                (if negative (Atom q l) <=> w (Atom q l)
                 then Atom q l
                 else ~~ (Atom q l)) <=>
                pholds w
                (if negative (Atom q l) <=> w (Atom q l)
                 then Atom q l
                 else ~~ (Atom q l))
             then if negative (Atom q l) <=> w (Atom q l)
                  then Atom q l
                  else ~~ (Atom q l)
             else ~~
                  (if negative (Atom q l) <=> w (Atom q l)
                   then Atom q l
                   else ~~ (Atom q l))) =
            Atom q l [sufficient4]
            proof
              (if negative (if ~w (Atom q l) then Atom q l else ~~ (Atom q l)) <=>
                  pholds w (if ~w (Atom q l) then Atom q l else ~~ (Atom q l))
               then if ~w (Atom q l) then Atom q l else ~~ (Atom q l)
               else ~~ (if ~w (Atom q l) then Atom q l else ~~ (Atom q l))) =
              Atom q l [sufficient5]
              proof
                cases;
                suppose w (Atom q l) [case_hyp];
                qed by (ASM_REWRITE_TAC [negate; NOT_NEGATIVE_ATOM; NEGATIVE_NOT; PHOLDS] THEN REWRITE_TAC [Not_DEF; form_INJ; SELECT_REFL]), hyp, case_hyp;
                suppose ~w (Atom q l) [case_hyp2];
                qed by ASM_REWRITE_TAC [negate; NOT_NEGATIVE_ATOM; NEGATIVE_NOT; PHOLDS], case_hyp2;
              end;
            qed by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM], sufficient5;
          qed by REWRITE_TAC [PHOLDS], sufficient4;
        qed by REWRITE_TAC [propflip], sufficient3;
      qed by ASM_REWRITE_TAC [], hyp, sufficient2;
    end;
    now [second]
      let q p be form;
      let q' be num;
      let l be (term)list;
      let w be form->bool;
      assume q = Atom q' l [hyp2];
      assume p = Not q [hyp3];
      thus propflip w (propflip w p) = p
      proof
        propflip w (propflip w (Not (Atom q' l))) = Not (Atom q' l) [sufficient6]
        proof
          (if negative
              (if negative (Not (Atom q' l)) <=> pholds w (Not (Atom q' l))
               then Not (Atom q' l)
               else ~~ (Not (Atom q' l))) <=>
              pholds w
              (if negative (Not (Atom q' l)) <=> pholds w (Not (Atom q' l))
               then Not (Atom q' l)
               else ~~ (Not (Atom q' l)))
           then if negative (Not (Atom q' l)) <=> pholds w (Not (Atom q' l))
                then Not (Atom q' l)
                else ~~ (Not (Atom q' l))
           else ~~
                (if negative (Not (Atom q' l)) <=> pholds w (Not (Atom q' l))
                 then Not (Atom q' l)
                 else ~~ (Not (Atom q' l)))) =
          Not (Atom q' l) [sufficient7]
          proof
            (if negative
                (if negative (Not (Atom q' l)) <=> ~w (Atom q' l)
                 then Not (Atom q' l)
                 else ~~ (Not (Atom q' l))) <=>
                pholds w
                (if negative (Not (Atom q' l)) <=> ~w (Atom q' l)
                 then Not (Atom q' l)
                 else ~~ (Not (Atom q' l)))
             then if negative (Not (Atom q' l)) <=> ~w (Atom q' l)
                  then Not (Atom q' l)
                  else ~~ (Not (Atom q' l))
             else ~~
                  (if negative (Not (Atom q' l)) <=> ~w (Atom q' l)
                   then Not (Atom q' l)
                   else ~~ (Not (Atom q' l)))) =
            Not (Atom q' l) [sufficient8]
            proof
              (if negative
                  (if ~w (Atom q' l) then Not (Atom q' l) else ~~ (Not (Atom q' l))) <=>
                  pholds w
                  (if ~w (Atom q' l) then Not (Atom q' l) else ~~ (Not (Atom q' l)))
               then if ~w (Atom q' l) then Not (Atom q' l) else ~~ (Not (Atom q' l))
               else ~~
                    (if ~w (Atom q' l) then Not (Atom q' l) else ~~ (Not (Atom q' l)))) =
              Not (Atom q' l) [sufficient9]
              proof
                cases;
                suppose w (Atom q' l) [case_hyp3];
                  (if negative (@q. Not q = Not (Atom q' l)) <=>
                      pholds w (@q. Not q = Not (Atom q' l))
                   then @q. Not q = Not (Atom q' l)
                   else if negative (@q. Not q = Not (Atom q' l))
                        then @q. Not q = (@q. Not q = Not (Atom q' l))
                        else Not (@q. Not q = Not (Atom q' l))) =
                  Not (Atom q' l) [sufficient10] by (REWRITE_TAC [Not_DEF; form_INJ; SELECT_REFL] THEN ASM_REWRITE_TAC [NOT_NEGATIVE_ATOM; PHOLDS]), hyp2, hyp3, case_hyp3;
                qed by ASM_REWRITE_TAC [negate; NOT_NEGATIVE_ATOM; NEGATIVE_NOT; PHOLDS], hyp2, hyp3, case_hyp3, sufficient10;
                suppose ~w (Atom q' l) [case_hyp4];
                qed by ASM_REWRITE_TAC [negate; NOT_NEGATIVE_ATOM; NEGATIVE_NOT; PHOLDS], case_hyp4;
              end;
            qed by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM], sufficient9;
          qed by REWRITE_TAC [PHOLDS], sufficient8;
        qed by REWRITE_TAC [propflip], sufficient7;
      qed by ASM_REWRITE_TAC [], hyp2, hyp3, sufficient6;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [literal; ATOM], sufficient;
|miz}));;

let PROPFLIP_INJ = Miz3_inline.prove
 (`!w p q. literal p /\ literal q /\ (propflip w p = propflip w q)
           ==> (p = q)`,
  ("@binding:Logic/positive.ml:422:4:PROPFLIP_INJ:0", {miz|forall w p q.
    literal p /\ literal q /\ propflip w p = propflip w q ==> p = q by MESON_TAC [PROPFLIP_INVOLUTE];
|miz}));;

let PROPFLIP_NEGATE = Miz3_inline.prove
 (`!w p. literal p ==> (propflip w (~~p) = ~~(propflip w p))`,
  ("@binding:Logic/positive.ml:427:4:PROPFLIP_NEGATE:0", {miz|forall w p. literal p ==> propflip w (~~ p) = ~~ (propflip w p)
proof
  now [first]
    let q be num;
    let l be (term)list;
    let w be form->bool;
    let p be form;
    assume p = Atom q l [hyp];
    thus propflip w (~~ p) = ~~ (propflip w p)
    proof
      Not (Atom q l) = ~~ (if true then Atom q l else Not (Atom q l)) [first2] by SIMP_TAC [NEGATE_ATOM; atom; NEGATE_NEG];
      Atom q l = ~~ (if ~true then Atom q l else Not (Atom q l)) [second] by SIMP_TAC [NEGATE_ATOM; atom; NEGATE_NEG];
      (if ~w (Atom q l) then Not (Atom q l) else Atom q l) =
      ~~ (if ~w (Atom q l) then Atom q l else Not (Atom q l)) [sufficient8] by COND_CASES_TAC, hyp, first2, second;
      (if ~w (Atom q l) then Not (Atom q l) else ~~ (Not (Atom q l))) =
      ~~ (if ~w (Atom q l) then Atom q l else Not (Atom q l)) [sufficient7] by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM; NEGATE_NEG], sufficient8;
      (if negative (Not (Atom q l)) <=> pholds w (Not (Atom q l))
       then Not (Atom q l)
       else ~~ (Not (Atom q l))) =
      ~~ (if ~w (Atom q l) then Atom q l else Not (Atom q l)) [sufficient6] by REWRITE_TAC [PHOLDS; NEGATIVE_NOT], sufficient7;
      (if negative (~~ (Atom q l)) <=> pholds w (~~ (Atom q l))
       then ~~ (Atom q l)
       else ~~ (~~ (Atom q l))) =
      ~~ (if ~w (Atom q l) then Atom q l else ~~ (Atom q l)) [sufficient5] by SIMP_TAC [NEGATE_ATOM; atom], hyp, sufficient6;
      (if negative (~~ (Atom q l)) <=> pholds w (~~ (Atom q l))
       then ~~ (Atom q l)
       else ~~ (~~ (Atom q l))) =
      ~~
      (if negative (Atom q l) <=> w (Atom q l)
       then Atom q l
       else ~~ (Atom q l)) [sufficient4] by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM; NEGATE_NEG], sufficient5;
      (if negative (~~ (Atom q l)) <=> pholds w (~~ (Atom q l))
       then ~~ (Atom q l)
       else ~~ (~~ (Atom q l))) =
      ~~
      (if negative (Atom q l) <=> pholds w (Atom q l)
       then Atom q l
       else ~~ (Atom q l)) [sufficient3] by REWRITE_TAC [PHOLDS], sufficient4;
      propflip w (~~ (Atom q l)) = ~~ (propflip w (Atom q l)) [sufficient2] by REWRITE_TAC [propflip], sufficient3;
    qed by ASM_REWRITE_TAC [], hyp, sufficient2;
  end;
  now [second2]
    let q p be form;
    let q' be num;
    let l be (term)list;
    let w be form->bool;
    assume q = Atom q' l [hyp4];
    assume p = Not q [hyp5];
    thus propflip w (~~ p) = ~~ (propflip w p)
    proof
      Atom q' l = ~~ (if true then Not (Atom q' l) else Atom q' l) [first3] by SIMP_TAC [NEGATE_ATOM; atom; NEGATE_NEG];
      Not (Atom q' l) = ~~ (if ~true then Not (Atom q' l) else Atom q' l) [second3] by SIMP_TAC [NEGATE_ATOM; atom; NEGATE_NEG];
      (if ~w (Atom q' l) then Atom q' l else Not (Atom q' l)) =
      ~~ (if ~w (Atom q' l) then Not (Atom q' l) else Atom q' l) [sufficient14] by COND_CASES_TAC, hyp4, hyp5, first3, second3;
      (if ~pholds w (Atom q' l) then Atom q' l else Not (Atom q' l)) =
      ~~ (if ~w (Atom q' l) then Not (Atom q' l) else Atom q' l) [sufficient13] by REWRITE_TAC [PHOLDS; NEGATIVE_NOT], sufficient14;
      (if ~pholds w (Atom q' l) then Atom q' l else ~~ (Atom q' l)) =
      ~~ (if ~w (Atom q' l) then Not (Atom q' l) else Atom q' l) [sufficient12] by SIMP_TAC [NEGATE_ATOM; atom], hyp4, hyp5, sufficient13;
      (if negative (~~ (Not (Atom q' l))) <=> pholds w (~~ (Not (Atom q' l)))
       then ~~ (Not (Atom q' l))
       else ~~ (~~ (Not (Atom q' l)))) =
      ~~
      (if negative (Not (Atom q' l)) <=> ~w (Atom q' l)
       then Not (Atom q' l)
       else ~~ (Not (Atom q' l))) [sufficient11] by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM; NEGATE_NEG], sufficient12;
      (if negative (~~ (Not (Atom q' l))) <=> pholds w (~~ (Not (Atom q' l)))
       then ~~ (Not (Atom q' l))
       else ~~ (~~ (Not (Atom q' l)))) =
      ~~
      (if negative (Not (Atom q' l)) <=> pholds w (Not (Atom q' l))
       then Not (Atom q' l)
       else ~~ (Not (Atom q' l))) [sufficient10] by REWRITE_TAC [PHOLDS], sufficient11;
      propflip w (~~ (Not (Atom q' l))) = ~~ (propflip w (Not (Atom q' l))) [sufficient9] by REWRITE_TAC [propflip], sufficient10;
    qed by ASM_REWRITE_TAC [], hyp4, hyp5, sufficient9;
  end;
  forall w p.
      (exists q l. p = Atom q l) \/
      (exists q. (exists q' l. q = Atom q' l) /\ p = Not q)
      ==> propflip w (~~ p) = ~~ (propflip w p) [sufficient] by REPEAT STRIP_TAC, first, second2;
qed by REWRITE_TAC [literal; ATOM], sufficient;
|miz}));;

let PROPFLIP_RESOLVE = Miz3_inline.prove
 (`!cl1 cl2 p w.
     clause cl1 /\ clause cl2 /\ p IN cl1
     ==> (IMAGE (propflip w) (resolve p cl1 cl2) =
          resolve (propflip w p)
                  (IMAGE (propflip w) cl1) (IMAGE (propflip w) cl2))`,
  ("@binding:Logic/positive.ml:437:4:PROPFLIP_RESOLVE:0", {miz|forall cl1 cl2 p w.
    clause cl1 /\ clause cl2 /\ p IN cl1
    ==> IMAGE (propflip w) (resolve p cl1 cl2) =
        resolve (propflip w p) (IMAGE (propflip w) cl1)
        (IMAGE (propflip w) cl2)
proof
  let cl1 cl2 be form->bool;
  let p be form;
  let w be form->bool;
  assume clause cl1 /\ clause cl2 /\ p IN cl1 [hyp];
  IMAGE (propflip w) (cl1 DELETE p) =
  IMAGE (propflip w) cl1 DELETE propflip w p [first] by then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (thenl_
                      (then_
                         (then_ (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_DELETE])
                            (X_GEN_TAC `q:form`)) EQ_TAC)
                      [ALL_TAC; ASM_MESON_TAC [PROPFLIP_NEGATE; clause]])
                   (REWRITE_TAC [LEFT_AND_EXISTS_THM]))
                (MATCH_MP_TAC MONO_EXISTS)) (X_GEN_TAC `r:form`))
          STRIP_TAC) (ASM_REWRITE_TAC []))
    (ASM_MESON_TAC [PROPFLIP_INJ; clause; PROPFLIP_NEGATE; NEGATE_LITERAL]), hyp;
  IMAGE (propflip w) (cl2 DELETE ~~ p) =
  IMAGE (propflip w) cl2 DELETE ~~ (propflip w p) [second] by then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (thenl_
                      (then_
                         (then_ (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_DELETE])
                            (X_GEN_TAC `q:form`)) EQ_TAC)
                      [ALL_TAC; ASM_MESON_TAC [PROPFLIP_NEGATE; clause]])
                   (REWRITE_TAC [LEFT_AND_EXISTS_THM]))
                (MATCH_MP_TAC MONO_EXISTS)) (X_GEN_TAC `r:form`))
          STRIP_TAC) (ASM_REWRITE_TAC []))
    (ASM_MESON_TAC [PROPFLIP_INJ; clause; PROPFLIP_NEGATE; NEGATE_LITERAL]), hyp;
  IMAGE (propflip w) (cl1 DELETE p) UNION
  IMAGE (propflip w) (cl2 DELETE ~~ p) =
  IMAGE (propflip w) cl1 DELETE propflip w p UNION
  IMAGE (propflip w) cl2 DELETE ~~ (propflip w p) [sufficient] by BINOP_TAC, hyp, first, second;
qed by REWRITE_TAC [resolve; IMAGE_UNION], sufficient;
|miz}));;

let PPOSRESPROOF_CLAUSE = Miz3_inline.prove
 (`!hyps. (!c. c IN hyps ==> clause c)
          ==> !c. pposresproof hyps c ==> clause c`,
  ("@binding:Logic/positive.ml:452:4:PPOSRESPROOF_CLAUSE:0", {miz|forall hyps.
    (forall c. c IN hyps ==> clause c)
    ==> (forall c. pposresproof hyps c ==> clause c)
proof
  let hyps be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c [hyp];
  (forall cl. cl IN hyps ==> clause cl) /\
  (forall p cl1 cl2.
       clause cl1 /\
       clause cl2 /\
       (allpositive cl1 \/ allpositive cl2) /\
       p IN cl1 /\
       ~~ p IN cl2
       ==> clause (resolve p cl1 cl2)) [sufficient] by ASM_SIMP_TAC [RESOLVE_CLAUSE], hyp;
qed by MATCH_MP_TAC pposresproof_INDUCT, sufficient;
|miz}));;

let PSEMRESPROOF_CLAUSE = Miz3_inline.prove
 (`!hyps w. (!c. c IN hyps ==> clause c)
            ==> !c. psemresproof w hyps c ==> clause c`,
  ("@binding:Logic/positive.ml:458:4:PSEMRESPROOF_CLAUSE:0", {miz|forall hyps w.
    (forall c. c IN hyps ==> clause c)
    ==> (forall c. psemresproof w hyps c ==> clause c)
proof
  let hyps be (form->bool)->bool;
  let w be form->bool;
  assume forall c. c IN hyps ==> clause c [hyp];
  (forall cl. cl IN hyps ==> clause cl) /\
  (forall p cl1 cl2.
       clause cl1 /\
       clause cl2 /\
       (~pholds w (interp cl1) \/ ~pholds w (interp cl2)) /\
       p IN cl1 /\
       ~~ p IN cl2
       ==> clause (resolve p cl1 cl2)) [sufficient] by ASM_SIMP_TAC [RESOLVE_CLAUSE], hyp;
qed by MATCH_MP_TAC psemresproof_INDUCT, sufficient;
|miz}));;

let LITERAL_PROPFLIP = Miz3_inline.prove
 (`!p w. literal p ==> literal (propflip w p)`,
  ("@binding:Logic/positive.ml:464:4:LITERAL_PROPFLIP:0", {miz|!p w. literal p ==> literal (propflip w p) [1]
proof
  !w p. literal p ==> literal (propflip w p) [2]
  proof
    let w be form->bool;
    let p be form;
    negative p = pholds w p ==> literal p ==> literal p [3]
    proof
      assume negative p = pholds w p [4];
    qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [NEGATE_LITERAL]),4;
    ~(negative p = pholds w p) ==> literal p ==> literal (~~ p) [5]
    proof
      assume ~(negative p = pholds w p) [6];
    qed by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [NEGATE_LITERAL]),6;
    literal p ==> literal (if negative p = pholds w p then p else ~~ p) [7]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [propflip]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CLAUSE_IMAGE_PROPFLIP = Miz3_inline.prove
 (`!cl w. clause cl ==> clause (IMAGE (propflip w) cl)`,
  ("@binding:Logic/positive.ml:469:4:CLAUSE_IMAGE_PROPFLIP:0", {miz|!(cl:form->bool) (w:form->bool).
    (clause:(form->bool)->bool) (cl:form->bool)
    ==> (clause:(form->bool)->bool)
        ((IMAGE:(form->form)->(form->bool)->form->bool)
         ((propflip:(form->bool)->form->form) (w:form->bool))
        (cl:form->bool)) [1]
proof
  !(cl:form->bool) (w:form->bool).
      (FINITE:(form->bool)->bool) (cl:form->bool) /\
      (!(p:form).
           (p:form) IN (cl:form->bool)
           ==> (literal:form->bool) (p:form))
      ==> (!(p:form).
               (p:form) IN
               (IMAGE:(form->form)->(form->bool)->form->bool)
               ((propflip:(form->bool)->form->form) (w:form->bool))
               (cl:form->bool)
               ==> (literal:form->bool) (p:form)) [2]
    by MESON_TAC [LITERAL_PROPFLIP; IN_IMAGE];
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [clause; FINITE_IMAGE]),2;
|miz}));;

let PHOLDS_LITERAL_PROPFLIP_SAME = Miz3_inline.prove
 (`!p w. literal(p) ==> (pholds w (propflip w p) <=> ~(positive p))`,
  ("@binding:Logic/positive.ml:474:4:PHOLDS_LITERAL_PROPFLIP_SAME:0", {miz|forall p w. literal p ==> (pholds w (propflip w p) <=> ~positive p)
proof
  now [first]
    let q be num;
    let l be (term)list;
    let w be form->bool;
    let p be form;
    assume p = Atom q l [hyp];
    thus pholds w (propflip w p) <=> ~positive p
    proof
      now [first2]
        assume ~w (Atom q l) [hyp2];
        thus ~pholds w (Atom q l) by ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS], hyp2;
      end;
      now [second]
        assume w (Atom q l) [hyp3];
        thus ~pholds w (~~ (Atom q l)) by ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS], hyp3;
      end;
      ~pholds w (if ~w (Atom q l) then Atom q l else ~~ (Atom q l)) [sufficient5] by COND_CASES_TAC, hyp, first2, second;
      pholds w
      (if negative (Atom q l) <=> w (Atom q l)
       then Atom q l
       else ~~ (Atom q l)) <=>
      ~positive (Atom q l) [sufficient4] by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM; positive], sufficient5;
      pholds w
      (if negative (Atom q l) <=> pholds w (Atom q l)
       then Atom q l
       else ~~ (Atom q l)) <=>
      ~positive (Atom q l) [sufficient3] by REWRITE_TAC [PHOLDS], sufficient4;
      pholds w (propflip w (Atom q l)) <=> ~positive (Atom q l) [sufficient2] by REWRITE_TAC [propflip], sufficient3;
    qed by ASM_REWRITE_TAC [], hyp, sufficient2;
  end;
  now [second2]
    let q p be form;
    let q' be num;
    let l be (term)list;
    let w be form->bool;
    assume q = Atom q' l [hyp4];
    assume p = Not q [hyp5];
    thus pholds w (propflip w p) <=> ~positive p
    proof
      now [first3]
        assume ~w (Atom q' l) [hyp6];
        thus pholds w (Not (Atom q' l)) by ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS], hyp6;
      end;
      now [second3]
        assume w (Atom q' l) [hyp7];
        thus pholds w (~~ (Not (Atom q' l))) by ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS], hyp7;
      end;
      pholds w
      (if ~w (Atom q' l) then Not (Atom q' l) else ~~ (Not (Atom q' l))) [sufficient9] by COND_CASES_TAC, hyp4, hyp5, first3, second3;
      pholds w
      (if negative (Not (Atom q' l)) <=> ~w (Atom q' l)
       then Not (Atom q' l)
       else ~~ (Not (Atom q' l))) <=>
      ~positive (Not (Atom q' l)) [sufficient8] by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM; positive], sufficient9;
      pholds w
      (if negative (Not (Atom q' l)) <=> pholds w (Not (Atom q' l))
       then Not (Atom q' l)
       else ~~ (Not (Atom q' l))) <=>
      ~positive (Not (Atom q' l)) [sufficient7] by REWRITE_TAC [PHOLDS], sufficient8;
      pholds w (propflip w (Not (Atom q' l))) <=> ~positive (Not (Atom q' l)) [sufficient6] by REWRITE_TAC [propflip], sufficient7;
    qed by ASM_REWRITE_TAC [], hyp4, hyp5, sufficient6;
  end;
  forall p w.
      (exists q l. p = Atom q l) \/
      (exists q. (exists q' l. q = Atom q' l) /\ p = Not q)
      ==> (pholds w (propflip w p) <=> ~positive p) [sufficient] by REPEAT STRIP_TAC, first, second2;
qed by REWRITE_TAC [literal; ATOM], sufficient;
|miz}));;

let PHOLDS_IMAGE_PROPFLIP_SAME = Miz3_inline.prove
 (`!v cl. clause cl
          ==> (pholds v (interp (IMAGE (propflip v) cl)) <=> ~(allpositive cl))`,
  ("@binding:Logic/positive.ml:481:4:PHOLDS_IMAGE_PROPFLIP_SAME:0", {miz|forall v cl.
    clause cl
    ==> (pholds v (interp (IMAGE (propflip v) cl)) <=> ~allpositive cl)
proof
  forall v cl.
      ~(FINITE cl ==> ~(forall p. p IN cl ==> literal p))
      ==> ((exists p.
                ~(forall x.
                      p = propflip v x /\ x IN cl
                      ==> ~pholds v (propflip v x))) <=>
           ~(forall p. p IN cl ==> positive p)) [sufficient3] by (REWRITE_TAC [NOT_IMP; NOT_FORALL_THM] THEN MESON_TAC [PHOLDS_LITERAL_PROPFLIP_SAME]);
  forall v cl.
      ~(FINITE cl ==> ~(forall p. p IN cl ==> literal p))
      ==> ((exists p. ~(p IN IMAGE (propflip v) cl ==> ~pholds v p)) <=>
           ~(forall p. p IN cl ==> positive p)) [sufficient2] by SIMP_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM], sufficient3;
  forall v cl.
      FINITE cl /\ (forall p. p IN cl ==> literal p)
      ==> ((exists p. p IN IMAGE (propflip v) cl /\ pholds v p) <=>
           ~(forall p. p IN cl ==> positive p)) [sufficient] by ONCE_REWRITE_TAC [TAUT `a /\ b <=> ~(a ==> ~b)`], sufficient2;
qed by SIMP_TAC [clause; PHOLDS_INTERP; FINITE_IMAGE; allpositive], sufficient;
|miz}));;

let PPOSRESPROOF_PSEMRESPROOF = Miz3_inline.prove
 (`!hyps. (!c. c IN hyps ==> clause c)
          ==> !w cl. pposresproof hyps cl
                     ==> psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
                                        (IMAGE (propflip w) cl)`,
  ("@binding:Logic/positive.ml:490:4:PPOSRESPROOF_PSEMRESPROOF:0", {miz|!hyps. ((forall c. c IN hyps ==> clause c)
==> (forall w cl.
         pposresproof hyps cl
         ==> psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
             (IMAGE (propflip w) cl)))
proof
  let hyps be (form->bool)->bool;
  assume forall c. c IN hyps ==> clause c [hyp];
  let w be form->bool;
  (forall cl.
       cl IN hyps
       ==> psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
           (IMAGE (propflip w) cl)) /\
  (forall p cl1 cl2.
       (clause cl1 /\
        psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
        (IMAGE (propflip w) cl1)) /\
       (clause cl2 /\
        psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
        (IMAGE (propflip w) cl2)) /\
       (allpositive cl1 \/ allpositive cl2) /\
       p IN cl1 /\
       ~~ p IN cl2
       ==> psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
           (IMAGE (propflip w) (resolve p cl1 cl2))) [sufficient3]
  proof
    thus forall cl.
        cl IN hyps
        ==> psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
            (IMAGE (propflip w) cl) by ASM_MESON_TAC [psemresproof_RULES; IN_IMAGE], hyp;
    thus forall p cl1 cl2.
        (clause cl1 /\
         psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
         (IMAGE (propflip w) cl1)) /\
        (clause cl2 /\
         psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
         (IMAGE (propflip w) cl2)) /\
        (allpositive cl1 \/ allpositive cl2) /\
        p IN cl1 /\
        ~~ p IN cl2
        ==> psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
            (IMAGE (propflip w) (resolve p cl1 cl2))
    proof
      forall p cl1 cl2.
          (clause cl1 /\
           psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
           (IMAGE (propflip w) cl1)) /\
          (clause cl2 /\
           psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
           (IMAGE (propflip w) cl2)) /\
          (allpositive cl1 \/ allpositive cl2) /\
          p IN cl1 /\
          ~~ p IN cl2
          ==> psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
              (resolve (propflip w p) (IMAGE (propflip w) cl1)
              (IMAGE (propflip w) cl2)) [sufficient4]
      proof
        let p be form;
        let cl1 cl2 be form->bool;
        assume (clause cl1 /\
         psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
         (IMAGE (propflip w) cl1)) /\
        (clause cl2 /\
         psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
         (IMAGE (propflip w) cl2)) /\
        (allpositive cl1 \/ allpositive cl2) /\
        p IN cl1 /\
        ~~ p IN cl2 [hyp2];
        psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
        (IMAGE (propflip w) cl1) /\
        psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
        (IMAGE (propflip w) cl2) /\
        (~pholds w (interp (IMAGE (propflip w) cl1)) \/
         ~pholds w (interp (IMAGE (propflip w) cl2))) /\
        propflip w p IN IMAGE (propflip w) cl1 /\
        ~~ (propflip w p) IN IMAGE (propflip w) cl2 [sufficient5] by (ASM_SIMP_TAC [PHOLDS_IMAGE_PROPFLIP_SAME] THEN ASM_MESON_TAC [PROPFLIP_NEGATE; clause; NEGATE_LITERAL; IN_IMAGE]), hyp, hyp2;
      qed by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL psemresproof_RULES)), sufficient5;
    qed by ASM_SIMP_TAC [PROPFLIP_RESOLVE], hyp, sufficient4;
  end;
  (forall cl.
       cl IN hyps
       ==> clause cl /\
           psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
           (IMAGE (propflip w) cl)) /\
  (forall p cl1 cl2.
       (clause cl1 /\
        psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
        (IMAGE (propflip w) cl1)) /\
       (clause cl2 /\
        psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
        (IMAGE (propflip w) cl2)) /\
       (allpositive cl1 \/ allpositive cl2) /\
       p IN cl1 /\
       ~~ p IN cl2
       ==> clause (resolve p cl1 cl2) /\
           psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
           (IMAGE (propflip w) (resolve p cl1 cl2))) [sufficient2] by ASM_SIMP_TAC [RESOLVE_CLAUSE], hyp, sufficient3;
  forall cl.
      pposresproof hyps cl
      ==> clause cl /\
          psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
          (IMAGE (propflip w) cl) [sufficient] by MATCH_MP_TAC pposresproof_INDUCT, sufficient2;
qed by SUBGOAL_THEN
  `!cl. pposresproof hyps cl
         ==> clause cl /\ psemresproof w (IMAGE (IMAGE (propflip w)) hyps)
                                         (IMAGE (propflip w) cl)`
  (fun th -> SIMP_TAC [th]), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence refutation completeness.                                            *)
(* ------------------------------------------------------------------------- *)

let PHOLDS_ATOM_PROPFLIP_DIFF = Miz3_inline.prove
 (`!p v w. atom(p) ==> (pholds v (propflip w p) <=> ~(v p = w p))`,
  ("@binding:Logic/positive.ml:514:4:PHOLDS_ATOM_PROPFLIP_DIFF:0", {miz|forall p v w. atom p ==> (pholds v (propflip w p) <=> ~(v p <=> w p))
proof
  forall p v w q l.
      p = Atom q l
      ==> (pholds v (propflip w (Atom q l)) <=>
           ~(v (Atom q l) <=> w (Atom q l))) [sufficient]
  proof
    let p be form;
    let v w be form->bool;
    let q be num;
    let l be (term)list;
    p = Atom q l
    ==> (pholds v (if ~w (Atom q l) then Atom q l else Not (Atom q l)) <=>
         ~(v (Atom q l) <=> w (Atom q l))) [sufficient2]
    proof
      now [first]
        assume ~w (Atom q l) [hyp];
        thus p = Atom q l
        ==> (pholds v (Atom q l) <=> ~(v (Atom q l) <=> w (Atom q l))) by ASM_REWRITE_TAC [PHOLDS], hyp;
      end;
      p = Atom q l
      ==> (pholds v (Not (Atom q l)) <=> ~(v (Atom q l) <=> true)) [second] by ASM_REWRITE_TAC [PHOLDS];
    qed by COND_CASES_TAC, first, second;
  qed by REWRITE_TAC [propflip; NOT_NEGATIVE_ATOM; positive; negate; PHOLDS], sufficient2;
qed by SIMP_TAC [ATOM; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let PHOLDS_LITERAL_PROPFLIP_DIFF = Miz3_inline.prove
 (`!p v w. literal(p)
           ==> (pholds v (propflip w p) <=> pholds (\x. ~(v x = w x)) p)`,
  ("@binding:Logic/positive.ml:520:4:PHOLDS_LITERAL_PROPFLIP_DIFF:0", {miz|forall p v w.
    literal p
    ==> (pholds v (propflip w p) <=> pholds (\x. ~(v x <=> w x)) p)
proof
  now [first]
    let q be num;
    let l be (term)list;
    let v w be form->bool;
    let p be form;
    assume p = Atom q l [hyp];
    thus pholds v (propflip w p) <=> pholds (\x. ~(v x <=> w x)) p
    proof
      now [first2]
        assume ~w (Atom q l) [hyp2];
        thus pholds v (Atom q l) <=> ~(v (Atom q l) <=> w (Atom q l)) by ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS], hyp2;
      end;
      pholds v (~~ (Atom q l)) <=> ~(v (Atom q l) <=> true) [second] by ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS];
      pholds v (if ~w (Atom q l) then Atom q l else ~~ (Atom q l)) <=>
      ~(v (Atom q l) <=> w (Atom q l)) [sufficient5] by COND_CASES_TAC, hyp, first2, second;
      pholds v
      (if negative (Atom q l) <=> w (Atom q l)
       then Atom q l
       else ~~ (Atom q l)) <=>
      ~(v (Atom q l) <=> w (Atom q l)) [sufficient4] by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM; positive], sufficient5;
      pholds v
      (if negative (Atom q l) <=> pholds w (Atom q l)
       then Atom q l
       else ~~ (Atom q l)) <=>
      pholds (\x. ~(v x <=> w x)) (Atom q l) [sufficient3] by REWRITE_TAC [PHOLDS], sufficient4;
      pholds v (propflip w (Atom q l)) <=>
      pholds (\x. ~(v x <=> w x)) (Atom q l) [sufficient2] by REWRITE_TAC [propflip], sufficient3;
    qed by ASM_REWRITE_TAC [], hyp, sufficient2;
  end;
  now [second2]
    let q p be form;
    let q' be num;
    let l be (term)list;
    let v w be form->bool;
    assume q = Atom q' l [hyp4];
    assume p = Not q [hyp5];
    thus pholds v (propflip w p) <=> pholds (\x. ~(v x <=> w x)) p
    proof
      now [first3]
        assume ~w (Atom q' l) [hyp6];
        thus pholds v (Not (Atom q' l)) <=> v (Atom q' l) <=> w (Atom q' l) by ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS], hyp6;
      end;
      pholds v (~~ (Not (Atom q' l))) <=> v (Atom q' l) <=> true [second3] by ASM_REWRITE_TAC [PHOLDS_NEGATE; PHOLDS];
      pholds v
      (if ~w (Atom q' l) then Not (Atom q' l) else ~~ (Not (Atom q' l))) <=>
      v (Atom q' l) <=>
      w (Atom q' l) [sufficient9] by COND_CASES_TAC, hyp4, hyp5, first3, second3;
      pholds v
      (if negative (Not (Atom q' l)) <=> ~w (Atom q' l)
       then Not (Atom q' l)
       else ~~ (Not (Atom q' l))) <=>
      v (Atom q' l) <=>
      w (Atom q' l) [sufficient8] by REWRITE_TAC [NEGATIVE_NOT; NOT_NEGATIVE_ATOM; positive], sufficient9;
      pholds v
      (if negative (Not (Atom q' l)) <=> pholds w (Not (Atom q' l))
       then Not (Atom q' l)
       else ~~ (Not (Atom q' l))) <=>
      pholds (\x. ~(v x <=> w x)) (Not (Atom q' l)) [sufficient7] by REWRITE_TAC [PHOLDS], sufficient8;
      pholds v (propflip w (Not (Atom q' l))) <=>
      pholds (\x. ~(v x <=> w x)) (Not (Atom q' l)) [sufficient6] by REWRITE_TAC [propflip], sufficient7;
    qed by ASM_REWRITE_TAC [], hyp4, hyp5, sufficient6;
  end;
  forall p v w.
      (exists q l. p = Atom q l) \/
      (exists q. (exists q' l. q = Atom q' l) /\ p = Not q)
      ==> (pholds v (propflip w p) <=> pholds (\x. ~(v x <=> w x)) p) [sufficient] by REPEAT STRIP_TAC, first, second2;
qed by REWRITE_TAC [literal; ATOM], sufficient;
|miz}));;

let PHOLDS_INTERP_IMAGE_PROPFLIP_DIFF = Miz3_inline.prove
 (`!v cl. clause cl
          ==> (pholds v (interp (IMAGE (propflip w) cl)) <=>
               pholds (\x. ~(v x = w x)) (interp cl))`,
  ("@binding:Logic/positive.ml:528:4:PHOLDS_INTERP_IMAGE_PROPFLIP_DIFF:0", {miz|parameter w be form->bool;
forall v cl.
    clause cl
    ==> (pholds v (interp (IMAGE (propflip w) cl)) <=>
         pholds (\x. ~(v x <=> w x)) (interp cl))
proof
  forall v cl.
      FINITE cl /\ (forall p. p IN cl ==> literal p)
      ==> ((exists p. p IN IMAGE (propflip w) cl /\ pholds v p) <=>
           (exists p. p IN cl /\ pholds (\x. ~(v x <=> w x)) p)) [sufficient]
  proof
    let v cl be form->bool;
    assume FINITE cl /\ (forall p. p IN cl ==> literal p) [hyp];
    forall x.
        (\x. x IN cl /\ pholds v (propflip w x)) x <=>
        (\p. p IN cl /\ pholds (\x. ~(v x <=> w x)) p) x [sufficient6]
    proof
      let x be form;
      x IN cl ==> (pholds v (propflip w x) <=> pholds (\x. ~(v x <=> w x)) x) [sufficient8] by ASM_SIMP_TAC [PHOLDS_LITERAL_PROPFLIP_DIFF], hyp;
      x IN cl /\ pholds v (propflip w x) <=>
      x IN cl /\ pholds (\x. ~(v x <=> w x)) x [sufficient7] by MATCH_MP_TAC
        (TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`), sufficient8;
    qed by REWRITE_TAC [], sufficient7;
    (\x. x IN cl /\ pholds v (propflip w x)) =
    (\p. p IN cl /\ pholds (\x. ~(v x <=> w x)) p) [sufficient5] by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient6;
    (exists x. x IN cl /\ pholds v (propflip w x)) <=>
    (exists p. p IN cl /\ pholds (\x. ~(v x <=> w x)) p) [sufficient4] by AP_TERM_TAC, sufficient5;
    (exists x p. (p = propflip w x /\ x IN cl) /\ pholds v p) <=>
    (exists p. p IN cl /\ pholds (\x. ~(v x <=> w x)) p) [sufficient3] by REWRITE_TAC [UNWIND_THM2; GSYM CONJ_ASSOC], sufficient4;
    (exists p x. (p = propflip w x /\ x IN cl) /\ pholds v p) <=>
    (exists p. p IN cl /\ pholds (\x. ~(v x <=> w x)) p) [sufficient2] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient3;
  qed by REWRITE_TAC [IN_IMAGE; LEFT_AND_EXISTS_THM], sufficient2;
qed by SIMP_TAC [clause; PHOLDS_INTERP; FINITE_IMAGE], sufficient;
|miz}));;

let PSATISFIABLE_CLAUSES_PROPFLIP = Miz3_inline.prove
 (`!w s. (!c. c IN s ==> clause c)
         ==> (psatisfiable (IMAGE (interp o IMAGE (propflip w)) s) <=>
              psatisfiable (IMAGE interp s))`,
  ("@binding:Logic/positive.ml:542:4:PSATISFIABLE_CLAUSES_PROPFLIP:0", {miz|!w s.
    (!c. c IN s ==> clause c)
    ==> psatisfiable (IMAGE (interp o IMAGE (propflip w)) s) =
        psatisfiable (IMAGE interp s) [1]
proof
  let w be form->bool;
  let s be (form->bool)->bool;
  assume !c. c IN s ==> clause c [2];
  !v.
      (!p.
           p IN IMAGE interp (IMAGE (IMAGE (propflip w)) s)
           ==> pholds v p)
      ==> (?v. !p. p IN IMAGE interp s ==> pholds v p) [3]
  proof
    let v be form->bool;
    assume !p.
               p IN IMAGE interp (IMAGE (IMAGE (propflip w)) s)
               ==> pholds v p [4];
    !p x. p = interp x /\ x IN s ==> pholds v (interp (IMAGE (propflip w) x)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [IN_IMAGE]),2,4;
    !p x. p = interp x /\ x IN s ==> pholds (\p. ~(v p = w p)) (interp x) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [GSYM PHOLDS_INTERP_IMAGE_PROPFLIP_DIFF]),2,4,5;
    !p. p IN IMAGE interp s ==> pholds (\p. ~(v p = w p)) p [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM]),2,4,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. ~(v(p):bool = w(p))")),2,4,7;
  (?v.
       !p.
           p IN IMAGE interp (IMAGE (IMAGE (propflip w)) s)
           ==> pholds v p)
  ==> (?v. !p. p IN IMAGE interp s ==> pholds v p) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:form->bool") STRIP_ASSUME_TAC)),2,3;
  !v.
      (!p. p IN IMAGE interp s ==> pholds v p)
      ==> (?v.
               !p.
                   p IN IMAGE interp (IMAGE (IMAGE (propflip w)) s)
                   ==> pholds v p) [9]
  proof
    let v be form->bool;
    assume !p. p IN IMAGE interp s ==> pholds v p [10];
    !p x x'.
    p = interp x /\ x = IMAGE (propflip w) x' /\ x' IN s
    ==> pholds v (interp x') [11]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [IN_IMAGE]),2,10;
    !p x x'.
    p = interp x /\ x = IMAGE (propflip w) x' /\ x' IN s
    ==> pholds (\x. v x) (interp x') [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),2,10,11;
    !p x x'.
    p = interp x /\ x = IMAGE (propflip w) x' /\ x' IN s
    ==> pholds (\x. ~(~(v x = w x) = w x)) (interp x') [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(~(a <=> b) <=> b) <=> a")]),2,10,12;
    !p x x'.
    p = interp x /\ x = IMAGE (propflip w) x' /\ x' IN s
    ==> pholds (\p. ~(v p = w p)) (interp (IMAGE (propflip w) x')) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP_IMAGE_PROPFLIP_DIFF]),2,10,13;
    !p.
    p IN IMAGE interp (IMAGE (IMAGE (propflip w)) s)
    ==> pholds (\p. ~(v p = w p)) p [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [IN_IMAGE; LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM]),2,10,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. ~(v(p):bool = w(p))")),2,10,15;
  (?v. !p. p IN IMAGE interp s ==> pholds v p)
  ==> (?v.
           !p.
               p IN IMAGE interp (IMAGE (IMAGE (propflip w)) s)
               ==> pholds v p) [16]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:form->bool") STRIP_ASSUME_TAC)),2,9;
  (?v.
       !p.
           p IN IMAGE interp (IMAGE (IMAGE (propflip w)) s)
           ==> pholds v p) =
  (?v. !p. p IN IMAGE interp s ==> pholds v p) [17]
    by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,8,16;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [psatisfiable; IMAGE_o]),2,17;
|miz}));;

let PSEMRESPROOF_MONO = Miz3_inline.prove
 (`!w hyps1 hyps2 c.
        psemresproof w hyps1 c /\ hyps1 SUBSET hyps2
        ==> psemresproof w hyps2 c`,
  ("@binding:Logic/positive.ml:556:4:PSEMRESPROOF_MONO:0", {miz|forall w hyps1 hyps2 c.
    psemresproof w hyps1 c /\ hyps1 SUBSET hyps2
    ==> psemresproof w hyps2 c
proof
  let w be form->bool;
  let hyps1 be (form->bool)->bool;
  (forall cl.
       cl IN hyps1
       ==> (forall hyps2. hyps1 SUBSET hyps2 ==> psemresproof w hyps2 cl)) /\
  (forall p cl1 cl2.
       (forall hyps2. hyps1 SUBSET hyps2 ==> psemresproof w hyps2 cl1) /\
       (forall hyps2. hyps1 SUBSET hyps2 ==> psemresproof w hyps2 cl2) /\
       (~pholds w (interp cl1) \/ ~pholds w (interp cl2)) /\
       p IN cl1 /\
       ~~ p IN cl2
       ==> (forall hyps2.
                hyps1 SUBSET hyps2
                ==> psemresproof w hyps2 (resolve p cl1 cl2))) [sufficient3] by MESON_TAC [psemresproof_RULES; SUBSET];
  forall c.
      psemresproof w hyps1 c
      ==> (forall hyps2. hyps1 SUBSET hyps2 ==> psemresproof w hyps2 c) [sufficient2] by MATCH_MP_TAC psemresproof_INDUCT, sufficient3;
  forall c hyps2.
      psemresproof w hyps1 c /\ hyps1 SUBSET hyps2
      ==> psemresproof w hyps2 c [sufficient] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient2;
qed by GEN_REWRITE_TAC I [SWAP_FORALL_THM], sufficient;
|miz}));;

let PROPFLIP_INVOLUTE_CLAUSE = Miz3_inline.prove
 (`!w cl. clause cl ==> (IMAGE (propflip w) (IMAGE (propflip w) cl) = cl)`,
  ("@binding:Logic/positive.ml:565:4:PROPFLIP_INVOLUTE_CLAUSE:0", {miz|forall w cl.
    clause cl ==> IMAGE (propflip w) (IMAGE (propflip w) cl) = cl
proof
  forall w cl.
      FINITE cl /\ (forall p. p IN cl ==> literal p)
      ==> IMAGE (propflip w) (IMAGE (propflip w) cl) = cl [sufficient]
  proof
    let w cl be form->bool;
    assume FINITE cl /\ (forall p. p IN cl ==> literal p) [hyp];
    forall x. x IN IMAGE (propflip w) (IMAGE (propflip w) cl) <=> x IN cl [sufficient2] by (REWRITE_TAC [IN_IMAGE] THEN ASM_MESON_TAC [PROPFLIP_INVOLUTE]), hyp;
  qed by GEN_REWRITE_TAC I [EXTENSION], hyp, sufficient2;
qed by REWRITE_TAC [clause], sufficient;
|miz}));;

let PSEMRESPROOF_REFUTATION_COMPLETE = Miz3_inline.prove
 (`!hyps w. (!cl. cl IN hyps ==> clause cl) /\
            ~(psatisfiable {interp cl | cl IN hyps})
            ==> psemresproof w hyps {}`,
  ("@binding:Logic/positive.ml:571:4:PSEMRESPROOF_REFUTATION_COMPLETE:0", {miz|forall hyps w.
    (forall cl. cl IN hyps ==> clause cl) /\
    ~psatisfiable {interp cl | cl IN hyps}
    ==> psemresproof w hyps {}
proof
  let hyps be (form->bool)->bool;
  let w be form->bool;
  now [sufficient]
    assume forall cl. cl IN hyps ==> clause cl [hyp];
    thus ~psatisfiable {interp cl | cl IN hyps} ==> psemresproof w hyps {}
    proof
      forall cl. cl IN IMAGE (IMAGE (propflip w)) hyps ==> clause cl [first] by ASM_SIMP_TAC [CLAUSE_IMAGE_PROPFLIP; IN_IMAGE; LEFT_IMP_EXISTS_THM], hyp;
      (forall cl. cl IN IMAGE (IMAGE (propflip w)) hyps ==> clause cl)
      ==> ~psatisfiable {interp cl | cl IN IMAGE (IMAGE (propflip w)) hyps}
      ==> psemresproof w hyps {} [second]
      proof
        IMAGE (IMAGE (propflip w)) (IMAGE (IMAGE (propflip w)) hyps) SUBSET
        hyps [sufficient11] by (SIMP_TAC [SUBSET; IN_IMAGE; LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN ASM_MESON_TAC [PROPFLIP_INVOLUTE_CLAUSE]), hyp;
        psemresproof w
        (IMAGE (IMAGE (propflip w)) (IMAGE (IMAGE (propflip w)) hyps))
        {}
        ==> psemresproof w hyps {} [sufficient10] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] PSEMRESPROOF_MONO), sufficient11;
        psemresproof w
        (IMAGE (IMAGE (propflip w)) (IMAGE (IMAGE (propflip w)) hyps))
        (IMAGE (propflip w) {})
        ==> psemresproof w hyps {} [sufficient9] by REWRITE_TAC [IMAGE_CLAUSES], sufficient10;
        (forall w'.
             psemresproof w'
             (IMAGE (IMAGE (propflip w')) (IMAGE (IMAGE (propflip w)) hyps))
             (IMAGE (propflip w') {}))
        ==> psemresproof w hyps {} [sufficient8] by DISCH_THEN ((o) MP_TAC (SPEC `w:form->bool`)), hyp, sufficient9;
        (forall cl. cl IN IMAGE (IMAGE (propflip w)) hyps ==> clause cl) /\
        pposresproof (IMAGE (IMAGE (propflip w)) hyps) {}
        ==> psemresproof w hyps {} [sufficient7] by DISCH_THEN
          ((o) MP_TAC
             (MATCH_MP
                (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP]
                   PPOSRESPROOF_PSEMRESPROOF))), hyp, sufficient8;
        pposresproof (IMAGE (IMAGE (propflip w)) hyps) {}
        ==> (forall cl. cl IN IMAGE (IMAGE (propflip w)) hyps ==> clause cl)
        ==> psemresproof w hyps {} [sufficient6] by ONCE_REWRITE_TAC [TAUT `b ==> a ==> c <=> a /\ b ==> c`], sufficient7;
        (forall cl. cl IN IMAGE (IMAGE (propflip w)) hyps ==> clause cl) /\
        ~psatisfiable {interp cl | cl IN IMAGE (IMAGE (propflip w)) hyps}
        ==> (forall cl. cl IN IMAGE (IMAGE (propflip w)) hyps ==> clause cl)
        ==> psemresproof w hyps {} [sufficient5] by DISCH_THEN ((o) MP_TAC (MATCH_MP PPOSRESPROOF_REFUTATION_COMPLETE)), hyp, sufficient6;
      qed by ONCE_REWRITE_TAC [TAUT `a ==> b ==> c <=> a /\ b ==> a ==> c`], sufficient5;
      ~psatisfiable {interp cl | cl IN IMAGE (IMAGE (propflip w)) hyps}
      ==> psemresproof w hyps {} [sufficient4] by SUBGOAL_THEN
        `!cl. cl IN IMAGE (IMAGE (propflip w)) hyps ==> clause cl`
        MP_TAC, hyp, first, second;
      ~psatisfiable (IMAGE (interp o IMAGE (propflip w)) hyps)
      ==> psemresproof w hyps {} [sufficient3] by exec_tactic "let lemma =\n  prove\n    ((parse_term \"{interp cl | cl IN hyps} = IMAGE interp hyps\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]) (MESON_TAC []))) in\nREWRITE_TAC [IMAGE_o; GSYM lemma]", hyp, sufficient4;
      ~psatisfiable (IMAGE interp hyps) ==> psemresproof w hyps {} [sufficient2] by ASM_SIMP_TAC [GSYM PSATISFIABLE_CLAUSES_PROPFLIP], hyp, sufficient3;
    qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"{interp cl | cl IN hyps} = IMAGE interp hyps\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]) (MESON_TAC []))) in\nREWRITE_TAC [lemma]", hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lifting positive resolution to first order level.                         *)
(* ------------------------------------------------------------------------- *)

let posresproof_RULES,posresproof_INDUCT,posresproof_CASES =
  new_inductive_definition
  `(!cl. cl IN hyps ==> posresproof hyps cl) /\
   (!cl1 cl2 cl2' ps1 ps2 i.
        posresproof hyps cl1 /\ posresproof hyps cl2 /\
        (allpositive cl1 \/ allpositive cl2) /\
        (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2') /\
        ps1 SUBSET cl1 /\ ps2 SUBSET cl2' /\ ~(ps1 = {}) /\ ~(ps2 = {}) /\
        (?i. Unifies i (ps1 UNION {~~p | p IN ps2})) /\
        (mgu (ps1 UNION {~~p | p IN ps2}) = i)
        ==> posresproof hyps
               (IMAGE (formsubst i) ((cl1 DIFF ps1) UNION (cl2' DIFF ps2))))`;;

let POSRESPROOF_CLAUSE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl)
   ==> !cl. posresproof hyps cl ==> clause cl`,
  ("@binding:Logic/positive.ml:615:4:POSRESPROOF_CLAUSE:0", {miz|parameter hyps be (form->bool)->bool;
(forall cl. cl IN hyps ==> clause cl)
==> (forall cl. posresproof hyps cl ==> clause cl)
proof
  assume forall cl. cl IN hyps ==> clause cl [hyp];
  forall cl1 cl2 cl2' ps1 ps2 i.
      (FINITE cl1 /\ (forall p. p IN cl1 ==> literal p)) /\
      (FINITE cl2 /\ (forall p. p IN cl2 ==> literal p)) /\
      (allpositive cl1 \/ allpositive cl2) /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> (FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
           FINITE (IMAGE (formsubst i) (cl2' DIFF ps2))) /\
          (forall p.
               p IN
               IMAGE (formsubst i) (cl1 DIFF ps1) UNION
               IMAGE (formsubst i) (cl2' DIFF ps2)
               ==> literal p) [sufficient3]
  proof
    let cl1 cl2 cl2' ps1 ps2 be form->bool;
    let i be num->term;
    assume (FINITE cl1 /\ (forall p. p IN cl1 ==> literal p)) /\
    (FINITE cl2 /\ (forall p. p IN cl2 ==> literal p)) /\
    (allpositive cl1 \/ allpositive cl2) /\
    IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
    ps1 SUBSET cl1 /\
    ps2 SUBSET cl2' /\
    ~(ps1 = {}) /\
    ~(ps2 = {}) /\
    (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
    mgu (ps1 UNION {~~ p | p IN ps2}) = i [hyp2];
    FINITE cl1 [part] by MESON_TAC, hyp2;
    forall p. p IN cl1 ==> literal p [part2] by MESON_TAC, hyp2;
    FINITE cl2 [part3] by MESON_TAC, hyp2;
    forall p. p IN cl2 ==> literal p [part4] by MESON_TAC, hyp2;
    allpositive cl1 \/ allpositive cl2 [part5] by MESON_TAC, hyp2;
    IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' [part6] by MESON_TAC, hyp2;
    ps1 SUBSET cl1 [part7] by MESON_TAC, hyp2;
    ps2 SUBSET cl2' [part8] by MESON_TAC, hyp2;
    ~(ps1 = {}) [part9] by MESON_TAC, hyp2;
    ~(ps2 = {}) [part10] by MESON_TAC, hyp2;
    exists i. Unifies i (ps1 UNION {~~ p | p IN ps2}) [part11] by MESON_TAC, hyp2;
    mgu (ps1 UNION {~~ p | p IN ps2}) = i [part12] by MESON_TAC, hyp2;
    thus FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
    FINITE (IMAGE (formsubst i) (cl2' DIFF ps2)) by exec_tactic "let lemma = prove ((parse_term \"s DIFF t SUBSET s\"), (SET_TAC [])) in\nASM_MESON_TAC [clause; FINITE_IMAGE; lemma; FINITE_SUBSET]", hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12;
    thus forall p.
        p IN
        IMAGE (formsubst i) (cl1 DIFF ps1) UNION
        IMAGE (formsubst i) (cl2' DIFF ps2)
        ==> literal p
    proof
      now [first]
        let x p be form;
        assume p = formsubst i x [hyp3];
        assume x IN cl1 [hyp4];
        assume ~(x IN ps1) [hyp5];
        thus literal p by ASM_SIMP_TAC [FORMSUBST_LITERAL], hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, hyp3, hyp4, hyp5;
      end;
      now [second]
        let x' x p be form;
        assume p = formsubst i x [hyp6];
        assume x = formsubst (rename cl2 (FVS cl1)) x' [hyp7];
        assume x' IN cl2 [hyp8];
        assume ~(x IN ps2) [hyp9];
        thus literal p by ASM_SIMP_TAC [FORMSUBST_LITERAL], hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, hyp6, hyp7, hyp8, hyp9;
      end;
      forall p.
          (exists x. p = formsubst i x /\ x IN cl1 /\ ~(x IN ps1)) \/
          (exists x.
               p = formsubst i x /\
               (exists x'.
                    x = formsubst (rename cl2 (FVS cl1)) x' /\ x' IN cl2) /\
               ~(x IN ps2))
          ==> literal p [sufficient5] by REPEAT STRIP_TAC, hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, first, second;
      forall p.
          p IN
          IMAGE (formsubst i) (cl1 DIFF ps1) UNION
          IMAGE (formsubst i)
          (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 DIFF ps2)
          ==> literal p [sufficient4] by REWRITE_TAC [IN_IMAGE; IN_UNION; IN_DIFF], sufficient5;
    qed by EXPAND_TAC "cl2'", hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, sufficient4;
  end;
  forall cl1 cl2 cl2' ps1 ps2 i.
      clause cl1 /\
      clause cl2 /\
      (allpositive cl1 \/ allpositive cl2) /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> clause (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)) [sufficient2] by REWRITE_TAC [clause; IMAGE_UNION; FINITE_UNION], sufficient3;
  (forall cl. cl IN hyps ==> clause cl) /\
  (forall cl1 cl2 cl2' ps1 ps2 i.
       clause cl1 /\
       clause cl2 /\
       (allpositive cl1 \/ allpositive cl2) /\
       IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
       ps1 SUBSET cl1 /\
       ps2 SUBSET cl2' /\
       ~(ps1 = {}) /\
       ~(ps2 = {}) /\
       (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
       mgu (ps1 UNION {~~ p | p IN ps2}) = i
       ==> clause
           (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2))) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC posresproof_INDUCT, sufficient;
|miz}));;

let ALLPOSITIVE_INSTANCE_OF = Miz3_inline.prove
 (`!cl1 cl2. cl1 instance_of cl2 /\ allpositive cl1 ==> allpositive cl2`,
  ("@binding:Logic/positive.ml:627:4:ALLPOSITIVE_INSTANCE_OF:0", {miz|forall cl1 cl2.
    cl1 instance_of cl2 /\ allpositive cl1 ==> allpositive cl2
proof
  forall cl1 cl2.
      (exists i. cl1 = IMAGE (formsubst i) cl2) /\
      (forall p. p IN cl1 ==> positive p)
      ==> (forall p. p IN cl2 ==> positive p) [sufficient]
  proof
    let cl1 cl2 be form->bool;
    now [sufficient2]
      let i be num->term;
      assume cl1 = IMAGE (formsubst i) cl2 [hyp];
      thus (forall p. p IN cl1 ==> positive p)
      ==> (forall p. p IN cl2 ==> positive p) by (ASM_REWRITE_TAC [] THEN MESON_TAC [positive; NEGATIVE_FORMSUBST; IN_IMAGE]), hyp;
    end;
  qed by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC), sufficient2;
qed by REWRITE_TAC [allpositive; instance_of], sufficient;
|miz}));;

let POSRESOLUTION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\
   ~(?M:(term->bool)#(num->term list->term)#(num->term list->bool).
        interpretation (language(IMAGE interp hyps)) M /\ ~(Dom M = {}) /\
        M satisfies (IMAGE interp hyps))
   ==> posresproof hyps {}`,
  ("@binding:Logic/positive.ml:633:4:POSRESOLUTION_COMPLETE:0", {miz|parameter hyps be (form->bool)->bool;
(forall cl. cl IN hyps ==> clause cl) /\
~(exists M.
      (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
      (language (IMAGE interp hyps))
      M /\
      ~(Dom M = {}) /\
      M satisfies IMAGE interp hyps)
==> posresproof hyps {}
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
  ==> posresproof hyps {} [second]
  proof
    assume ~(exists d.
          d psatisfies
          {formsubst v' p | (forall x.
                                 v' x IN
                                 herbase (functions (IMAGE interp hyps))) /\
                            p IN IMAGE interp hyps}) [hyp2];
    ~psatisfiable
     {interp cl | cl IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}} [first2]
    proof
      now [sufficient6]
        let d be form->bool;
        thus (forall p.
             p IN
             {interp cl | cl IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}}
             ==> pholds d p)
        ==> d psatisfies
            {formsubst v' p | (forall x.
                                   v' x IN
                                   herbase (functions (IMAGE interp hyps))) /\
                              p IN IMAGE interp hyps}
        proof
          (forall p cl v cl'.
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
               {interp cl | cl IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}}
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
                            {IMAGE (formsubst v') cl | v',cl | cl IN hyps}}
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
                            {IMAGE (formsubst v') cl | v',cl | cl IN hyps}}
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
                             {IMAGE (formsubst v') cl | v',cl | cl IN hyps}}
                ==> pholds v p) [sufficient3] by FIRST_X_ASSUM
        (fun th ->
           then_ (MP_TAC th)
             (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) ==> ~a ==> ~b")))), hyp, hyp2, sufficient4;
    qed by REWRITE_TAC [psatisfiable], sufficient3;
    ~psatisfiable
     {interp cl | cl IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}}
    ==> posresproof hyps {} [second2]
    proof
      forall cl.
          cl IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps} ==> clause cl [first3] by (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN ASM_SIMP_TAC [IMAGE_FORMSUBST_CLAUSE]), hyp, hyp2;
      pposresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps} {}
      ==> posresproof hyps {} [second3]
      proof
        forall cl0.
            pposresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps} cl0
            ==> (exists cl. posresproof hyps cl /\ cl0 instance_of cl) [first4]
        proof
          (forall cl.
               cl IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
               ==> (exists cl'. posresproof hyps cl' /\ cl instance_of cl')) /\
          (forall p cl1 cl2.
               (exists cl. posresproof hyps cl /\ cl1 instance_of cl) /\
               (exists cl. posresproof hyps cl /\ cl2 instance_of cl) /\
               (allpositive cl1 \/ allpositive cl2) /\
               p IN cl1 /\
               ~~ p IN cl2
               ==> (exists cl.
                        posresproof hyps cl /\ resolve p cl1 cl2 instance_of cl)) [sufficient10]
          proof
            thus forall cl.
                cl IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
                ==> (exists cl'. posresproof hyps cl' /\ cl instance_of cl') by (REWRITE_TAC [IN_IMAGE; instance_of; IN_ELIM_THM] THEN MESON_TAC [posresproof_RULES]), hyp, hyp2;
            thus forall p cl1 cl2.
                (exists cl. posresproof hyps cl /\ cl1 instance_of cl) /\
                (exists cl. posresproof hyps cl /\ cl2 instance_of cl) /\
                (allpositive cl1 \/ allpositive cl2) /\
                p IN cl1 /\
                ~~ p IN cl2
                ==> (exists cl.
                         posresproof hyps cl /\ resolve p cl1 cl2 instance_of cl)
            proof
              now [sufficient11]
                let p be form;
                let A' B' be form->bool;
                thus (exists cl. posresproof hyps cl /\ A' instance_of cl) /\
                (exists cl. posresproof hyps cl /\ B' instance_of cl) /\
                (allpositive A' \/ allpositive B') /\
                p IN A' /\
                ~~ p IN B'
                ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl)
                proof
                  now [sufficient12]
                    let A be form->bool;
                    assume posresproof hyps A [hyp3];
                    assume A' instance_of A [hyp4];
                    thus (exists cl. posresproof hyps cl /\ B' instance_of cl) /\
                    (allpositive A' \/ allpositive B') /\
                    p IN A' /\
                    ~~ p IN B'
                    ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl)
                    proof
                      now [sufficient13]
                        let B be form->bool;
                        assume posresproof hyps B [hyp5];
                        assume B' instance_of B [hyp6];
                        assume allpositive A' \/ allpositive B' [hyp7];
                        assume p IN A' [hyp8];
                        assume ~~ p IN B' [hyp9];
                        thus exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl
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
                          ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient14]
                          proof
                            set C = IMAGE (formsubst (rename B (FVS A))) B [definition];
                            IMAGE (formsubst (rename B (FVS A))) B = C [fold] by SYM, definition;
                            FINITE (FVS A) /\ clause B [first5] by ASM_MESON_TAC [FVS_CLAUSE_FINITE; POSRESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold;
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
                            ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [second4]
                            proof
                              now [sufficient17]
                                assume FVS C INTER FVS A = {} [hyp10];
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
                                ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl)
                                proof
                                  now [sufficient19]
                                    let j be num->term;
                                    assume forall x. termsubst j (termsubst (rename B (FVS A)) x) = x [hyp11];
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
                                    ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl)
                                    proof
                                      clause A /\ clause C /\ FVS A INTER FVS C = {} /\ B' instance_of C [first6]
                                      proof
                                        clause A [branch] by ASM_MESON_TAC [POSRESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11;
                                        clause C [branch2] by ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE; POSRESPROOF_CLAUSE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11;
                                        FVS A INTER FVS C = {} [branch3] by (ONCE_REWRITE_TAC [INTER_COMM] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11;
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
                                                        (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) (V v) by ASM_REWRITE_TAC [termsubst; GSYM TERMSUBST_TERMSUBST; o_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold, hyp10, hyp11;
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
                                                        l [hyp12];
                                                        ALL
                                                        (\x.
                                                             termsubst k x =
                                                             (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) x)
                                                        l [sufficient28] by ASM_REWRITE_TAC [o_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp12;
                                                      qed by MATCH_MP_TAC MAP_EQ, sufficient28;
                                                    qed by SIMP_TAC [termsubst; term_INJ; o_THM; GSYM MAP_o], hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold, hyp10, hyp11, sufficient27;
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
                                                      B [sufficient29] by (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM] THEN ASM_MESON_TAC [POSRESPROOF_CLAUSE; clause; QFREE_LITERAL]), hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold, hyp10, hyp11;
                                                qed by REWRITE_TAC [GSYM FORMSUBST_TERMSUBST_LEMMA], sufficient29;
                                              qed by SUBGOAL_THEN
                                                (parse_term
                                                   "termsubst k = termsubst (termsubst k o j) o termsubst (rename B (FVS A))")
                                                MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold, hyp10, hyp11, first7, second5;
                                              exists i.
                                                  IMAGE (formsubst k) B =
                                                  IMAGE (formsubst i) (IMAGE (formsubst (rename B (FVS A))) B) [sufficient23] by REWRITE_TAC [GSYM IMAGE_o], sufficient24;
                                            qed by EXPAND_TAC "C", hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold, hyp10, hyp11, sufficient23;
                                          end;
                                          (exists i. B' = IMAGE (formsubst i) B)
                                          ==> (exists i. B' = IMAGE (formsubst i) C) [sufficient21] by DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num->term") SUBST1_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold, hyp10, hyp11, sufficient22;
                                          B' instance_of B ==> B' instance_of C [sufficient20] by REWRITE_TAC [instance_of], sufficient21;
                                        qed by MATCH_MP_TAC, sufficient20, hyp6;
                                      qed by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, branch, branch2, branch3, branch4;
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
                                      ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [second6]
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
                                          ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl)
                                          proof
                                            now [sufficient31]
                                              assume A1 SUBSET A [hyp13];
                                              assume B1 SUBSET C [hyp14];
                                              assume ~(A1 = {}) [hyp15];
                                              assume ~(B1 = {}) [hyp16];
                                              assume exists i. Unifies i (A1 UNION {~~ l | l IN B1}) [hyp17];
                                              thus (forall j.
                                                   ismgu (A1 UNION {~~ l | l IN B1}) j
                                                   ==> resolve p A' B' instance_of
                                                       IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))
                                              ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl)
                                              proof
                                                ismgu (A1 UNION {~~ l | l IN B1}) (mgu (A1 UNION {~~ l | l IN B1})) [first8]
                                                proof
                                                  FINITE A1 [branch5] by ASM_MESON_TAC [POSRESPROOF_CLAUSE; clause; FINITE_SUBSET], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                  FINITE {~~ l | l IN B1} [branch6]
                                                  proof
                                                    {~~ l | l IN B1} = IMAGE ~~ B1 [first9] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                    FINITE (IMAGE ~~ B1) [second7] by ASM_MESON_TAC [POSRESPROOF_CLAUSE; clause; FINITE_SUBSET; FINITE_IMAGE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                  qed by SUBGOAL_THEN (parse_term "{~~l | l IN B1} = IMAGE (~~) B1") SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, first9, second7;
                                                  forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p [branch7]
                                                  proof
                                                    forall p. p IN A1 \/ (exists l. l IN B1 /\ p = ~~ l) ==> qfree p [sufficient35] by ASM_MESON_TAC
                                                      [POSRESPROOF_CLAUSE;
                                                      clause;
                                                      QFREE_LITERAL;
                                                      SUBSET;
                                                      IMAGE_FORMSUBST_CLAUSE;
                                                      QFREE_NEGATE], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                  qed by REWRITE_TAC [IN_UNION; IN_ELIM_THM], sufficient35;
                                                  (FINITE A1 /\ FINITE {~~ l | l IN B1}) /\
                                                  (forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p) [sufficient34] by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, branch5, branch6, branch7;
                                                  FINITE (A1 UNION {~~ l | l IN B1}) /\
                                                  (forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p) /\
                                                  (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) [sufficient33] by ASM_REWRITE_TAC [FINITE_UNION], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, sufficient34;
                                                qed by MATCH_MP_TAC ISMGU_MGU, sufficient33;
                                                resolve p A' B' instance_of
                                                IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                (A DIFF A1 UNION C DIFF B1)
                                                ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [second8]
                                                proof
                                                  now [sufficient36]
                                                    assume resolve p A' B' instance_of
                                                    IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                    (A DIFF A1 UNION C DIFF B1) [hyp18];
                                                    thus posresproof hyps
                                                    (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                    (A DIFF A1 UNION C DIFF B1)) /\
                                                    resolve p A' B' instance_of
                                                    IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                    (A DIFF A1 UNION C DIFF B1)
                                                    proof
                                                      exists cl2.
                                                          posresproof hyps A /\
                                                          posresproof hyps cl2 /\
                                                          (allpositive A \/ allpositive cl2) /\
                                                          IMAGE (formsubst (rename cl2 (FVS A))) cl2 = C /\
                                                          A1 SUBSET A /\
                                                          B1 SUBSET C /\
                                                          ~(A1 = {}) /\
                                                          ~(B1 = {}) /\
                                                          (exists i. Unifies i (A1 UNION {~~ p | p IN B1})) /\
                                                          mgu (A1 UNION {~~ p | p IN B1}) = mgu (A1 UNION {~~ l | l IN B1}) [sufficient38]
                                                      proof
                                                        take B;
                                                      qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [ALLPOSITIVE_INSTANCE_OF]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
                                                      posresproof hyps
                                                      (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                      (A DIFF A1 UNION C DIFF B1)) [sufficient37] by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL posresproof_RULES)), sufficient38;
                                                    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, sufficient37;
                                                  end;
                                                qed by DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (EXISTS_TAC (rand (concl th)))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, sufficient36;
                                                (ismgu (A1 UNION {~~ l | l IN B1}) (mgu (A1 UNION {~~ l | l IN B1}))
                                                 ==> resolve p A' B' instance_of
                                                     IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                     (A DIFF A1 UNION C DIFF B1))
                                                ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient32] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, first8, second8;
                                              qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "mgu (A1 UNION {~~ l | l IN B1})"))), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, sufficient32;
                                            end;
                                          qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, sufficient31;
                                        end;
                                      qed by DISCH_THEN
                                        (X_CHOOSE_THEN (parse_term "A1:form->bool")
                                           (X_CHOOSE_THEN (parse_term "B1:form->bool") MP_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, sufficient30;
                                    qed by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, hyp11, first6, second6;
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
                                  ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient18] by DISCH_THEN
                                    (X_CHOOSE_THEN (parse_term "j:num->term") ((o) ASSUME_TAC CONJUNCT1)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, sufficient19;
                                qed by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
                                  [FUN_EQ_THM; o_THM; I_DEF; BETA_THM], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, hyp10, sufficient18;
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
                              ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient16] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient17;
                            qed by ASM_REWRITE_TAC [renaming], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient16;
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
                            ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [sufficient15] by ANTS_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, first5, second4;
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
                            ==> (exists cl. posresproof hyps cl /\ resolve p A' B' instance_of cl) [result] by MP_TAC (SPECL [parse_term "B:form->bool"; parse_term "FVS(A)"] rename), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold, sufficient15;
                          qed by SUBS, definition, result;
                        qed by MP_TAC
                          (SPECL
                             [parse_term "A:form->bool";
                             parse_term "IMAGE (formsubst (rename B (FVS A))) B";
                             parse_term "A':form->bool";
                             parse_term "B':form->bool";
                             parse_term "resolve p A' B'";
                             parse_term "p:form"] LIFTING_LEMMA), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient14;
                      end;
                    qed by DISCH_THEN
                      (CONJUNCTS_THEN2
                         (X_CHOOSE_THEN (parse_term "B:form->bool") STRIP_ASSUME_TAC)
                         (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)), hyp, hyp2, hyp3, hyp4, sufficient13;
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
        qed by MATCH_MP_TAC pposresproof_INDUCT, sufficient10;
        (forall cl0.
             pposresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps} cl0
             ==> (exists cl. posresproof hyps cl /\ cl0 instance_of cl))
        ==> pposresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps} {}
        ==> posresproof hyps {} [second9]
        proof
          (exists cl. posresproof hyps cl /\ {} instance_of cl)
          ==> posresproof hyps {} [sufficient40] by MESON_TAC [INSTANCE_OF_EMPTY], hyp, hyp2;
          (pposresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps} {}
           ==> (exists cl. posresproof hyps cl /\ {} instance_of cl))
          ==> pposresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps} {}
          ==> posresproof hyps {} [sufficient39] by MATCH_MP_TAC (TAUT (parse_term "(b ==> c) ==> (a ==> b) ==> (a ==> c)")), sufficient40;
        qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "{}:form->bool"))), hyp, hyp2, sufficient39;
      qed by SUBGOAL_THEN
        (parse_term
           "!cl0. pposresproof {IMAGE (formsubst v) cl | v,cl | cl IN hyps} cl0\n           ==> ?cl. posresproof hyps cl /\\ cl0 instance_of cl")
        MP_TAC, hyp, hyp2, first4, second9;
      ((forall cl.
            cl IN {IMAGE (formsubst v') cl | v',cl | cl IN hyps}
            ==> clause cl)
       ==> pposresproof {IMAGE (formsubst v') cl | v',cl | cl IN hyps} {})
      ==> posresproof hyps {} [sufficient9] by ANTS_TAC, hyp, hyp2, first3, second3;
    qed by DISCH_THEN
      ((o) MP_TAC
         (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] PPOSRESPROOF_REFUTATION_COMPLETE))), hyp, hyp2, sufficient9;
  qed by SUBGOAL_THEN
    (parse_term
       "~(psatisfiable\n        {interp cl |\n         cl IN {IMAGE(formsubst v) cl | v,cl | cl IN hyps}})")
    MP_TAC, hyp, hyp2, first2, second2;
  ((forall p. p IN IMAGE interp hyps ==> qfree p)
   ==> ~(exists d.
             d psatisfies
             {formsubst v' p | (forall x.
                                    v' x IN
                                    herbase
                                    (functions (IMAGE interp hyps))) /\
                               p IN IMAGE interp hyps}))
  ==> posresproof hyps {} [sufficient2] by ANTS_TAC, hyp, first, second;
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
  ==> posresproof hyps {} [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC (parse_term "IMAGE interp hyps") HERBRAND_THEOREM), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lift semantic resolution to first order level as well.                    *)
(* ------------------------------------------------------------------------- *)

let semresproof_RULES,semresproof_INDUCT,semresproof_CASES =
  new_inductive_definition
  `(!cl. cl IN hyps ==> semresproof M hyps cl) /\
   (!cl1 cl2 cl2' ps1 ps2 i.
        semresproof M hyps cl1 /\ semresproof M hyps cl2 /\
        (~(!v:num->A. holds M v (interp cl1)) \/
         ~(!v:num->A. holds M v (interp cl2))) /\
        (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2') /\
        ps1 SUBSET cl1 /\ ps2 SUBSET cl2' /\ ~(ps1 = {}) /\ ~(ps2 = {}) /\
        (?i. Unifies i (ps1 UNION {~~p | p IN ps2})) /\
        (mgu (ps1 UNION {~~p | p IN ps2}) = i)
        ==> semresproof M hyps
               (IMAGE (formsubst i) ((cl1 DIFF ps1) UNION (cl2' DIFF ps2))))`;;

let SEMRESPROOF_CLAUSE = Miz3_inline.prove
 (`(!c. c IN hyps ==> clause c) ==> (!c. semresproof M hyps c ==> clause c)`,
  ("@binding:Logic/positive.ml:750:4:SEMRESPROOF_CLAUSE:0", {miz|parameter M be (?234266->bool)#(num->(?234266)list->?234266)#(num->(?234266)list->bool);
parameter hyps be (form->bool)->bool;
(forall c. c IN hyps ==> clause c)
==> (forall c. semresproof M hyps c ==> clause c)
proof
  assume forall c. c IN hyps ==> clause c [hyp];
  forall cl1 cl2 cl2' ps1 ps2 i.
      (FINITE cl1 /\ (forall p. p IN cl1 ==> literal p)) /\
      (FINITE cl2 /\ (forall p. p IN cl2 ==> literal p)) /\
      (~(forall v. holds M v (interp cl1)) \/
       ~(forall v. holds M v (interp cl2))) /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> (FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
           FINITE (IMAGE (formsubst i) (cl2' DIFF ps2))) /\
          (forall p.
               p IN
               IMAGE (formsubst i) (cl1 DIFF ps1) UNION
               IMAGE (formsubst i) (cl2' DIFF ps2)
               ==> literal p) [sufficient3]
  proof
    let cl1 cl2 cl2' ps1 ps2 be form->bool;
    let i be num->term;
    assume (FINITE cl1 /\ (forall p. p IN cl1 ==> literal p)) /\
    (FINITE cl2 /\ (forall p. p IN cl2 ==> literal p)) /\
    (~(forall v. holds M v (interp cl1)) \/
     ~(forall v. holds M v (interp cl2))) /\
    IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
    ps1 SUBSET cl1 /\
    ps2 SUBSET cl2' /\
    ~(ps1 = {}) /\
    ~(ps2 = {}) /\
    (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
    mgu (ps1 UNION {~~ p | p IN ps2}) = i [hyp2];
    FINITE cl1 [part] by MESON_TAC, hyp2;
    forall p. p IN cl1 ==> literal p [part2] by MESON_TAC, hyp2;
    FINITE cl2 [part3] by MESON_TAC, hyp2;
    forall p. p IN cl2 ==> literal p [part4] by MESON_TAC, hyp2;
    ~(forall v. holds M v (interp cl1)) \/
    ~(forall v. holds M v (interp cl2)) [part5] by MESON_TAC, hyp2;
    IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' [part6] by MESON_TAC, hyp2;
    ps1 SUBSET cl1 [part7] by MESON_TAC, hyp2;
    ps2 SUBSET cl2' [part8] by MESON_TAC, hyp2;
    ~(ps1 = {}) [part9] by MESON_TAC, hyp2;
    ~(ps2 = {}) [part10] by MESON_TAC, hyp2;
    exists i. Unifies i (ps1 UNION {~~ p | p IN ps2}) [part11] by MESON_TAC, hyp2;
    mgu (ps1 UNION {~~ p | p IN ps2}) = i [part12] by MESON_TAC, hyp2;
    thus FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
    FINITE (IMAGE (formsubst i) (cl2' DIFF ps2)) by exec_tactic "let lemma = prove ((parse_term \"s DIFF t SUBSET s\"), (SET_TAC [])) in\nASM_MESON_TAC [clause; FINITE_IMAGE; lemma; FINITE_SUBSET]", hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12;
    thus forall p.
        p IN
        IMAGE (formsubst i) (cl1 DIFF ps1) UNION
        IMAGE (formsubst i) (cl2' DIFF ps2)
        ==> literal p
    proof
      now [first]
        let x p be form;
        assume p = formsubst i x [hyp3];
        assume x IN cl1 [hyp4];
        assume ~(x IN ps1) [hyp5];
        thus literal p by ASM_SIMP_TAC [FORMSUBST_LITERAL], hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, hyp3, hyp4, hyp5;
      end;
      now [second]
        let x' x p be form;
        assume p = formsubst i x [hyp6];
        assume x = formsubst (rename cl2 (FVS cl1)) x' [hyp7];
        assume x' IN cl2 [hyp8];
        assume ~(x IN ps2) [hyp9];
        thus literal p by ASM_SIMP_TAC [FORMSUBST_LITERAL], hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, hyp6, hyp7, hyp8, hyp9;
      end;
      forall p.
          (exists x. p = formsubst i x /\ x IN cl1 /\ ~(x IN ps1)) \/
          (exists x.
               p = formsubst i x /\
               (exists x'.
                    x = formsubst (rename cl2 (FVS cl1)) x' /\ x' IN cl2) /\
               ~(x IN ps2))
          ==> literal p [sufficient5] by REPEAT STRIP_TAC, hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, first, second;
      forall p.
          p IN
          IMAGE (formsubst i) (cl1 DIFF ps1) UNION
          IMAGE (formsubst i)
          (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 DIFF ps2)
          ==> literal p [sufficient4] by REWRITE_TAC [IN_IMAGE; IN_UNION; IN_DIFF], sufficient5;
    qed by EXPAND_TAC "cl2'", hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, sufficient4;
  end;
  forall cl1 cl2 cl2' ps1 ps2 i.
      clause cl1 /\
      clause cl2 /\
      (~(forall v. holds M v (interp cl1)) \/
       ~(forall v. holds M v (interp cl2))) /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> clause (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)) [sufficient2] by REWRITE_TAC [clause; IMAGE_UNION; FINITE_UNION], sufficient3;
  (forall cl. cl IN hyps ==> clause cl) /\
  (forall cl1 cl2 cl2' ps1 ps2 i.
       clause cl1 /\
       clause cl2 /\
       (~(forall v. holds M v (interp cl1)) \/
        ~(forall v. holds M v (interp cl2))) /\
       IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
       ps1 SUBSET cl1 /\
       ps2 SUBSET cl2' /\
       ~(ps1 = {}) /\
       ~(ps2 = {}) /\
       (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
       mgu (ps1 UNION {~~ p | p IN ps2}) = i
       ==> clause
           (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2))) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC semresproof_INDUCT, sufficient;
|miz}));;

let QFREE_HOLDS_PHOLDS = Miz3_inline.prove
 (`!p. qfree(p) ==> (holds M v p <=> pholds (holds M v) p)`,
  ("@binding:Logic/positive.ml:761:4:QFREE_HOLDS_PHOLDS:0", {miz|parameter M be (?234281->bool)#(num->(?234281)list->?234281)#(num->(?234281)list->bool);
parameter v be num->?234281;
forall p. qfree p ==> (holds M v p <=> pholds (holds M v) p)
proof
  (qfree False ==> (holds M v False <=> pholds (holds M v) False)) /\
  (forall a0 a1.
       qfree (Atom a0 a1)
       ==> (holds M v (Atom a0 a1) <=> pholds (holds M v) (Atom a0 a1))) /\
  (forall a0 a1.
       (qfree a0 ==> (holds M v a0 <=> pholds (holds M v) a0)) /\
       (qfree a1 ==> (holds M v a1 <=> pholds (holds M v) a1))
       ==> qfree (a0 --> a1)
       ==> (holds M v (a0 --> a1) <=> pholds (holds M v) (a0 --> a1))) /\
  (forall a0 a1.
       (qfree a1 ==> (holds M v a1 <=> pholds (holds M v) a1))
       ==> qfree (!! a0 a1)
       ==> (holds M v (!! a0 a1) <=> pholds (holds M v) (!! a0 a1))) [sufficient] by SIMP_TAC [HOLDS; PHOLDS; qfree];
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let LIFTING_FALSIFY = Miz3_inline.prove
 (`!p M w. qfree(p) /\ (!v. holds M v p)
           ==> pholds (holds M w) (formsubst i p)`,
  ("@binding:Logic/positive.ml:765:4:LIFTING_FALSIFY:0", {miz|parameter i be num->term;
!p (M:(?234312->bool)#(num->(?234312)list->?234312)#(num->(?234312)list->bool)) w. (qfree p /\ (forall v. holds M v p)
==> pholds (holds M w) (formsubst i p)) by SIMP_TAC
  [GSYM
     (Miz3_import_facts.get
        "@binding:Logic/positive.ml:761:4:QFREE_HOLDS_PHOLDS:0");
  QFREE_FORMSUBST;
  HOLDS_FORMSUBST];
|miz}));;

let LIFTING_FALSITY_CLAUSE = Miz3_inline.prove
 (`clause A /\ (!v:num->A. holds M v (interp A)) /\ A' instance_of A
   ==> pholds (holds M w) (interp A')`,
  ("@binding:Logic/positive.ml:770:4:LIFTING_FALSITY_CLAUSE:0", {miz|parameter A A' be form->bool;
parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
parameter w be num->A;
clause A /\ (forall v. holds M v (interp A)) /\ A' instance_of A
==> pholds (holds M w) (interp A')
proof
  assume clause A /\ (forall v. holds M v (interp A)) /\ A' instance_of A [hyp];
  clause A [part] by MESON_TAC, hyp;
  forall v. holds M v (interp A) [part2] by MESON_TAC, hyp;
  A' instance_of A [part3] by MESON_TAC, hyp;
  now [sufficient2]
    let i be num->term;
    thus pholds (holds M w) (interp (IMAGE (formsubst i) A))
    proof
      pholds (holds M w) (formsubst i (interp A)) [first] by ASM_MESON_TAC
        [Miz3_import_facts.get "@binding:Logic/positive.ml:765:4:LIFTING_FALSIFY:0";
        QFREE_INTERP], part, part2;
      pholds (holds M w) (formsubst i (interp A))
      ==> pholds (holds M w) (interp (IMAGE (formsubst i) A)) [second]
      proof
        (exists p. p IN A /\ pholds (holds M w o formsubst i) p)
        ==> (exists p. p IN IMAGE (formsubst i) A /\ pholds (holds M w) p) [sufficient3] by ASM_MESON_TAC [IN_IMAGE; clause; QFREE_LITERAL; PHOLDS_FORMSUBST], part, part2;
      qed by ASM_SIMP_TAC
        [PHOLDS_INTERP;
        IMAGE_FORMSUBST_CLAUSE;
        FINITE_IMAGE;
        CLAUSE_FINITE;
        PHOLDS_FORMSUBST;
        QFREE_INTERP], part, part2, sufficient3;
    qed by SUBGOAL_THEN
      `pholds (holds M (w:num->A)) (formsubst i (interp A))` MP_TAC, part, part2, first, second;
  end;
  (exists i. A' = IMAGE (formsubst i) A)
  ==> pholds (holds M w) (interp A') [sufficient] by DISCH_THEN (X_CHOOSE_THEN `i:num->term` SUBST1_TAC), part, part2, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [instance_of])), part, part2, part3, sufficient;
|miz}));;

let SEMRESOLUTION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\
   ~(?M:(term->bool)#(num->term list->term)#(num->term list->bool).
        interpretation (language(IMAGE interp hyps)) M /\ ~(Dom M = {}) /\
        M satisfies (IMAGE interp hyps))
   ==> !M:(A->bool)#(num->A list->A)#(num->A list->bool).
           semresproof M hyps {}`,
  ("@binding:Logic/positive.ml:782:4:SEMRESOLUTION_COMPLETE:0", {miz|parameter hyps be (form->bool)->bool;
(forall cl. cl IN hyps ==> clause cl) /\
~(exists M.
      interpretation (language (IMAGE interp hyps)) M /\
      ~(Dom M = ({} :term->bool)) /\
      M satisfies IMAGE interp hyps)
==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     semresproof M hyps {})
proof
  assume (forall cl. cl IN hyps ==> clause cl) /\
  ~(exists M.
        (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
        (language (IMAGE interp hyps))
        M /\
        ~(Dom M = {}) /\
        M satisfies IMAGE interp hyps) [hyp];
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  forall p. p IN IMAGE interp hyps ==> qfree p [first] by (REWRITE_TAC [IN_IMAGE] THEN ASM_MESON_TAC [QFREE_INTERP]), hyp;
  ~(exists d.
        d psatisfies
        {formsubst v' p | (forall x.
                               v' x IN
                               herbase (functions (IMAGE interp hyps))) /\
                          p IN IMAGE interp hyps})
  ==> semresproof M hyps {} [second]
  proof
    assume ~(exists d.
          d psatisfies
          {formsubst v' p | (forall x.
                                 v' x IN
                                 herbase (functions (IMAGE interp hyps))) /\
                            p IN IMAGE interp hyps}) [hyp2];
    ~psatisfiable
     {interp cl | cl IN
                  {IMAGE (formsubst v') cl | cl IN hyps /\
                                             (forall x.
                                                  v' x IN
                                                  herbase
                                                  (functions
                                                  (IMAGE interp hyps)))}} [first2]
    proof
      now [sufficient6]
        let d be form->bool;
        thus (forall p.
             p IN
             {interp cl | cl IN
                          {IMAGE (formsubst v') cl | cl IN hyps /\
                                                     (forall x.
                                                          v' x IN
                                                          herbase
                                                          (functions
                                                          (IMAGE interp hyps)))}}
             ==> pholds d p)
        ==> d psatisfies
            {formsubst v' p | (forall x.
                                   v' x IN
                                   herbase (functions (IMAGE interp hyps))) /\
                              p IN IMAGE interp hyps}
        proof
          (forall p cl v cl'.
               ((cl' IN hyps /\
                 (forall x. v x IN herbase (functions (IMAGE interp hyps)))) /\
                cl = IMAGE (formsubst v) cl') /\
               p = interp cl
               ==> pholds d (interp (IMAGE (formsubst v) cl')))
          ==> (forall p v p' x.
                   ((forall x. v x IN herbase (functions (IMAGE interp hyps))) /\
                    p' = interp x /\
                    x IN hyps) /\
                   p = formsubst v p'
                   ==> pholds d (formsubst v (interp x))) [sufficient8] by (ASM_SIMP_TAC [PHOLDS_INTERP_IMAGE] THEN MESON_TAC []), hyp;
          (forall p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl IN hyps /\
                                                       (forall x.
                                                            v' x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE interp hyps)))}}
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
                            {IMAGE (formsubst v') cl | cl IN hyps /\
                                                       (forall x.
                                                            v' x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE interp
                                                            hyps)))}}
               ==> pholds v p)
          ==> v psatisfies
              {formsubst v' p | (forall x.
                                     v' x IN
                                     herbase (functions (IMAGE interp hyps))) /\
                                p IN IMAGE interp hyps} [sufficient5] by X_GEN_TAC `d:form->bool`, hyp, sufficient6;
      (exists v.
           forall p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl IN hyps /\
                                                       (forall x.
                                                            v' x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE interp
                                                            hyps)))}}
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
                             {IMAGE (formsubst v') cl | cl IN hyps /\
                                                        (forall x.
                                                             v' x IN
                                                             herbase
                                                             (functions
                                                             (IMAGE interp
                                                             hyps)))}}
                ==> pholds v p) [sufficient3] by FIRST_X_ASSUM
        (fun th ->
           then_ (MP_TAC th)
             (MATCH_MP_TAC (TAUT `(b ==> a) ==> ~a ==> ~b`))), hyp, hyp2, sufficient4;
    qed by REWRITE_TAC [psatisfiable], sufficient3;
    ~psatisfiable
     {interp cl | cl IN
                  {IMAGE (formsubst v') cl | cl IN hyps /\
                                             (forall x.
                                                  v' x IN
                                                  herbase
                                                  (functions
                                                  (IMAGE interp hyps)))}}
    ==> semresproof M hyps {} [second2]
    proof
      forall cl.
          cl IN
          {IMAGE (formsubst v') cl | cl IN hyps /\
                                     (forall x.
                                          v' x IN
                                          herbase
                                          (functions (IMAGE interp hyps)))}
          ==> clause cl [first3] by (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN ASM_SIMP_TAC [IMAGE_FORMSUBST_CLAUSE]), hyp, hyp2;
      (forall w.
           psemresproof w
           {IMAGE (formsubst v') cl | cl IN hyps /\
                                      (forall x.
                                           v' x IN
                                           herbase
                                           (functions (IMAGE interp hyps)))}
           {})
      ==> semresproof M hyps {} [second3]
      proof
        psemresproof (holds M (@x. true))
        {IMAGE (formsubst v') cl | cl IN hyps /\
                                   (forall x.
                                        v' x IN
                                        herbase (functions (IMAGE interp hyps)))}
        {}
        ==> semresproof M hyps {} [sufficient11]
        proof
          set w = @(x :num->A). true [definition];
          (@x. true) = w [fold] by SYM, definition;
          psemresproof (holds M w)
          {IMAGE (formsubst v') cl | cl IN hyps /\
                                     (forall x.
                                          v' x IN
                                          herbase (functions (IMAGE interp hyps)))}
          {}
          ==> semresproof M hyps {} [result3]
          proof
            set ghyps = {IMAGE (formsubst v') cl | cl IN hyps /\
                                       (forall x.
                                            v' x IN
                                            herbase (functions (IMAGE interp hyps)))} [definition2];
            {IMAGE (formsubst v') cl | cl IN hyps /\
                                       (forall x.
                                            v' x IN
                                            herbase (functions (IMAGE interp hyps)))} =
            ghyps [fold2] by SYM, definition2;
            forall cl0.
                psemresproof (holds M w) ghyps cl0
                ==> (exists cl. semresproof M hyps cl /\ cl0 instance_of cl) [first4]
            proof
              (forall cl.
                   cl IN ghyps
                   ==> (exists cl'. semresproof M hyps cl' /\ cl instance_of cl')) /\
              (forall p cl1 cl2.
                   (exists cl. semresproof M hyps cl /\ cl1 instance_of cl) /\
                   (exists cl. semresproof M hyps cl /\ cl2 instance_of cl) /\
                   (~pholds (holds M w) (interp cl1) \/
                    ~pholds (holds M w) (interp cl2)) /\
                   p IN cl1 /\
                   ~~ p IN cl2
                   ==> (exists cl.
                            semresproof M hyps cl /\ resolve p cl1 cl2 instance_of cl)) [sufficient12]
              proof
                thus forall cl.
                    cl IN ghyps
                    ==> (exists cl'. semresproof M hyps cl' /\ cl instance_of cl')
                proof
                  forall cl.
                      cl IN
                      {IMAGE (formsubst v') cl | cl IN hyps /\
                                                 (forall x.
                                                      v' x IN
                                                      herbase
                                                      (functions (IMAGE interp hyps)))}
                      ==> (exists cl'. semresproof M hyps cl' /\ cl instance_of cl') [sufficient42] by (REWRITE_TAC [IN_IMAGE; instance_of; IN_ELIM_THM] THEN MESON_TAC [semresproof_RULES]), hyp, hyp2, fold, fold2;
                qed by EXPAND_TAC "ghyps", hyp, hyp2, fold, fold2, sufficient42;
                thus forall p cl1 cl2.
                    (exists cl. semresproof M hyps cl /\ cl1 instance_of cl) /\
                    (exists cl. semresproof M hyps cl /\ cl2 instance_of cl) /\
                    (~pholds (holds M w) (interp cl1) \/
                     ~pholds (holds M w) (interp cl2)) /\
                    p IN cl1 /\
                    ~~ p IN cl2
                    ==> (exists cl.
                             semresproof M hyps cl /\ resolve p cl1 cl2 instance_of cl)
                proof
                  now [sufficient13]
                    let p be form;
                    let A' B' be form->bool;
                    thus (exists cl. semresproof M hyps cl /\ A' instance_of cl) /\
                    (exists cl. semresproof M hyps cl /\ B' instance_of cl) /\
                    (~pholds (holds M w) (interp A') \/ ~pholds (holds M w) (interp B')) /\
                    p IN A' /\
                    ~~ p IN B'
                    ==> (exists cl.
                             semresproof M hyps cl /\ resolve p A' B' instance_of cl)
                    proof
                      now [sufficient14]
                        let A be form->bool;
                        assume semresproof M hyps A [hyp3];
                        assume A' instance_of A [hyp4];
                        thus (exists cl. semresproof M hyps cl /\ B' instance_of cl) /\
                        (~pholds (holds M w) (interp A') \/ ~pholds (holds M w) (interp B')) /\
                        p IN A' /\
                        ~~ p IN B'
                        ==> (exists cl.
                                 semresproof M hyps cl /\ resolve p A' B' instance_of cl)
                        proof
                          now [sufficient15]
                            let B be form->bool;
                            assume semresproof M hyps B [hyp5];
                            assume B' instance_of B [hyp6];
                            assume ~pholds (holds M w) (interp A') \/ ~pholds (holds M w) (interp B') [hyp7];
                            assume p IN A' [hyp8];
                            assume ~~ p IN B' [hyp9];
                            thus exists cl. semresproof M hyps cl /\ resolve p A' B' instance_of cl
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
                              ==> (exists cl.
                                       semresproof M hyps cl /\ resolve p A' B' instance_of cl) [sufficient16]
                              proof
                                set C = IMAGE (formsubst (rename B (FVS A))) B [definition3];
                                IMAGE (formsubst (rename B (FVS A))) B = C [fold3] by SYM, definition3;
                                FINITE (FVS A) /\ clause B [first5] by ASM_MESON_TAC [FVS_CLAUSE_FINITE; SEMRESPROOF_CLAUSE], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3;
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
                                         semresproof M hyps cl /\ resolve p A' B' instance_of cl) [second4]
                                proof
                                  now [sufficient19]
                                    assume FVS C INTER FVS A = {} [hyp10];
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
                                             semresproof M hyps cl /\ resolve p A' B' instance_of cl)
                                    proof
                                      now [sufficient21]
                                        let j be num->term;
                                        assume forall x. termsubst j (termsubst (rename B (FVS A)) x) = x [hyp11];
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
                                                 semresproof M hyps cl /\ resolve p A' B' instance_of cl)
                                        proof
                                          clause A /\ clause C /\ FVS A INTER FVS C = {} /\ B' instance_of C [first6]
                                          proof
                                            clause A [branch] by ASM_MESON_TAC [SEMRESPROOF_CLAUSE], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11;
                                            clause C [branch2] by ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE; SEMRESPROOF_CLAUSE], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11;
                                            FVS A INTER FVS C = {} [branch3] by (ONCE_REWRITE_TAC [INTER_COMM] THEN ASM_REWRITE_TAC []), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11;
                                            B' instance_of C [branch4]
                                            proof
                                              now [sufficient24]
                                                let k be num->term;
                                                thus exists i. IMAGE (formsubst k) B = IMAGE (formsubst i) C
                                                proof
                                                  exists i.
                                                      IMAGE (formsubst k) B =
                                                      IMAGE (formsubst i o formsubst (rename B (FVS A))) B [sufficient26]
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
                                                               (Fn s l)) [sufficient28]
                                                      proof
                                                        thus forall v.
                                                            termsubst k (V v) =
                                                            (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) (V v) by ASM_REWRITE_TAC [termsubst; GSYM TERMSUBST_TERMSUBST; o_THM], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold3, hyp10, hyp11;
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
                                                                  l [sufficient29]
                                                          proof
                                                            let l be (term)list;
                                                            assume ALL
                                                            (\x.
                                                                 termsubst k x =
                                                                 termsubst (termsubst k o j) (termsubst (rename B (FVS A)) x))
                                                            l [hyp12];
                                                            ALL
                                                            (\x.
                                                                 termsubst k x =
                                                                 (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) x)
                                                            l [sufficient30] by ASM_REWRITE_TAC [o_THM], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp12;
                                                          qed by MATCH_MP_TAC MAP_EQ, sufficient30;
                                                        qed by SIMP_TAC [termsubst; term_INJ; o_THM; GSYM MAP_o], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, sufficient29;
                                                      end;
                                                      forall x.
                                                          termsubst k x =
                                                          (termsubst (termsubst k o j) o termsubst (rename B (FVS A))) x [sufficient27] by MATCH_MP_TAC term_INDUCT, sufficient28;
                                                    qed by REWRITE_TAC [FUN_EQ_THM], sufficient27;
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
                                                          B [sufficient31] by (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM] THEN ASM_MESON_TAC [SEMRESPROOF_CLAUSE; clause; QFREE_LITERAL]), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold3, hyp10, hyp11;
                                                    qed by REWRITE_TAC [GSYM FORMSUBST_TERMSUBST_LEMMA], sufficient31;
                                                  qed by SUBGOAL_THEN
                                                    `termsubst k = termsubst (termsubst k o j) o termsubst (rename B (FVS A))`
                                                    MP_TAC, hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, first7, second5;
                                                  exists i.
                                                      IMAGE (formsubst k) B =
                                                      IMAGE (formsubst i) (IMAGE (formsubst (rename B (FVS A))) B) [sufficient25] by REWRITE_TAC [GSYM IMAGE_o], sufficient26;
                                                qed by EXPAND_TAC "C", hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, sufficient25;
                                              end;
                                              (exists i. B' = IMAGE (formsubst i) B)
                                              ==> (exists i. B' = IMAGE (formsubst i) C) [sufficient23] by DISCH_THEN (X_CHOOSE_THEN `k:num->term` SUBST1_TAC), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, sufficient24;
                                              B' instance_of B ==> B' instance_of C [sufficient22] by REWRITE_TAC [instance_of], sufficient23;
                                            qed by MATCH_MP_TAC, sufficient22, hyp6;
                                          qed by REPEAT CONJ_TAC, hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, branch, branch2, branch3, branch4;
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
                                                   semresproof M hyps cl /\ resolve p A' B' instance_of cl) [second6]
                                          proof
                                            now [sufficient32]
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
                                                       semresproof M hyps cl /\ resolve p A' B' instance_of cl)
                                              proof
                                                now [sufficient33]
                                                  assume A1 SUBSET A [hyp13];
                                                  assume B1 SUBSET C [hyp14];
                                                  assume ~(A1 = {}) [hyp15];
                                                  assume ~(B1 = {}) [hyp16];
                                                  assume exists i. Unifies i (A1 UNION {~~ l | l IN B1}) [hyp17];
                                                  thus (forall j.
                                                       ismgu (A1 UNION {~~ l | l IN B1}) j
                                                       ==> resolve p A' B' instance_of
                                                           IMAGE (formsubst j) (A DIFF A1 UNION C DIFF B1))
                                                  ==> (exists cl.
                                                           semresproof M hyps cl /\ resolve p A' B' instance_of cl)
                                                  proof
                                                    ismgu (A1 UNION {~~ l | l IN B1}) (mgu (A1 UNION {~~ l | l IN B1})) [first8]
                                                    proof
                                                      FINITE A1 [branch5] by ASM_MESON_TAC [SEMRESPROOF_CLAUSE; clause; FINITE_SUBSET], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                      FINITE {~~ l | l IN B1} [branch6]
                                                      proof
                                                        {~~ l | l IN B1} = IMAGE ~~ B1 [first9] by (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                        FINITE (IMAGE ~~ B1) [second7] by ASM_MESON_TAC [SEMRESPROOF_CLAUSE; clause; FINITE_SUBSET; FINITE_IMAGE], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                      qed by SUBGOAL_THEN `{~~l | l IN B1} = IMAGE (~~) B1` SUBST1_TAC, hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, first9, second7;
                                                      forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p [branch7]
                                                      proof
                                                        forall p. p IN A1 \/ (exists l. l IN B1 /\ p = ~~ l) ==> qfree p [sufficient37] by ASM_MESON_TAC
                                                          [SEMRESPROOF_CLAUSE;
                                                          clause;
                                                          QFREE_LITERAL;
                                                          SUBSET;
                                                          IMAGE_FORMSUBST_CLAUSE;
                                                          QFREE_NEGATE], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17;
                                                      qed by REWRITE_TAC [IN_UNION; IN_ELIM_THM], sufficient37;
                                                      (FINITE A1 /\ FINITE {~~ l | l IN B1}) /\
                                                      (forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p) [sufficient36] by REPEAT CONJ_TAC, hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, branch5, branch6, branch7;
                                                      FINITE (A1 UNION {~~ l | l IN B1}) /\
                                                      (forall p. p IN A1 UNION {~~ l | l IN B1} ==> qfree p) /\
                                                      (exists i. Unifies i (A1 UNION {~~ l | l IN B1})) [sufficient35] by ASM_REWRITE_TAC [FINITE_UNION], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, sufficient36;
                                                    qed by MATCH_MP_TAC ISMGU_MGU, sufficient35;
                                                    resolve p A' B' instance_of
                                                    IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                    (A DIFF A1 UNION C DIFF B1)
                                                    ==> (exists cl.
                                                             semresproof M hyps cl /\ resolve p A' B' instance_of cl) [second8]
                                                    proof
                                                      now [sufficient38]
                                                        assume resolve p A' B' instance_of
                                                        IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                        (A DIFF A1 UNION C DIFF B1) [hyp18];
                                                        thus semresproof M hyps
                                                        (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                        (A DIFF A1 UNION C DIFF B1)) /\
                                                        resolve p A' B' instance_of
                                                        IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                        (A DIFF A1 UNION C DIFF B1)
                                                        proof
                                                          exists cl2.
                                                              semresproof M hyps A /\
                                                              semresproof M hyps cl2 /\
                                                              (~(forall v. holds M v (interp A)) \/
                                                               ~(forall v. holds M v (interp cl2))) /\
                                                              IMAGE (formsubst (rename cl2 (FVS A))) cl2 = C /\
                                                              A1 SUBSET A /\
                                                              B1 SUBSET C /\
                                                              ~(A1 = {}) /\
                                                              ~(B1 = {}) /\
                                                              (exists i. Unifies i (A1 UNION {~~ p | p IN B1})) /\
                                                              mgu (A1 UNION {~~ p | p IN B1}) = mgu (A1 UNION {~~ l | l IN B1}) [sufficient40]
                                                          proof
                                                            take B;
                                                            ~(forall v. holds M v (interp A)) \/ ~(forall v. holds M v (interp B)) [sufficient41] by ASM_MESON_TAC
                                                              [SEMRESPROOF_CLAUSE;
                                                              Miz3_import_facts.get
                                                                "@binding:Logic/positive.ml:770:4:LIFTING_FALSITY_CLAUSE:0"], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18;
                                                          qed by ASM_REWRITE_TAC [], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, sufficient41;
                                                          semresproof M hyps
                                                          (IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                          (A DIFF A1 UNION C DIFF B1)) [sufficient39] by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL semresproof_RULES)), sufficient40;
                                                        qed by ASM_REWRITE_TAC [], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, hyp18, sufficient39;
                                                      end;
                                                    qed by DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (EXISTS_TAC (rand (concl th)))), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, sufficient38;
                                                    (ismgu (A1 UNION {~~ l | l IN B1}) (mgu (A1 UNION {~~ l | l IN B1}))
                                                     ==> resolve p A' B' instance_of
                                                         IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))
                                                         (A DIFF A1 UNION C DIFF B1))
                                                    ==> (exists cl.
                                                             semresproof M hyps cl /\ resolve p A' B' instance_of cl) [sufficient34] by ANTS_TAC, hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, first8, second8;
                                                  qed by DISCH_THEN ((o) MP_TAC (SPEC `mgu (A1 UNION {~~ l | l IN B1})`)), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, hyp13, hyp14, hyp15, hyp16, hyp17, sufficient34;
                                                end;
                                              qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, sufficient33;
                                            end;
                                          qed by DISCH_THEN
                                            (X_CHOOSE_THEN `A1:form->bool`
                                               (X_CHOOSE_THEN `B1:form->bool` MP_TAC)), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, sufficient32;
                                        qed by ANTS_TAC, hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, hyp11, first6, second6;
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
                                               semresproof M hyps cl /\ resolve p A' B' instance_of cl) [sufficient20] by DISCH_THEN
                                        (X_CHOOSE_THEN `j:num->term` ((o) ASSUME_TAC CONJUNCT1)), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, sufficient21;
                                    qed by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
                                      [FUN_EQ_THM; o_THM; I_DEF; BETA_THM], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, hyp10, sufficient20;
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
                                           semresproof M hyps cl /\ resolve p A' B' instance_of cl) [sufficient18] by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, sufficient19;
                                qed by ASM_REWRITE_TAC [renaming], hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, sufficient18;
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
                                         semresproof M hyps cl /\ resolve p A' B' instance_of cl) [sufficient17] by ANTS_TAC, hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, first5, second4;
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
                                         semresproof M hyps cl /\ resolve p A' B' instance_of cl) [result] by MP_TAC (SPECL [`B:form->bool`; `FVS(A)`] rename), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fold3, sufficient17;
                              qed by SUBS, definition3, result;
                            qed by MP_TAC
                              (SPECL
                                 [`A:form->bool`;
                                 `IMAGE (formsubst (rename B (FVS A))) B`;
                                 `A':form->bool`;
                                 `B':form->bool`;
                                 `resolve p A' B'`;
                                 `p:form`] LIFTING_LEMMA), hyp, hyp2, fold, fold2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient16;
                          end;
                        qed by DISCH_THEN
                          (CONJUNCTS_THEN2
                             (X_CHOOSE_THEN `B:form->bool` STRIP_ASSUME_TAC)
                             (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)), hyp, hyp2, fold, fold2, hyp3, hyp4, sufficient15;
                      end;
                    qed by DISCH_THEN
                      (CONJUNCTS_THEN2
                         (X_CHOOSE_THEN `A:form->bool` STRIP_ASSUME_TAC) MP_TAC), hyp, hyp2, fold, fold2, sufficient14;
                  end;
                qed by MAP_EVERY X_GEN_TAC
                  [`p:form`;
                  `A':form->bool`;
                  `B':form->bool`], hyp, hyp2, fold, fold2, sufficient13;
              end;
            qed by MATCH_MP_TAC psemresproof_INDUCT, sufficient12;
            (forall cl0.
                 psemresproof (holds M w) ghyps cl0
                 ==> (exists cl. semresproof M hyps cl /\ cl0 instance_of cl))
            ==> psemresproof (holds M w) ghyps {}
            ==> semresproof M hyps {} [second9]
            proof
              (exists cl. semresproof M hyps cl /\ {} instance_of cl)
              ==> semresproof M hyps {} [sufficient44] by MESON_TAC [INSTANCE_OF_EMPTY], hyp, hyp2, fold, fold2;
              (psemresproof (holds M w) ghyps {}
               ==> (exists cl. semresproof M hyps cl /\ {} instance_of cl))
              ==> psemresproof (holds M w) ghyps {}
              ==> semresproof M hyps {} [sufficient43] by MATCH_MP_TAC (TAUT `(b ==> c) ==> (a ==> b) ==> (a ==> c)`), sufficient44;
            qed by DISCH_THEN ((o) MP_TAC (SPEC `{}:form->bool`)), hyp, hyp2, fold, fold2, sufficient43;
            psemresproof (holds M w) ghyps {} ==> semresproof M hyps {} [result2] by SUBGOAL_THEN
              `!cl0. psemresproof (holds M (w:num->A)) ghyps cl0
                       ==> ?cl. semresproof M hyps cl /\ cl0 instance_of cl`
              MP_TAC, hyp, hyp2, fold, fold2, first4, second9;
          qed by SUBS, definition2, result2;
        qed by SUBS, definition, result3;
      qed by DISCH_THEN ((o) MP_TAC (SPEC `holds M (@x:num->A. T)`)), hyp, hyp2, sufficient11;
      ((forall cl.
            cl IN
            {IMAGE (formsubst v') cl | cl IN hyps /\
                                       (forall x.
                                            v' x IN
                                            herbase
                                            (functions (IMAGE interp hyps)))}
            ==> clause cl)
       ==> (forall w.
                psemresproof w
                {IMAGE (formsubst v') cl | cl IN hyps /\
                                           (forall x.
                                                v' x IN
                                                herbase
                                                (functions
                                                (IMAGE interp hyps)))}
                {}))
      ==> semresproof M hyps {} [sufficient10] by ANTS_TAC, hyp, hyp2, first3, second3;
      (forall w.
           (forall cl.
                cl IN
                {IMAGE (formsubst v') cl | cl IN hyps /\
                                           (forall x.
                                                v' x IN
                                                herbase
                                                (functions
                                                (IMAGE interp hyps)))}
                ==> clause cl)
           ==> psemresproof w
               {IMAGE (formsubst v') cl | cl IN hyps /\
                                          (forall x.
                                               v' x IN
                                               herbase
                                               (functions
                                               (IMAGE interp hyps)))}
               {})
      ==> semresproof M hyps {} [sufficient9] by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient10;
    qed by DISCH_THEN
      ((o) MP_TAC
         (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] PSEMRESPROOF_REFUTATION_COMPLETE))), hyp, hyp2, sufficient9;
  qed by SUBGOAL_THEN
    `~(psatisfiable
          {interp cl |
           cl IN {IMAGE(formsubst v) cl | v,cl |
                  cl IN hyps /\
                  (!x. v(x) IN herbase (functions (IMAGE interp hyps)))}})`
    MP_TAC, hyp, hyp2, first2, second2;
  ((forall p. p IN IMAGE interp hyps ==> qfree p)
   ==> ~(exists d.
             d psatisfies
             {formsubst v' p | (forall x.
                                    v' x IN
                                    herbase
                                    (functions (IMAGE interp hyps))) /\
                               p IN IMAGE interp hyps}))
  ==> semresproof M hyps {} [sufficient2] by ANTS_TAC, hyp, first, second;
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
  ==> semresproof M hyps {} [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC (SPEC `IMAGE interp hyps` HERBRAND_THEOREM), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More refined variant based on genuine models and valuations.              *)
(* ------------------------------------------------------------------------- *)

let semresproof2_RULES,semresproof2_INDUCT,semresproof2_CASES =
  new_inductive_definition
  `(!cl. cl IN hyps ==> semresproof2 M hyps cl) /\
   (!cl1 cl2 cl2' ps1 ps2 i.
        semresproof2 M hyps cl1 /\ semresproof2 M hyps cl2 /\
        (~(!v:num->A. valuation M v ==> holds M v (interp cl1)) \/
         ~(!v:num->A. valuation M v ==> holds M v (interp cl2))) /\
        (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2') /\
        ps1 SUBSET cl1 /\ ps2 SUBSET cl2' /\ ~(ps1 = {}) /\ ~(ps2 = {}) /\
        (?i. Unifies i (ps1 UNION {~~p | p IN ps2})) /\
        (mgu (ps1 UNION {~~p | p IN ps2}) = i)
        ==> semresproof2 M hyps
               (IMAGE (formsubst i) ((cl1 DIFF ps1) UNION (cl2' DIFF ps2))))`;;

let SEMRESPROOF2_CLAUSE = Miz3_inline.prove
 (`(!c. c IN hyps ==> clause c) ==> (!c. semresproof2 M hyps c ==> clause c)`,
  ("@binding:Logic/positive.ml:909:4:SEMRESPROOF2_CLAUSE:0", {miz|parameter M be (?234918->bool)#(num->(?234918)list->?234918)#(num->(?234918)list->bool);
parameter hyps be (form->bool)->bool;
(forall c. c IN hyps ==> clause c)
==> (forall c. semresproof2 M hyps c ==> clause c)
proof
  assume forall c. c IN hyps ==> clause c [hyp];
  forall cl1 cl2 cl2' ps1 ps2 i.
      (FINITE cl1 /\ (forall p. p IN cl1 ==> literal p)) /\
      (FINITE cl2 /\ (forall p. p IN cl2 ==> literal p)) /\
      (~(forall v. valuation M v ==> holds M v (interp cl1)) \/
       ~(forall v. valuation M v ==> holds M v (interp cl2))) /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> (FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
           FINITE (IMAGE (formsubst i) (cl2' DIFF ps2))) /\
          (forall p.
               p IN
               IMAGE (formsubst i) (cl1 DIFF ps1) UNION
               IMAGE (formsubst i) (cl2' DIFF ps2)
               ==> literal p) [sufficient3]
  proof
    let cl1 cl2 cl2' ps1 ps2 be form->bool;
    let i be num->term;
    assume (FINITE cl1 /\ (forall p. p IN cl1 ==> literal p)) /\
    (FINITE cl2 /\ (forall p. p IN cl2 ==> literal p)) /\
    (~(forall v. valuation M v ==> holds M v (interp cl1)) \/
     ~(forall v. valuation M v ==> holds M v (interp cl2))) /\
    IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
    ps1 SUBSET cl1 /\
    ps2 SUBSET cl2' /\
    ~(ps1 = {}) /\
    ~(ps2 = {}) /\
    (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
    mgu (ps1 UNION {~~ p | p IN ps2}) = i [hyp2];
    FINITE cl1 [part] by MESON_TAC, hyp2;
    forall p. p IN cl1 ==> literal p [part2] by MESON_TAC, hyp2;
    FINITE cl2 [part3] by MESON_TAC, hyp2;
    forall p. p IN cl2 ==> literal p [part4] by MESON_TAC, hyp2;
    ~(forall v. valuation M v ==> holds M v (interp cl1)) \/
    ~(forall v. valuation M v ==> holds M v (interp cl2)) [part5] by MESON_TAC, hyp2;
    IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' [part6] by MESON_TAC, hyp2;
    ps1 SUBSET cl1 [part7] by MESON_TAC, hyp2;
    ps2 SUBSET cl2' [part8] by MESON_TAC, hyp2;
    ~(ps1 = {}) [part9] by MESON_TAC, hyp2;
    ~(ps2 = {}) [part10] by MESON_TAC, hyp2;
    exists i. Unifies i (ps1 UNION {~~ p | p IN ps2}) [part11] by MESON_TAC, hyp2;
    mgu (ps1 UNION {~~ p | p IN ps2}) = i [part12] by MESON_TAC, hyp2;
    thus FINITE (IMAGE (formsubst i) (cl1 DIFF ps1)) /\
    FINITE (IMAGE (formsubst i) (cl2' DIFF ps2)) by exec_tactic "let lemma = prove ((parse_term \"s DIFF t SUBSET s\"), (SET_TAC [])) in\nASM_MESON_TAC [clause; FINITE_IMAGE; lemma; FINITE_SUBSET]", hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12;
    thus forall p.
        p IN
        IMAGE (formsubst i) (cl1 DIFF ps1) UNION
        IMAGE (formsubst i) (cl2' DIFF ps2)
        ==> literal p
    proof
      now [first]
        let x p be form;
        assume p = formsubst i x [hyp3];
        assume x IN cl1 [hyp4];
        assume ~(x IN ps1) [hyp5];
        thus literal p by ASM_SIMP_TAC [FORMSUBST_LITERAL], hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, hyp3, hyp4, hyp5;
      end;
      now [second]
        let x' x p be form;
        assume p = formsubst i x [hyp6];
        assume x = formsubst (rename cl2 (FVS cl1)) x' [hyp7];
        assume x' IN cl2 [hyp8];
        assume ~(x IN ps2) [hyp9];
        thus literal p by ASM_SIMP_TAC [FORMSUBST_LITERAL], hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, hyp6, hyp7, hyp8, hyp9;
      end;
      forall p.
          (exists x. p = formsubst i x /\ x IN cl1 /\ ~(x IN ps1)) \/
          (exists x.
               p = formsubst i x /\
               (exists x'.
                    x = formsubst (rename cl2 (FVS cl1)) x' /\ x' IN cl2) /\
               ~(x IN ps2))
          ==> literal p [sufficient5] by REPEAT STRIP_TAC, hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, first, second;
      forall p.
          p IN
          IMAGE (formsubst i) (cl1 DIFF ps1) UNION
          IMAGE (formsubst i)
          (IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 DIFF ps2)
          ==> literal p [sufficient4] by REWRITE_TAC [IN_IMAGE; IN_UNION; IN_DIFF], sufficient5;
    qed by EXPAND_TAC "cl2'", hyp, part, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, sufficient4;
  end;
  forall cl1 cl2 cl2' ps1 ps2 i.
      clause cl1 /\
      clause cl2 /\
      (~(forall v. valuation M v ==> holds M v (interp cl1)) \/
       ~(forall v. valuation M v ==> holds M v (interp cl2))) /\
      IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
      ps1 SUBSET cl1 /\
      ps2 SUBSET cl2' /\
      ~(ps1 = {}) /\
      ~(ps2 = {}) /\
      (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
      mgu (ps1 UNION {~~ p | p IN ps2}) = i
      ==> clause (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2)) [sufficient2] by REWRITE_TAC [clause; IMAGE_UNION; FINITE_UNION], sufficient3;
  (forall cl. cl IN hyps ==> clause cl) /\
  (forall cl1 cl2 cl2' ps1 ps2 i.
       clause cl1 /\
       clause cl2 /\
       (~(forall v. valuation M v ==> holds M v (interp cl1)) \/
        ~(forall v. valuation M v ==> holds M v (interp cl2))) /\
       IMAGE (formsubst (rename cl2 (FVS cl1))) cl2 = cl2' /\
       ps1 SUBSET cl1 /\
       ps2 SUBSET cl2' /\
       ~(ps1 = {}) /\
       ~(ps2 = {}) /\
       (exists i. Unifies i (ps1 UNION {~~ p | p IN ps2})) /\
       mgu (ps1 UNION {~~ p | p IN ps2}) = i
       ==> clause
           (IMAGE (formsubst i) (cl1 DIFF ps1 UNION cl2' DIFF ps2))) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC semresproof2_INDUCT, sufficient;
|miz}));;

let QFREE_HOLDS_PHOLDS = Miz3_inline.prove
 (`!p. qfree(p) ==> (holds M v p <=> pholds (holds M v) p)`,
  ("@binding:Logic/positive.ml:920:4:QFREE_HOLDS_PHOLDS:0", {miz|parameter M be (?234933->bool)#(num->(?234933)list->?234933)#(num->(?234933)list->bool);
parameter v be num->?234933;
forall p. qfree p ==> (holds M v p <=> pholds (holds M v) p)
proof
  (qfree False ==> (holds M v False <=> pholds (holds M v) False)) /\
  (forall a0 a1.
       qfree (Atom a0 a1)
       ==> (holds M v (Atom a0 a1) <=> pholds (holds M v) (Atom a0 a1))) /\
  (forall a0 a1.
       (qfree a0 ==> (holds M v a0 <=> pholds (holds M v) a0)) /\
       (qfree a1 ==> (holds M v a1 <=> pholds (holds M v) a1))
       ==> qfree (a0 --> a1)
       ==> (holds M v (a0 --> a1) <=> pholds (holds M v) (a0 --> a1))) /\
  (forall a0 a1.
       (qfree a1 ==> (holds M v a1 <=> pholds (holds M v) a1))
       ==> qfree (!! a0 a1)
       ==> (holds M v (!! a0 a1) <=> pholds (holds M v) (!! a0 a1))) [sufficient] by SIMP_TAC [HOLDS; PHOLDS; qfree];
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let LIFTING_FALSIFY = Miz3_inline.prove
 (`!p M w. qfree(p) /\
           (!v. valuation M v ==> holds M v p) /\
           (!x f l. (f,LENGTH l) IN functions_term(i x) /\
                    ALL (\a. a IN Dom(M)) l
                    ==> Fun M f l IN Dom(M))
           ==> !w. valuation M w ==> pholds (holds M w) (formsubst i p)`,
  ("@binding:Logic/positive.ml:924:4:LIFTING_FALSIFY:0", {miz|parameter i be num->term;
forall p M (w :?234952).
    qfree p /\
    (forall v. valuation M v ==> holds M v p) /\
    (forall x f l.
         f,LENGTH l IN functions_term (i x) /\
         ALL (\(a :?235018). a IN Dom M) l
         ==> Fun M f l IN Dom M)
    ==> (forall w.
             valuation M w ==> pholds (holds M w) (formsubst i p))
proof
  forall p (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool)).
      qfree p /\
      (forall v.
           valuation
           (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool))
           v
           ==> holds
               (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool))
               v
               p) /\
      (forall x f l.
           f,LENGTH l IN functions_term (i x) /\
           ALL
           (\a.
                a IN
                Dom
                (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool)))
           l
           ==> Fun
               (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool))
               f
               l IN
               Dom
               (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool)))
      ==> (forall w.
               valuation
               (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool))
               w
               ==> holds
                   (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool))
                   (termval
                    (M :(?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool))
                    w o
                    i)
                   p) [sufficient]
  proof
    let p be form;
    let M be (?235018->bool)#(num->(?235018)list->?235018)#(num->(?235018)list->bool);
    assume qfree p /\
    (forall v. valuation M v ==> holds M v p) /\
    (forall x f l.
         f,LENGTH l IN functions_term (i x) /\ ALL (\a. a IN Dom M) l
         ==> Fun M f l IN Dom M) [hyp];
    qfree p [part] by MESON_TAC, hyp;
    forall v. valuation M v ==> holds M v p [part2] by MESON_TAC, hyp;
    forall x f l.
        f,LENGTH l IN functions_term (i x) /\ ALL (\a. a IN Dom M) l
        ==> Fun M f l IN Dom M [part3] by MESON_TAC, hyp;
    let w be num->?235018;
    assume valuation M w [hyp2];
    now [sufficient4]
      let v be num;
      thus termval M w (i v) IN Dom M
      proof
        exists any.
            interpretation (functions_term (i v),any) M /\ valuation M w [sufficient5] by ASM_REWRITE_TAC [interpretation], part3, hyp2;
      qed by MATCH_MP_TAC INTERPRETATION_TERMVAL, sufficient5;
    end;
    forall x. termval M w (i x) IN Dom M [sufficient3] by X_GEN_TAC `v:num`, part, part2, part3, hyp2, sufficient4;
    valuation M (termval M w o i) [sufficient2] by REWRITE_TAC [valuation; o_THM], sufficient3;
  qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, sufficient2;
qed by SIMP_TAC [GSYM QFREE_HOLDS_PHOLDS; QFREE_FORMSUBST; HOLDS_FORMSUBST], sufficient;
|miz}));;

let LIFTING_FALSITY_CLAUSE = Miz3_inline.prove
 (`clause A /\ (A' = IMAGE (formsubst i) A) /\
   (!v:num->A. valuation M v ==> holds M v (interp A)) /\
   (!x f l. (f,LENGTH l) IN functions_term(i x) /\
            ALL (\a. a IN Dom(M)) l
            ==> Fun M f l IN Dom(M))
   ==> !w. valuation M w ==> pholds (holds M w) (interp A')`,
  ("@binding:Logic/positive.ml:937:4:LIFTING_FALSITY_CLAUSE:0", {miz|parameter A A' be form->bool;
parameter i be num->term;
parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
clause A /\
A' = IMAGE (formsubst i) A /\
(forall v. valuation M v ==> holds M v (interp A)) /\
(forall x f l.
     f,LENGTH l IN functions_term (i x) /\ ALL (\a. a IN Dom M) l
     ==> Fun M f l IN Dom M)
==> (forall w. valuation M w ==> pholds (holds M w) (interp A'))
proof
  assume clause A /\
  A' = IMAGE (formsubst i) A /\
  (forall v. valuation M v ==> holds M v (interp A)) /\
  (forall x f l.
       f,LENGTH l IN functions_term (i x) /\ ALL (\a. a IN Dom M) l
       ==> Fun M f l IN Dom M) [hyp];
  let w be num->A;
  assume valuation M w [hyp2];
  pholds (holds M w) (formsubst i (interp A)) [first]
  proof
    qfree (interp A) /\
    (forall v. valuation M v ==> holds M v (interp A)) /\
    (forall x f l.
         f,LENGTH l IN functions_term (i x) /\ ALL (\a. a IN Dom M) l
         ==> Fun M f l IN Dom M) [sufficient3] by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [QFREE_INTERP]), hyp;
    forall w. valuation M w ==> pholds (holds M w) (formsubst i (interp A)) [sufficient2] by MATCH_MP_TAC LIFTING_FALSIFY, sufficient3;
    valuation M w ==> pholds (holds M w) (formsubst i (interp A)) [sufficient] by SPEC_TAC (`w:num->A`, `w:num->A`), hyp, sufficient2;
  qed by MATCH_MP_TAC, sufficient, hyp2;
  pholds (holds M w) (formsubst i (interp A))
  ==> pholds (holds M w) (interp A') [second]
  proof
    (exists p. p IN A /\ pholds (holds M w o formsubst i) p)
    ==> (exists p. p IN IMAGE (formsubst i) A /\ pholds (holds M w) p) [sufficient4] by ASM_MESON_TAC [IN_IMAGE; clause; QFREE_LITERAL; PHOLDS_FORMSUBST], hyp, hyp2;
  qed by ASM_SIMP_TAC
    [PHOLDS_INTERP;
    IMAGE_FORMSUBST_CLAUSE;
    FINITE_IMAGE;
    CLAUSE_FINITE;
    PHOLDS_FORMSUBST;
    QFREE_INTERP], hyp, hyp2, sufficient4;
qed by SUBGOAL_THEN
  `pholds (holds M (w:num->A)) (formsubst i (interp A))` MP_TAC, hyp, hyp2, first, second;
|miz}));;

let FUNCTIONS_FORM_INTERP = Miz3_inline.prove
 (`!s. FINITE s ==> (functions_form(interp s) = functions s)`,
  ("@binding:Logic/positive.ml:955:4:FUNCTIONS_FORM_INTERP:0", {miz|!s. FINITE s ==> functions_form (interp s) = functions s [1]
proof
  {} = functions {} [2]
    by REWRITE_TAC [functions; NOT_IN_EMPTY; EXTENSION; IN_ELIM_THM; IN_UNIONS];
  functions_form (ITLIST (||) [] False) = functions (set_of_list []) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ITLIST; And_DEF; Or_DEF; Not_DEF; functions_form; set_of_list]),2;
  !h t.
      functions_form (ITLIST (||) t False) = functions (set_of_list t)
      ==> functions_form (ITLIST (||) (CONS h t) False) =
          functions (set_of_list (CONS h t)) [4]
  proof
    let h be form;
    let t be (form)list;
    assume functions_form (ITLIST (||) t False) =
           functions (set_of_list t) [5];
    !x.
    ((x IN functions_form h \/
    (?t'.
     (?f.
          f IN set_of_list t /\
          (!x. (x IN t') = (x IN functions_form f))) /\
     x IN t')) \/
    (?t'.
    (?f.
         f IN set_of_list t /\
         (!x. (x IN t') = (x IN functions_form f))) /\
    x IN t')) =
    (?t'.
    (?f.
        (f = h \/ f IN set_of_list t) /\
        (!x. (x IN t') = (x IN functions_form f))) /\
    x IN t') [6] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),5;
    (functions_form h UNION functions (set_of_list t)) UNION
    functions (set_of_list t) =
    functions (h INSERT set_of_list t) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [functions; IN_INSERT; EXTENSION; IN_ELIM_THM; IN_UNIONS; IN_UNION]),5,6;
    (functions_form h UNION functions_form (ITLIST (||) t False)) UNION
    functions_form (ITLIST (||) t False) =
    functions (h INSERT set_of_list t) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST; And_DEF; Or_DEF; Not_DEF; functions_form; set_of_list]),5,8;
  !l. functions_form (ITLIST (||) l False) = functions (set_of_list l) [9]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  !s.
      FINITE s
      ==> functions_form (ITLIST (||) (list_of_set s) False) =
          functions s [10] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!l. functions_form(ITLIST (||)  l False) = functions(set_of_list l)")
  (fun th -> MESON_TAC [SET_OF_LIST_OF_SET; th])),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interp]),10;
|miz}));;

let FUNCTIONS_IMAGE_INTERP = Miz3_inline.prove
 (`!s. (!c. c IN s ==> FINITE(c))
       ==> (functions (IMAGE interp s) = UNIONS {functions p | p IN s})`,
  ("@binding:Logic/positive.ml:971:4:FUNCTIONS_IMAGE_INTERP:0", {miz|forall s.
    (forall c. c IN s ==> FINITE c)
    ==> functions (IMAGE interp s) = UNIONS {functions p | p IN s}
proof
  let s be (form->bool)->bool;
  assume forall c. c IN s ==> FINITE c [hyp];
  forall p1 p2.
      (exists x. x IN s /\ p1,p2 IN functions_form (interp x)) <=>
      (exists p. p IN s /\ p1,p2 IN UNIONS {functions_form f | f IN p}) [sufficient10] by (REWRITE_TAC [GSYM functions] THEN ASM_MESON_TAC [FUNCTIONS_FORM_INTERP]), hyp;
  forall p1 p2.
      (exists x f. (f = interp x /\ x IN s) /\ p1,p2 IN functions_form f) <=>
      (exists p. p IN s /\ p1,p2 IN UNIONS {functions_form f | f IN p}) [sufficient9] by REWRITE_TAC [UNWIND_THM2; GSYM CONJ_ASSOC], sufficient10;
  forall p1 p2.
      (exists f x. (f = interp x /\ x IN s) /\ p1,p2 IN functions_form f) <=>
      (exists p. p IN s /\ p1,p2 IN UNIONS {functions_form f | f IN p}) [sufficient8] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient9;
  forall p1 p2.
      (exists f.
           (exists x. f = interp x /\ x IN s) /\
           p1,p2 IN functions_form f) <=>
      (exists p. p IN s /\ p1,p2 IN UNIONS {functions_form f | f IN p}) [sufficient7] by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient8;
  forall p1 p2.
      (exists f t.
           t = functions_form f /\
           (exists x. f = interp x /\ x IN s) /\
           p1,p2 IN t) <=>
      (exists p t.
           t = UNIONS {functions_form f | f IN p} /\ p IN s /\ p1,p2 IN t) [sufficient6] by REWRITE_TAC [UNWIND_THM2], sufficient7;
  forall p1 p2.
      (exists f t.
           ((exists x. f = interp x /\ x IN s) /\ t = functions_form f) /\
           p1,p2 IN t) <=>
      (exists p t.
           (p IN s /\ t = UNIONS {functions_form f | f IN p}) /\
           p1,p2 IN t) [sufficient5] by ONCE_REWRITE_TAC [TAUT `(a /\ b) /\ c <=> b /\ a /\ c`], sufficient6;
  forall p1 p2.
      (exists t f.
           ((exists x. f = interp x /\ x IN s) /\ t = functions_form f) /\
           p1,p2 IN t) <=>
      (exists t p.
           (p IN s /\ t = UNIONS {functions_form f | f IN p}) /\
           p1,p2 IN t) [sufficient4] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient5;
  forall p1 p2.
      (exists t.
           (exists f.
                (exists x. f = interp x /\ x IN s) /\
                t = functions_form f) /\
           p1,p2 IN t) <=>
      (exists t.
           (exists p. p IN s /\ t = UNIONS {functions_form f | f IN p}) /\
           p1,p2 IN t) [sufficient3] by ONCE_REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient4;
  forall x.
      (exists t.
           (exists f.
                (exists x. f = interp x /\ x IN s) /\
                t = functions_form f) /\
           x IN t) <=>
      (exists t.
           (exists p. p IN s /\ t = UNIONS {functions_form f | f IN p}) /\
           x IN t) [sufficient2] by GEN_REWRITE_TAC I [FORALL_PAIR_THM], hyp, sufficient3;
  forall x.
      x IN functions (IMAGE interp s) <=>
      x IN UNIONS {functions p | p IN s} [sufficient] by REWRITE_TAC [functions_form; functions; IN_UNIONS; IN_ELIM_THM; IN_IMAGE], sufficient2;
qed by GEN_REWRITE_TAC I [EXTENSION], hyp, sufficient;
|miz}));;

let FUNCTIONS_RESOLVE = Miz3_inline.prove
 (`functions(resolve p cl1 cl2) SUBSET (functions cl1 UNION functions cl2)`,
  ("@binding:Logic/positive.ml:988:4:FUNCTIONS_RESOLVE:0", {miz|parameter p be form;
parameter cl1 cl2 be form->bool;
functions (resolve p cl1 cl2) SUBSET functions cl1 UNION functions cl2
proof
  forall x.
      (exists t.
           (exists f.
                (f IN cl1 /\ ~(f = p) \/ f IN cl2 /\ ~(f = ~~ p)) /\
                t = functions_form f) /\
           x IN t)
      ==> (exists t.
               (exists f. f IN cl1 /\ t = functions_form f) /\ x IN t) \/
          (exists t.
               (exists f. f IN cl2 /\ t = functions_form f) /\ x IN t) [sufficient] by MESON_TAC [];
qed by REWRITE_TAC
  [SUBSET;
  functions;
  IN_UNION;
  resolve;
  IN_DIFF;
  IN_UNION;
  IN_UNIONS;
  IN_ELIM_THM;
  IN_DELETE], sufficient;
|miz}));;

let PSEMRESPROOF_FUNCTIONS = Miz3_inline.prove
 (`(!c. c IN hyps ==> clause c)
   ==> !c. psemresproof M hyps c
           ==> functions c SUBSET functions(IMAGE interp hyps)`,
  ("@binding:Logic/positive.ml:994:4:PSEMRESPROOF_FUNCTIONS:0", {miz|parameter M be form->bool;
parameter hyps be (form->bool)->bool;
(forall c. c IN hyps ==> clause c)
==> (forall c.
         psemresproof M hyps c
         ==> functions c SUBSET functions (IMAGE interp hyps))
proof
  assume forall c. c IN hyps ==> clause c [hyp];
  (forall cl.
       cl IN hyps ==> functions cl SUBSET functions (IMAGE interp hyps)) /\
  (forall p cl1 cl2.
       functions cl1 SUBSET functions (IMAGE interp hyps) /\
       functions cl2 SUBSET functions (IMAGE interp hyps) /\
       (~pholds M (interp cl1) \/ ~pholds M (interp cl2)) /\
       p IN cl1 /\
       ~~ p IN cl2
       ==> functions (resolve p cl1 cl2) SUBSET
           functions (IMAGE interp hyps)) [sufficient]
  proof
    thus forall cl.
        cl IN hyps ==> functions cl SUBSET functions (IMAGE interp hyps)
    proof
      forall cl.
          cl IN hyps ==> functions cl SUBSET UNIONS {functions p | p IN hyps} [sufficient4] by (REWRITE_TAC [SUBSET; IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC []), hyp;
    qed by ASM_SIMP_TAC [FUNCTIONS_IMAGE_INTERP; PSEMRESPROOF_CLAUSE; CLAUSE_FINITE], hyp, sufficient4;
    thus forall p cl1 cl2.
        functions cl1 SUBSET functions (IMAGE interp hyps) /\
        functions cl2 SUBSET functions (IMAGE interp hyps) /\
        (~pholds M (interp cl1) \/ ~pholds M (interp cl2)) /\
        p IN cl1 /\
        ~~ p IN cl2
        ==> functions (resolve p cl1 cl2) SUBSET
            functions (IMAGE interp hyps)
    proof
      now [first]
        let p be form;
        let cl1 cl2 be form->bool;
        assume functions cl1 SUBSET functions (IMAGE interp hyps) [hyp2];
        assume functions cl2 SUBSET functions (IMAGE interp hyps) [hyp3];
        assume ~pholds M (interp cl1) [hyp4];
        assume p IN cl1 [hyp5];
        assume ~~ p IN cl2 [hyp6];
        thus functions (resolve p cl1 cl2) SUBSET functions (IMAGE interp hyps)
        proof
          exists t.
              functions (resolve p cl1 cl2) SUBSET t /\
              t SUBSET functions (IMAGE interp hyps) [sufficient2]
          proof
            take functions cl1 UNION functions cl2;
          qed by (REWRITE_TAC [FUNCTIONS_RESOLVE] THEN ASM_MESON_TAC [SUBSET; IN_UNION]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
        qed by MATCH_MP_TAC SUBSET_TRANS, sufficient2;
      end;
      now [second]
        let p be form;
        let cl1 cl2 be form->bool;
        assume functions cl1 SUBSET functions (IMAGE interp hyps) [hyp7];
        assume functions cl2 SUBSET functions (IMAGE interp hyps) [hyp8];
        assume ~pholds M (interp cl2) [hyp9];
        assume p IN cl1 [hyp10];
        assume ~~ p IN cl2 [hyp11];
        thus functions (resolve p cl1 cl2) SUBSET functions (IMAGE interp hyps)
        proof
          exists t.
              functions (resolve p cl1 cl2) SUBSET t /\
              t SUBSET functions (IMAGE interp hyps) [sufficient3]
          proof
            take functions cl1 UNION functions cl2;
          qed by (REWRITE_TAC [FUNCTIONS_RESOLVE] THEN ASM_MESON_TAC [SUBSET; IN_UNION]), hyp, hyp7, hyp8, hyp9, hyp10, hyp11;
        qed by MATCH_MP_TAC SUBSET_TRANS, sufficient3;
      end;
    qed by REPEAT STRIP_TAC, hyp, first, second;
  end;
qed by MATCH_MP_TAC psemresproof_INDUCT, sufficient;
|miz}));;

let FUNCTIONS_TERM_NOCONSTANTS = Miz3_inline.prove
 (`!t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})`,
  ("@binding:Logic/positive.ml:1008:4:FUNCTIONS_TERM_NOCONSTANTS:0", {miz|!t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {}) [1]
proof
  !(v :num). ~(!x. ~(x = (v :num))) [2] by MESON_TAC [];
  !v. ~({v} = ({} :num->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_SING; NOT_IN_EMPTY]),2;
  !s l.
      ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})) l
      ==> ~(?c.
                c,0 IN
                (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l))
      ==> ~(LIST_UNION (MAP FVT l) = {}) [4]
  proof
    let s be num;
    ?c. c,0 = s,0 \/ c,0 IN {} [5] from MESON_TAC [];
    ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})) ([] :(term)list)
    ==> ~(?c.
    c,0 IN
    (s,LENGTH ([] :(term)list)) INSERT
    LIST_UNION (MAP functions_term ([] :(term)list)))
    ==> ~(LIST_UNION (MAP FVT ([] :(term)list)) = {}) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL; LENGTH; IN_INSERT; MAP; LIST_UNION]),5;
    !h t.
    (ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})) t
    ==> ~(?c. c,0 IN (s,LENGTH t) INSERT LIST_UNION (MAP functions_term t))
    ==> ~(LIST_UNION (MAP FVT t) = {}))
    ==> ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})) (CONS h t)
    ==> ~(?c.
        c,0 IN
        (s,LENGTH (CONS h t)) INSERT
        LIST_UNION (MAP functions_term (CONS h t)))
    ==> ~(LIST_UNION (MAP FVT (CONS h t)) = {}) [7]
    proof
      let h be term;
      let t be (term)list;
      assume ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {}))
             t
             ==> ~(?c.
                       c,0 IN
                       (s,LENGTH t) INSERT
                       LIST_UNION (MAP functions_term t))
             ==> ~(LIST_UNION (MAP FVT t) = {}) [8];
      (~(?c. c,0 IN functions_term h) ==> ~(FVT h = {})) /\
      ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})) t
      ==> ~(?c.
                c,0 = s,SUC (LENGTH t) \/
                c,0 IN functions_term h \/
                c,0 IN LIST_UNION (MAP functions_term t))
      ==> ~(FVT h = {} /\ LIST_UNION (MAP FVT t) = {}) [9]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),8;
      (~(?c. c,0 IN functions_term h) ==> ~(FVT h = {})) /\
      ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})) t
      ==> ~(?c.
                c,0 = s,SUC (LENGTH t) \/
                c,0 IN
                functions_term h UNION
                LIST_UNION (MAP functions_term t))
      ==> ~(FVT h UNION LIST_UNION (MAP FVT t) = {}) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_UNION; EMPTY_UNION]),8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; LENGTH; IN_INSERT; MAP; LIST_UNION]),8,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
  (!(v :num). ~({(v :num)} = {})) /\
  (!s l.
       ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})) l
       ==> ~(?c.
                 c,0 IN
                 (s,LENGTH l) INSERT LIST_UNION (MAP functions_term l))
       ==> ~(LIST_UNION (MAP FVT l) = {})) [11]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,4;
  (!v. ~(?c. c,0 IN functions_term (V v)) ==> ~(FVT (V v) = {})) /\
  (!s l.
       ALL (\t. ~(?c. c,0 IN functions_term t) ==> ~(FVT t = {})) l
       ==> ~(?c. c,0 IN functions_term (Fn s l))
       ==> ~(FVT (Fn s l) = {})) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; NOT_IN_EMPTY; FVT]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),12;
|miz}));;

let HERBASE = Miz3_inline.prove
 (`!t. t IN herbase fns <=>
        functions_term t SUBSET fns /\
        (FVT(t) = if ?c. c,0 IN fns then {} else {0})`,
  ("@binding:Logic/positive.ml:1019:4:HERBASE:0", {miz|parameter fns be num#num->bool;
!t.
    (t IN herbase fns) =
    (functions_term t SUBSET fns /\
     FVT t = (if ?c. c,0 IN fns then {} else {0})) [1]
proof
  let t be term;
  !f tms.
      f,LENGTH tms IN fns /\
      (!x.
           MEM x tms
           ==> functions_term x SUBSET fns /\
               FVT x = (if ?c. c,0 IN fns then {} else {0}))
      ==> (f,LENGTH tms) INSERT LIST_UNION (MAP functions_term tms) SUBSET
          fns /\
          LIST_UNION (MAP FVT tms) =
          (if ?c. c,0 IN fns then {} else {0}) [2]
  proof
    let f be num;
    let tms be (term)list;
    (!x.
    MEM x tms
    ==> functions_term x SUBSET fns /\
    FVT x = (if ?c. c,0 IN fns then {} else {0}))
    ==> f,LENGTH tms IN fns
    ==> (f,LENGTH tms) INSERT LIST_UNION (MAP functions_term tms) SUBSET fns /\
    LIST_UNION (MAP FVT tms) = (if ?c. c,0 IN fns then {} else {0}) [3]
    proof
      assume !x.
                 MEM x tms
                 ==> functions_term x SUBSET fns /\
                     FVT x = (if ?c. c,0 IN fns then {} else {0}) [4];
      assume f,LENGTH tms IN fns [5];
      !x.
          x = f,LENGTH tms \/
          (?x'. x IN x' /\ (?x. MEM x tms /\ x' = functions_term x))
          ==> x IN fns [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [SUBSET]),5,4;
      (f,LENGTH tms) INSERT LIST_UNION (MAP functions_term tms) SUBSET
      fns [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_INSERT; IN_LIST_UNION; GSYM EX_MEM; MEM_MAP]),5,4,6;
      !y.
          (y IN LIST_UNION (MAP FVT tms)) =
          (y IN (if ?c. c,0 IN fns then {} else {0})) [8]
      proof
        let y be num;
        (?c. c,0 IN fns) ==> (?x. MEM x tms /\ y IN {}) = (y IN {}) [9]
        proof
          assume ?c. c,0 IN fns [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [NOT_IN_EMPTY]),5,4,10;
        ~(?c. c,0 IN fns) ==> (?x. MEM x tms /\ y IN {0}) = (y IN {0}) [11]
        proof
          assume ~(?c. c,0 IN fns) [12];
          ~(tms = []) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LENGTH]),5,4,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~(tms:term list = [])")
  (fun th -> ASM_MESON_TAC [th; list_CASES; MEM; LENGTH_EQ_NIL])),5,4,12,13;
        (?x. MEM x tms /\ y IN (if ?c. c,0 IN fns then {} else {0})) =
        (y IN (if ?c. c,0 IN fns then {} else {0})) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),5,4,9,11;
        (?x.
             ~(MEM x tms
               ==> ~(y IN (if ?c. c,0 IN fns then {} else {0})))) =
        (y IN (if ?c. c,0 IN fns then {} else {0})) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IMP]),5,4,14;
        (?x. ~(MEM x tms ==> ~(y IN FVT x))) =
        (y IN (if ?c. c,0 IN fns then {} else {0})) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),5,4,15;
        (?x. y IN FVT x /\ MEM x tms) =
        (y IN (if ?c. c,0 IN fns then {} else {0})) [17] by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
  [TAUT (parse_term "a /\\ b <=> ~(b ==> ~a)")]),5,4,16;
        (?x x'. x' = FVT x /\ y IN x' /\ MEM x tms) =
        (y IN (if ?c. c,0 IN fns then {} else {0})) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),5,4,17;
        (?x x'. x = FVT x' /\ y IN x /\ MEM x' tms) =
        (y IN (if ?c. c,0 IN fns then {} else {0})) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),5,4,18;
        (?x x'. y IN x /\ MEM x' tms /\ x = FVT x') =
        (y IN (if ?c. c,0 IN fns then {} else {0})) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b /\\ c <=> c /\\ a /\\ b")]),5,4,19;
        (?x. y IN x /\ (?x'. MEM x' tms /\ x = FVT x')) =
        (y IN (if ?c. c,0 IN fns then {} else {0})) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; GSYM CONJ_ASSOC]),5,4,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_LIST_UNION; GSYM EX_MEM; MEM_MAP]),5,4,21;
      !x.
          (x IN LIST_UNION (MAP FVT tms)) =
          (x IN (if ?c. c,0 IN fns then {} else {0})) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "y:num")),5,4,8;
      LIST_UNION (MAP FVT tms) = (if ?c. c,0 IN fns then {} else {0}) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),5,4,22;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),5,4,7,23;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !f l.
      f,LENGTH l IN fns /\
      (!x.
           MEM x l
           ==> functions_term x SUBSET fns /\
               FVT x = (if ?c. c,0 IN fns then {} else {0}))
      ==> (f,LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
          fns /\
          LIST_UNION (MAP FVT l) = (if ?c. c,0 IN fns then {} else {0}) [24]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "tms:term list"]),2;
  !f l.
      f,LENGTH l IN fns /\
      ALL
      (\t.
           functions_term t SUBSET fns /\
           FVT t = (if ?c. c,0 IN fns then {} else {0}))
      l
      ==> (f,LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
          fns /\
          LIST_UNION (MAP FVT l) = (if ?c. c,0 IN fns then {} else {0}) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ALL_MEM]),24;
  (~(?c. c,0 IN fns)
   ==> functions_term (V 0) SUBSET fns /\
       FVT (V 0) = (if ?c. c,0 IN fns then {} else {0})) /\
  (!f l.
       f,LENGTH l IN fns /\
       ALL
       (\t.
            functions_term t SUBSET fns /\
            FVT t = (if ?c. c,0 IN fns then {} else {0}))
       l
       ==> functions_term (Fn f l) SUBSET fns /\
           FVT (Fn f l) = (if ?c. c,0 IN fns then {} else {0})) [26]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FVT; functions_term; EMPTY_SUBSET]),25;
  !t.
      herbase fns t
      ==> functions_term t SUBSET fns /\
          FVT t = (if ?c. c,0 IN fns then {} else {0}) [27]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC herbase_INDUCT),26;
  !t.
      t IN herbase fns
      ==> functions_term t SUBSET fns /\
          FVT t = (if ?c. c,0 IN fns then {} else {0}) [28]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) BINDER_CONV LAND_CONV) [IN]),27;
  t IN herbase fns
  ==> functions_term t SUBSET fns /\
      FVT t = (if ?c. c,0 IN fns then {} else {0}) [29]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),28;
  (?c. c,0 IN fns) ==> (!v. {v} = {} ==> V v IN herbase fns) [30]
  proof
    assume ?c. c,0 IN fns [31];
    !v. (!x. ~(x = v)) ==> V v IN herbase fns [32]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [IN; herbase_RULES]),31;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_SING; NOT_IN_EMPTY]),31,32;
  ~(?c. c,0 IN fns) ==> (!v. {v} = {0} ==> V v IN herbase fns) [33]
  proof
    assume ~(?c. c,0 IN fns) [34];
    !v. (!x. (x = v) = x = 0) ==> V v IN herbase fns [35]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [IN; herbase_RULES]),34;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_SING; NOT_IN_EMPTY]),34,35;
  !v. {v} = (if ?c. c,0 IN fns then {} else {0}) ==> V v IN herbase fns [36]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),30,33;
  !v.
      functions_term (V v) SUBSET fns /\
      FVT (V v) = (if ?c. c,0 IN fns then {} else {0})
      ==> V v IN herbase fns [37]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; EMPTY_SUBSET; FVT]),36;
  !f tms.
      ALL
      (\t.
           functions_term t SUBSET fns /\
           FVT t = (if ?c. c,0 IN fns then {} else {0})
           ==> t IN herbase fns)
      tms
      ==> functions_term (Fn f tms) SUBSET fns /\
          FVT (Fn f tms) = (if ?c. c,0 IN fns then {} else {0})
      ==> Fn f tms IN herbase fns [38]
  proof
    let f be num;
    let tms be (term)list;
    FVT (Fn f tms) = (if ?c. c,0 IN fns then {} else {0})
    ==> functions_term (Fn f tms) SUBSET fns
    ==> (!x.
    MEM x tms
    ==> functions_term x SUBSET fns /\
       FVT x = (if ?c. c,0 IN fns then {} else {0})
    ==> x IN herbase fns)
    ==> Fn f tms IN herbase fns [39]
    proof
      assume FVT (Fn f tms) = (if ?c. c,0 IN fns then {} else {0}) [40];
      assume functions_term (Fn f tms) SUBSET fns [41];
      assume !x.
                 MEM x tms
                 ==> functions_term x SUBSET fns /\
                     FVT x = (if ?c. c,0 IN fns then {} else {0})
                 ==> x IN herbase fns [42];
      (!x. x = f,LENGTH tms ==> f,LENGTH tms IN fns)
      ==> f,LENGTH tms IN fns [43]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),42,40;
      !t.
          (!x x'.
               x IN x' /\ MEM t tms /\ x' = functions_term t
               ==> x IN fns)
          ==> MEM t tms
          ==> herbase fns t [44]
      proof
        let t be term;
        MEM t tms
        ==> (!x. x IN functions_term t /\ MEM t tms ==> x IN fns)
        ==> herbase fns t [45]
        proof
          assume MEM t tms [46];
          assume !x. x IN functions_term t /\ MEM t tms ==> x IN fns [47];
          functions_term t SUBSET fns [48]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; IN]),42,40,47,46;
          (?c. c,0 IN fns)
          ==> LIST_UNION (MAP FVT tms) = {}
          ==> FVT t = {} [49]
          proof
            assume ?c. c,0 IN fns [50];
            (!x.
                 ~(?x'.
                       x IN x' /\
                       (?x.
                            MEM x tms /\
                            (!x''. (x'' IN x') = (x'' IN FVT x)))))
            ==> (!x. ~(x IN FVT t)) [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),42,47,46,50;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_LIST_UNION; MEM_MAP; NOT_IN_EMPTY; GSYM EX_MEM]),42,47,46,50,51;
          ~(?c. c,0 IN fns)
          ==> LIST_UNION (MAP FVT tms) = {0}
          ==> FVT t = {0} [52]
          proof
            assume ~(?c. c,0 IN fns) [53];
            ~(FVT t = {}) [54]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [FUNCTIONS_TERM_NOCONSTANTS]),42,47,46,53;
            ~(!x. ~(x IN FVT t))
            ==> (!x.
                     (?x'. x IN x' /\ (?x. MEM x tms /\ x' = FVT x)) =
                     x =
                     0)
            ==> (!x. (x IN FVT t) = x = 0) [55]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),42,47,46,53;
            ~(!x. ~(x IN FVT t))
            ==> (!x. (x IN LIST_UNION (MAP FVT tms)) = x = 0)
            ==> (!x. (x IN FVT t) = x = 0) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_LIST_UNION; MEM_MAP; NOT_IN_EMPTY; GSYM EX_MEM]),42,47,46,53,55;
            ~(FVT t = {})
            ==> LIST_UNION (MAP FVT tms) = {0}
            ==> FVT t = {0} [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN_SING]),42,47,46,53,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(FVT t = {})") MP_TAC),42,47,46,53,54,57;
          LIST_UNION (MAP FVT tms) =
          (if ?c. c,0 IN fns then {} else {0})
          ==> FVT t = (if ?c. c,0 IN fns then {} else {0}) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),42,47,46,49,52;
          FVT (Fn f tms) = (if ?c. c,0 IN fns then {} else {0})
          ==> FVT t = (if ?c. c,0 IN fns then {} else {0}) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FVT]),42,47,46,58;
          FVT t = (if ?c. c,0 IN fns then {} else {0}) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "FVT(Fn f tms) = (if ?c:num. c,0 IN fns then {} else {0})")),42,40,47,46,59;
          functions_term t SUBSET fns /\
          FVT t = (if ?c. c,0 IN fns then {} else {0}) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),42,40,47,46,48,60;
          MEM t tms /\
          functions_term t SUBSET fns /\
          FVT t = (if ?c. c,0 IN fns then {} else {0}) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),42,40,47,46,61;
          t IN herbase fns [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MATCH_MP_TAC
     (REWRITE_RULE [TAUT (parse_term "a ==> b ==> c <=> a /\\ b ==> c")]))),42,40,47,46,62;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [GSYM IN]),42,40,47,46,63;
        (!x. x IN functions_term t /\ MEM t tms ==> x IN fns)
        ==> MEM t tms
        ==> herbase fns t [64]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),42,40,45;
        (functions_term t = functions_term t
         ==> (!x. x IN functions_term t /\ MEM t tms ==> x IN fns))
        ==> MEM t tms
        ==> herbase fns t [65]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),42,40,64;
        (!x.
             x = functions_term t
             ==> (!x. x IN functions_term t /\ MEM t tms ==> x IN fns))
        ==> MEM t tms
        ==> herbase fns t [66]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "functions_term t")))),42,40,65;
        (!x x'.
             x = functions_term t
             ==> x' IN functions_term t /\ MEM t tms
             ==> x' IN fns)
        ==> MEM t tms
        ==> herbase fns t [67]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),42,40,66;
        (!x x'.
             x' = functions_term t
             ==> x IN functions_term t /\ MEM t tms
             ==> x IN fns)
        ==> MEM t tms
        ==> herbase fns t [68]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),42,40,67;
        (!x x'.
             x' = functions_term t
             ==> x IN x' /\ MEM t tms
             ==> x IN fns)
        ==> MEM t tms
        ==> herbase fns t [69]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC []),42,40,68;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c ==> d <=> c ==> a /\\ b ==> d")]),42,40,69;
      !x.
          (!x' x''.
               x' IN x'' /\ MEM x tms /\ x'' = functions_term x
               ==> x' IN fns)
          ==> MEM x tms
          ==> herbase fns x [70]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "t:term")),42,40,44;
      (!x x' x''.
           x' IN x'' /\ MEM x tms /\ x'' = functions_term x
           ==> x' IN fns)
      ==> (!x. MEM x tms ==> herbase fns x) [71]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_FORALL),42,40,70;
      (!x x' x''.
           x IN x'' /\ MEM x' tms /\ x'' = functions_term x'
           ==> x IN fns)
      ==> (!x. MEM x tms ==> herbase fns x) [72]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_FORALL_THM]),42,40,71;
      (!x x' x''.
           x IN x' /\ MEM x'' tms /\ x' = functions_term x''
           ==> x IN fns)
      ==> (!x. MEM x tms ==> herbase fns x) [73]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [SWAP_FORALL_THM]),42,40,72;
      (!x.
           (?x'. x IN x' /\ (?x. MEM x tms /\ x' = functions_term x))
           ==> x IN fns)
      ==> (!x. MEM x tms ==> herbase fns x) [74]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM]),42,40,73;
      (!x. EX (\s. x IN s) (MAP functions_term tms) ==> x IN fns)
      ==> ALL (herbase fns) tms [75]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM; GSYM EX_MEM; MEM_MAP]),42,40,74;
      ((!x. x = f,LENGTH tms ==> f,LENGTH tms IN fns)
       ==> f,LENGTH tms IN fns) /\
      ((!x. EX (\s. x IN s) (MAP functions_term tms) ==> x IN fns)
       ==> ALL (herbase fns) tms) [76]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),42,40,43,75;
      (!x. x = f,LENGTH tms ==> f,LENGTH tms IN fns) /\
      (!x. EX (\s. x IN s) (MAP functions_term tms) ==> x IN fns)
      ==> f,LENGTH tms IN fns /\ ALL (herbase fns) tms [77]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> a') /\\ (b ==> b') ==> a /\\ b ==> a' /\\ b'"))),42,40,76;
      (!x.
           x = f,LENGTH tms \/ EX (\s. x IN s) (MAP functions_term tms)
           ==> x IN fns)
      ==> f,LENGTH tms IN fns /\ ALL (herbase fns) tms [78] by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)");
  FORALL_AND_THM]),42,40,77;
      functions_term (Fn f tms) SUBSET fns
      ==> f,LENGTH tms IN fns /\ ALL (herbase fns) tms [79]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; functions_term; IN_INSERT; IN_LIST_UNION]),42,40,78;
      f,LENGTH tms IN fns /\ ALL (herbase fns) tms [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "functions_term (Fn f tms) SUBSET fns")),42,41,40,79;
      herbase fns (Fn f tms) [81]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL herbase_RULES))),42,41,40,80;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN]),42,41,40,81;
    (!x.
    MEM x tms
    ==> functions_term x SUBSET fns /\
    FVT x = (if ?c. c,0 IN fns then {} else {0})
    ==> x IN herbase fns)
    ==> functions_term (Fn f tms) SUBSET fns /\
    FVT (Fn f tms) = (if ?c. c,0 IN fns then {} else {0})
    ==> Fn f tms IN herbase fns [82]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),39;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ALL_MEM]),82;
  !s l.
      ALL
      (\t.
           functions_term t SUBSET fns /\
           FVT t = (if ?c. c,0 IN fns then {} else {0})
           ==> t IN herbase fns)
      l
      ==> functions_term (Fn s l) SUBSET fns /\
          FVT (Fn s l) = (if ?c. c,0 IN fns then {} else {0})
      ==> Fn s l IN herbase fns [83]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "tms:term list"]),38;
  (!v.
       functions_term (V v) SUBSET fns /\
       FVT (V v) = (if ?c. c,0 IN fns then {} else {0})
       ==> V v IN herbase fns) /\
  (!s l.
       ALL
       (\t.
            functions_term t SUBSET fns /\
            FVT t = (if ?c. c,0 IN fns then {} else {0})
            ==> t IN herbase fns)
       l
       ==> functions_term (Fn s l) SUBSET fns /\
           FVT (Fn s l) = (if ?c. c,0 IN fns then {} else {0})
       ==> Fn s l IN herbase fns) [84]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),37,83;
  !t.
      functions_term t SUBSET fns /\
      FVT t = (if ?c. c,0 IN fns then {} else {0})
      ==> t IN herbase fns [85]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),84;
  functions_term t SUBSET fns /\
  FVT t = (if ?c. c,0 IN fns then {} else {0})
  ==> t IN herbase fns [86]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),85;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),29,86;
|miz}));;

let HERBASE_LEMMA = Miz3_inline.prove
 (`functions_form q SUBSET fns /\
   (!v. i(v) IN herbase fns) /\
   ~(j(x) IN herbase fns) /\
   x IN FV(p)
   ==> ~(formsubst j p = formsubst i q)`,
  ("@binding:Logic/positive.ml:1083:4:HERBASE_LEMMA:0", {miz|parameter fns be num#num->bool;
parameter x be num;
parameter j i be num->term;
parameter p q be form;
functions_form q SUBSET fns /\
(!v. i v IN herbase fns) /\
~(j x IN herbase fns) /\
x IN FV p
==> ~(formsubst j p = formsubst i q) [1]
proof
  formsubst j p = formsubst i q
  ==> x IN FV p
  ==> ~(functions_term (j x) SUBSET fns)
  ==> (!v.
           functions_term (i v) SUBSET fns /\
           FVT (i v) = (if ?c. c,0 IN fns then {} else {0}))
  ==> functions_form q SUBSET fns
  ==> F [2]
  proof
    assume formsubst j p = formsubst i q [3];
    assume x IN FV p [4];
    assume ~(functions_term (j x) SUBSET fns) [5];
    assume !v.
               functions_term (i v) SUBSET fns /\
               FVT (i v) = (if ?c. c,0 IN fns then {} else {0}) [6];
    assume functions_form q SUBSET fns [7];
    !x.
    x IN functions_form q \/ (?y. y IN FV q /\ x IN functions_term (i y))
    ==> x IN fns [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),7,6,5,4,3;
    functions_form q UNION {x | ?y. y IN FV q /\ x IN functions_term (i y)} SUBSET
    fns [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION; IN_ELIM_THM]),7,6,5,4,3,8;
    !fn.
    fn IN functions_term (j x) /\ ~(fn IN fns)
    ==> fn IN
    functions_form p UNION
    {x | ?y. y IN FV p /\ x IN functions_term (j y)} /\
    ~(fn IN fns) [10]
    proof
      let fn be num#num;
      ~(fn IN fns)
      ==> fn IN functions_term (j x)
      ==> fn IN
          functions_form p UNION
          {x | ?y. y IN FV p /\ x IN functions_term (j y)} /\
          ~(fn IN fns) [11]
      proof
        assume ~(fn IN fns) [12];
        assume fn IN functions_term (j x) [13];
        fn IN functions_form p \/
        (?y. y IN FV p /\ fn IN functions_term (j y)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,4,3,13,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_UNION; IN_ELIM_THM]),7,6,4,3,13,12,14;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),7,6,4,3,11;
    !x'.
    x' IN functions_term (j x) /\ ~(x' IN fns)
    ==> x' IN
    functions_form p UNION
    {x | ?y. y IN FV p /\ x IN functions_term (j y)} /\
    ~(x' IN fns) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "fn:num#num")),7,6,4,3,10;
    (?x'. x' IN functions_term (j x) /\ ~(x' IN fns))
    ==> (?x.
    x IN
    functions_form p UNION
    {x | ?y. y IN FV p /\ x IN functions_term (j y)} /\
    ~(x IN fns)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,6,4,3,15;
    ~(!x'. x' IN functions_term (j x) ==> x' IN fns)
    ==> ~(!x.
    x IN
    functions_form p UNION
    {x | ?y. y IN FV p /\ x IN functions_term (j y)}
    ==> x IN fns) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP]),7,6,4,3,16;
    ~(functions_term (j x) SUBSET fns)
    ==> ~(functions_form p UNION {x | ?y. y IN FV p /\ x IN functions_term (j y)} SUBSET
    fns) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),7,6,4,3,17;
    ~(functions_form p UNION {x | ?y. y IN FV p /\ x IN functions_term (j y)} SUBSET
    fns) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(functions_term (j(x:num)) SUBSET fns)")),7,6,5,4,3,18;
    functions_form q UNION {x | ?y. y IN FV q /\ x IN functions_term (i y)} SUBSET
    fns /\
    ~(functions_form p UNION {x | ?y. y IN FV p /\ x IN functions_term (j y)} SUBSET
    fns) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,3,9,19;
    functions_form (formsubst i q) SUBSET fns /\
    ~(functions_form (formsubst j p) SUBSET fns) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FUNCTIONS_FORM]),7,6,5,4,3,20;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "functions_form(formsubst i q) SUBSET fns /\\\n                  ~(functions_form(formsubst j p) SUBSET fns)")
  (fun th -> ASM_MESON_TAC [th])),7,6,5,4,3,21;
  formsubst j p = formsubst i q
  ==> x IN FV p
  ==> ~(FVT (j x) = (if ?c. c,0 IN fns then {} else {0}))
  ==> (!v.
           functions_term (i v) SUBSET fns /\
           FVT (i v) = (if ?c. c,0 IN fns then {} else {0}))
  ==> functions_form q SUBSET fns
  ==> F [22]
  proof
    assume formsubst j p = formsubst i q [23];
    assume x IN FV p [24];
    assume ~(FVT (j x) = (if ?c. c,0 IN fns then {} else {0})) [25];
    assume !v.
               functions_term (i v) SUBSET fns /\
               FVT (i v) = (if ?c. c,0 IN fns then {} else {0}) [26];
    assume functions_form q SUBSET fns [27];
    (?c. c,0 IN fns) ==> (?y. y IN FVT (j x) /\ ~(y IN {})) [28]
    proof
      assume ?c. c,0 IN fns [29];
      ~(!x'. ~(x' IN FVT (j x))) ==> (?y. y IN FVT (j x)) [30]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),27,26,24,23,29;
      ~(FVT (j x) = (if ?c. c,0 IN fns then {} else {0}))
      ==> (?y. y IN FVT (j x) /\ ~(y IN {})) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_SING; NOT_IN_EMPTY]),27,26,24,23,29,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "~(FVT(j(x:num)) = (if ?c:num. c,0 IN fns then {} else {0}))")),27,26,25,24,23,29,31;
    ~(?c. c,0 IN fns) ==> (?y. y IN FVT (j x) /\ ~(y IN {0})) [32]
    proof
      assume ~(?c. c,0 IN fns) [33];
      !x'.
          x' IN functions_term (j x)
          ==> x' IN functions_form p \/
              (?y. y IN FV p /\ x' IN functions_term (j y)) [34]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),27,26,24,23,33;
      functions_term (j x) SUBSET
      functions_form p UNION
      {x | ?y. y IN FV p /\ x IN functions_term (j y)} [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION; IN_ELIM_THM]),27,26,24,23,33,34;
      functions_term (j x) SUBSET functions_form (formsubst j p) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FUNCTIONS_FORM]),27,26,24,23,33,35;
      !x.
          x IN functions_form q \/
          (?y. y IN FV q /\ x IN functions_term (i y))
          ==> x IN fns [37]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),27,26,24,23,33;
      !x.
          x IN
          functions_form q UNION
          {x | ?y. y IN FV q /\ x IN functions_term (i y)}
          ==> x IN fns [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),27,26,24,23,33,37;
      functions_form (formsubst i q) SUBSET fns [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FUNCTIONS_FORM; SUBSET]),27,26,24,23,33,38;
      functions_form (formsubst j p) SUBSET fns [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),27,26,24,23,33,39;
      functions_term (j x) SUBSET functions_form (formsubst j p) /\
      functions_form (formsubst j p) SUBSET fns [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),27,26,24,23,33,36,40;
      ?t. functions_term (j x) SUBSET t /\ t SUBSET fns [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions_form(formsubst j p)")),27,26,24,23,33,41;
      functions_term (j x) SUBSET fns [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),27,26,24,23,33,42;
      ~(?c. c,0 IN functions_term (j x)) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "functions_term(j(x:num)) SUBSET fns")
  (fun th -> ASM_MESON_TAC [th; SUBSET])),27,26,24,23,33,43;
      ~(FVT (j x) = {}) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FUNCTIONS_TERM_NOCONSTANTS),27,26,24,23,33,44;
      ~(!x'. ~(x' IN FVT (j x)))
      ==> ~(!x'. (x' IN FVT (j x)) = x' = 0)
      ==> (?y. y IN FVT (j x) /\ ~(y = 0)) [46]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),27,26,24,23,33;
      ~(FVT (j x) = {})
      ==> ~(FVT (j x) = {0})
      ==> (?y. y IN FVT (j x) /\ ~(y IN {0})) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN_SING]),27,26,24,23,33,46;
      ~(FVT (j x) = {0}) ==> (?y. y IN FVT (j x) /\ ~(y IN {0})) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(FVT(j(x:num)) = {})") MP_TAC),27,26,24,23,33,45,47;
      ~(FVT (j x) = (if ?c. c,0 IN fns then {} else {0}))
      ==> (?y. y IN FVT (j x) /\ ~(y IN {0})) [49]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),27,26,24,23,33,48;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "~(FVT(j(x:num)) = (if ?c:num. c,0 IN fns then {} else {0}))")),27,26,25,24,23,33,49;
    ?y. y IN FVT (j x) /\ ~(y IN (if ?c. c,0 IN fns then {} else {0})) [50]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),27,26,25,24,23,28,32;
    ?y. y IN FVT (j x) /\ (!z. ~(y IN FVT (i z))) [51]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),27,26,25,24,23,50;
    !y. (!z. ~(y IN FVT (i z))) ==> y IN FVT (j x) ==> F [52]
    proof
      let y be num;
      assume !z. ~(y IN FVT (i z)) [53];
      assume y IN FVT (j x) [54];
      ?x.
          ~((?y. y IN FV p /\ x IN FVT (j y)) =
            (?y. y IN FV q /\ x IN FVT (i y))) [55]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),27,26,25,24,23,54,53;
      ~(FV (formsubst j p) = FV (formsubst i q)) [56]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_FORALL_THM; IN_ELIM_THM; FORMSUBST_FV]),27,26,25,24,23,54,53,55;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~(FV(formsubst j p) = FV(formsubst i q))")
  (fun th -> ASM_MESON_TAC [th])),27,26,25,24,23,54,53,56;
    (?y. y IN FVT (j x) /\ (!z. ~(y IN FVT (i z)))) ==> F [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "y:num") STRIP_ASSUME_TAC)),27,26,25,24,23,52;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?y. y IN FVT(j(x:num)) /\\ !z:num. ~(y IN FVT(i z))") MP_TAC),27,26,25,24,23,51,57;
  functions_form q SUBSET fns /\
  (!v.
       functions_term (i v) SUBSET fns /\
       FVT (i v) = (if ?c. c,0 IN fns then {} else {0})) /\
  (~(functions_term (j x) SUBSET fns) \/
   ~(FVT (j x) = (if ?c. c,0 IN fns then {} else {0}))) /\
  x IN FV p
  ==> ~(formsubst j p = formsubst i q) [58]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,22;
  functions_form q SUBSET fns /\
  (!v.
       functions_term (i v) SUBSET fns /\
       FVT (i v) = (if ?c. c,0 IN fns then {} else {0})) /\
  ~(functions_term (j x) SUBSET fns /\
    FVT (j x) = (if ?c. c,0 IN fns then {} else {0})) /\
  x IN FV p
  ==> ~(formsubst j p = formsubst i q) [59]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [DE_MORGAN_THM]),58;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HERBASE]),59;
|miz}));;

let SEMRESOLUTION_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN hyps ==> clause cl) /\
   ~(?M:(term->bool)#(num->term list->term)#(num->term list->bool).
        interpretation (language(IMAGE interp hyps)) M /\ ~(Dom M = {}) /\
        M satisfies (IMAGE interp hyps))
   ==> !M:(A->bool)#(num->A list->A)#(num->A list->bool).
           interpretation (language(IMAGE interp hyps)) M /\ ~(Dom M = {})
           ==> semresproof2 M hyps {}`,
  ("@binding:Logic/positive.ml:1133:4:SEMRESOLUTION_COMPLETE:0", {miz|parameter hyps be (form->bool)->bool;
(!cl. cl IN hyps ==> clause cl) /\
~(?M.
      interpretation (language (IMAGE interp hyps)) M /\
      ~(Dom M = ({} :term->bool)) /\
      M satisfies IMAGE interp hyps)
==> (!M.
         interpretation (language (IMAGE interp hyps)) M /\
         ~(Dom M = ({} :A->bool))
         ==> semresproof2 M hyps {}) [1]
proof
  !M.
      ~(Dom M = ({} :A->bool))
      ==> interpretation (language (IMAGE interp hyps)) M
      ==> ~(?M.
                interpretation (language (IMAGE interp hyps)) M /\
                ~(Dom M = ({} :term->bool)) /\
                M satisfies IMAGE interp hyps)
      ==> (!cl. cl IN hyps ==> clause cl)
      ==> semresproof2 M hyps {} [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume ~(Dom M = {}) [3];
    assume interpretation (language (IMAGE interp hyps)) M [4];
    assume ~(?M.
                 (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                 (language (IMAGE interp hyps))
                 M /\
                 ~(Dom M = {}) /\
                 M satisfies IMAGE interp hyps) [5];
    assume !cl. cl IN hyps ==> clause cl [6];
    !p. (?x. p = interp x /\ x IN hyps) ==> qfree p [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [QFREE_INTERP]),6,5,4,3;
    !p. p IN IMAGE interp hyps ==> qfree p [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),6,5,4,3,7;
    ~(?d.
    d psatisfies
    {formsubst v' p | (!x. v' x IN herbase (functions (IMAGE interp hyps))) /\
                  p IN IMAGE interp hyps})
    ==> semresproof2 M hyps {} [9]
    proof
      assume ~(?d.
                   d psatisfies
                   {formsubst v' p | (!x.
                                          v' x IN
                                          herbase
                                          (functions
                                          (IMAGE interp hyps))) /\
                                     p IN IMAGE interp hyps}) [10];
      !d.
          (!p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl IN hyps /\
                                                       (!x.
                                                            v' x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE
                                                             interp
                                                            hyps)))}}
               ==> pholds d p)
          ==> d psatisfies
              {formsubst v' p | (!x.
                                     v' x IN
                                     herbase
                                     (functions (IMAGE interp hyps))) /\
                                p IN IMAGE interp hyps} [11]
      proof
        let d be form->bool;
        (!p cl v cl'.
             ((cl' IN hyps /\
               (!x. v x IN herbase (functions (IMAGE interp hyps)))) /\
              cl = IMAGE (formsubst v) cl') /\
             p = interp cl
             ==> pholds d (formsubst v (interp cl')))
        ==> (!p v p' x.
                 ((!x. v x IN herbase (functions (IMAGE interp hyps))) /\
                  p' = interp x /\
                  x IN hyps) /\
                 p = formsubst v p'
                 ==> pholds d (formsubst v (interp x))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),6,5,4,3;
        (!p cl v cl'.
             ((cl' IN hyps /\
               (!x. v x IN herbase (functions (IMAGE interp hyps)))) /\
              cl = IMAGE (formsubst v) cl') /\
             p = interp cl
             ==> pholds d (interp (IMAGE (formsubst v) cl')))
        ==> (!p v p' x.
                 ((!x. v x IN herbase (functions (IMAGE interp hyps))) /\
                  p' = interp x /\
                  x IN hyps) /\
                 p = formsubst v p'
                 ==> pholds d (formsubst v (interp x))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [PHOLDS_INTERP_IMAGE]),6,5,4,3,12;
        (!p.
             p IN
             {interp cl | cl IN
                          {IMAGE (formsubst v') cl | cl IN hyps /\
                                                     (!x.
                                                          v' x IN
                                                          herbase
                                                          (functions
                                                          (IMAGE interp
                                                          hyps)))}}
             ==> pholds d p)
        ==> (!p.
                 p IN
                 {formsubst v' p | (!x.
                                        v' x IN
                                        herbase
                                        (functions (IMAGE interp hyps))) /\
                                   p IN IMAGE interp hyps}
                 ==> pholds d p) [14] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [IN_ELIM_THM;
  LEFT_IMP_EXISTS_THM;
  LEFT_AND_EXISTS_THM;
  RIGHT_AND_EXISTS_THM;
  IN_IMAGE]),6,5,4,3,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [psatisfies]),6,5,4,3,14;
      !v.
          (!p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl IN hyps /\
                                                       (!x.
                                                            v' x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE
                                                             interp
                                                            hyps)))}}
               ==> pholds v p)
          ==> v psatisfies
              {formsubst v' p | (!x.
                                     v' x IN
                                     herbase
                                     (functions (IMAGE interp hyps))) /\
                                p IN IMAGE interp hyps} [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:form->bool")),6,5,4,3,11;
      (?v.
           !p.
               p IN
               {interp cl | cl IN
                            {IMAGE (formsubst v') cl | cl IN hyps /\
                                                       (!x.
                                                            v' x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE
                                                             interp
                                                            hyps)))}}
               ==> pholds v p)
      ==> (?d.
               d psatisfies
               {formsubst v' p | (!x.
                                      v' x IN
                                      herbase
                                      (functions (IMAGE interp hyps))) /\
                                 p IN IMAGE interp hyps}) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,5,4,3,15;
      ~(?v.
            !p.
                p IN
                {interp cl | cl IN
                             {IMAGE (formsubst v') cl | cl IN hyps /\
                                                        (!x.
                                                             v' x IN
                                                             herbase
                                                             (functions
                                                             (IMAGE
                                                              interp
                                                             hyps)))}}
                ==> pholds v p) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC th)
       (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) ==> ~a ==> ~b"))))),6,5,4,3,10,16;
      ~psatisfiable
       {interp cl | cl IN
                    {IMAGE (formsubst v') cl | cl IN hyps /\
                                               (!x.
                                                    v' x IN
                                                    herbase
                                                    (functions
                                                    (IMAGE interp hyps)))}} [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfiable]),6,5,4,3,10,17;
      !cl v cl'.
          (cl' IN hyps /\
           (!x. v x IN herbase (functions (IMAGE interp hyps)))) /\
          cl = IMAGE (formsubst v) cl'
          ==> clause (IMAGE (formsubst v) cl') [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [IMAGE_FORMSUBST_CLAUSE]),6,5,4,3,10;
      !cl.
          cl IN
          {IMAGE (formsubst v') cl | cl IN hyps /\
                                     (!x.
                                          v' x IN
                                          herbase
                                          (functions
                                          (IMAGE interp hyps)))}
          ==> clause cl [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),6,5,4,3,10,19;
      !w.
          valuation M w
          ==> (!w.
                   psemresproof w
                   {IMAGE (formsubst v') cl | cl IN hyps /\
                                              (!x.
                                                   v' x IN
                                                   herbase
                                                   (functions
                                                   (IMAGE interp hyps)))}
                   {})
          ==> semresproof2 M hyps {} [21]
      proof
        let w be num->A;
        assume valuation M w [22];
        !ghyps.
            {IMAGE (formsubst v') cl | cl IN hyps /\
                                       (!x.
                                            v' x IN
                                            herbase
                                            (functions
                                            (IMAGE interp hyps)))} =
            ghyps
            ==> psemresproof (holds M w) ghyps {}
            ==> semresproof2 M hyps {} [23]
        proof
          let ghyps be (form->bool)->bool;
          assume {IMAGE (formsubst v') cl | cl IN hyps /\
                                            (!x.
                                                 v' x IN
                                                 herbase
                                                 (functions
                                                 (IMAGE interp hyps)))} =
                 ghyps [24];
          !cl.
              (?v cl'.
                   (cl' IN hyps /\
                    (!x.
                         v x IN herbase (functions (IMAGE interp hyps)))) /\
                   cl = IMAGE (formsubst v) cl')
              ==> (?cl'.
                       semresproof2 M hyps cl' /\
                       (?i.
                            (!x.
                                 i x IN
                                 herbase
                                 (functions (IMAGE interp hyps))) /\
                            cl = IMAGE (formsubst i) cl')) [25]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [semresproof2_RULES]),6,5,4,3,10,22,24;
          !cl.
              cl IN
              {IMAGE (formsubst v') cl | cl IN hyps /\
                                         (!x.
                                              v' x IN
                                              herbase
                                              (functions
                                              (IMAGE interp hyps)))}
              ==> (?cl'.
                       semresproof2 M hyps cl' /\
                       (?i.
                            (!x.
                                 i x IN
                                 herbase
                                 (functions (IMAGE interp hyps))) /\
                            cl = IMAGE (formsubst i) cl')) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; instance_of; IN_ELIM_THM]),6,5,4,3,10,22,24,25;
          !cl.
              cl IN ghyps
              ==> (?cl'.
                       semresproof2 M hyps cl' /\
                       (?i.
                            (!x.
                                 i x IN
                                 herbase
                                 (functions (IMAGE interp hyps))) /\
                            cl = IMAGE (formsubst i) cl')) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "ghyps"),6,5,4,3,10,22,24,26;
          !cl.
              cl IN ghyps
              ==> psemresproof (holds M w) ghyps cl /\
                  (?cl'.
                       semresproof2 M hyps cl' /\
                       (?i.
                            (!x.
                                 i x IN
                                 herbase
                                 (functions (IMAGE interp hyps))) /\
                            cl = IMAGE (formsubst i) cl')) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CONJUNCT1 (SPEC_ALL psemresproof_RULES)]),6,5,4,3,10,22,24,27;
          !p A' B'.
              (psemresproof (holds M w) ghyps A' /\
               (?cl.
                    semresproof2 M hyps cl /\
                    (?i.
                         (!x.
                              i x IN
                              herbase (functions (IMAGE interp hyps))) /\
                         A' = IMAGE (formsubst i) cl))) /\
              (psemresproof (holds M w) ghyps B' /\
               (?cl.
                    semresproof2 M hyps cl /\
                    (?i.
                         (!x.
                              i x IN
                              herbase (functions (IMAGE interp hyps))) /\
                         B' = IMAGE (formsubst i) cl))) /\
              (~pholds (holds M w) (interp A') \/
               ~pholds (holds M w) (interp B')) /\
              p IN A' /\
              ~~ p IN B'
              ==> psemresproof (holds M w) ghyps (resolve p A' B') /\
                  (?cl.
                       semresproof2 M hyps cl /\
                       (?i.
                            (!x.
                                 i x IN
                                 herbase
                                 (functions (IMAGE interp hyps))) /\
                            resolve p A' B' = IMAGE (formsubst i) cl)) [29]
          proof
            let p be form;
            let A' B' be form->bool;
            !A.
                psemresproof (holds M w) ghyps A'
                ==> (psemresproof (holds M w) ghyps B' /\
                     (?cl.
                          semresproof2 M hyps cl /\
                          (?i.
                               (!x.
                                    i x IN
                                    herbase
                                    (functions (IMAGE interp hyps))) /\
                               B' = IMAGE (formsubst i) cl))) /\
                    (~pholds (holds M w) (interp A') \/
                     ~pholds (holds M w) (interp B')) /\
                    p IN A' /\
                    ~~ p IN B'
                ==> semresproof2 M hyps A /\
                    (?i.
                         (!x.
                              i x IN
                              herbase (functions (IMAGE interp hyps))) /\
                         A' = IMAGE (formsubst i) A)
                ==> psemresproof (holds M w) ghyps (resolve p A' B') /\
                    (?cl.
                         semresproof2 M hyps cl /\
                         (?i.
                              (!x.
                                   i x IN
                                   herbase
                                   (functions (IMAGE interp hyps))) /\
                              resolve p A' B' = IMAGE (formsubst i) cl)) [30]
            proof
              let A be form->bool;
              assume psemresproof (holds M w) ghyps A' [31];
              !B.
                  psemresproof (holds M w) ghyps B'
                  ==> (~pholds (holds M w) (interp A') \/
                       ~pholds (holds M w) (interp B')) /\
                      p IN A' /\
                      ~~ p IN B'
                  ==> semresproof2 M hyps B /\
                      (?i.
                           (!x.
                                i x IN
                                herbase (functions (IMAGE interp hyps))) /\
                           B' = IMAGE (formsubst i) B)
                  ==> semresproof2 M hyps A /\
                      (?i.
                           (!x.
                                i x IN
                                herbase (functions (IMAGE interp hyps))) /\
                           A' = IMAGE (formsubst i) A)
                  ==> psemresproof (holds M w) ghyps (resolve p A' B') /\
                      (?cl.
                           semresproof2 M hyps cl /\
                           (?i.
                                (!x.
                                     i x IN
                                     herbase
                                     (functions (IMAGE interp hyps))) /\
                                resolve p A' B' =
                                IMAGE (formsubst i) cl)) [32]
              proof
                let B be form->bool;
                assume psemresproof (holds M w) ghyps B' [33];
                ~~ p IN B'
                ==> p IN A'
                ==> ~pholds (holds M w) (interp A') \/
                    ~pholds (holds M w) (interp B')
                ==> semresproof2 M hyps B /\
                    (?i.
                         (!x.
                              i x IN
                              herbase (functions (IMAGE interp hyps))) /\
                         B' = IMAGE (formsubst i) B)
                ==> semresproof2 M hyps A /\
                    (?i.
                         (!x.
                              i x IN
                              herbase (functions (IMAGE interp hyps))) /\
                         A' = IMAGE (formsubst i) A)
                ==> psemresproof (holds M w) ghyps (resolve p A' B') /\
                    (?cl.
                         semresproof2 M hyps cl /\
                         (?i.
                              (!x.
                                   i x IN
                                   herbase
                                   (functions (IMAGE interp hyps))) /\
                              resolve p A' B' = IMAGE (formsubst i) cl)) [34]
                proof
                  assume ~~ p IN B' [35];
                  assume p IN A' [36];
                  assume ~pholds (holds M w) (interp A') \/
                         ~pholds (holds M w) (interp B') [37];
                  semresproof2 M hyps B
                  ==> (?i.
                           (!x.
                                i x IN
                                herbase (functions (IMAGE interp hyps))) /\
                           B' = IMAGE (formsubst i) B)
                  ==> semresproof2 M hyps A /\
                      (?i.
                           (!x.
                                i x IN
                                herbase (functions (IMAGE interp hyps))) /\
                           A' = IMAGE (formsubst i) A)
                  ==> psemresproof (holds M w) ghyps (resolve p A' B') /\
                      (?cl.
                           semresproof2 M hyps cl /\
                           (?i.
                                (!x.
                                     i x IN
                                     herbase
                                     (functions (IMAGE interp hyps))) /\
                                resolve p A' B' =
                                IMAGE (formsubst i) cl)) [38]
                  proof
                    assume semresproof2 M hyps B [39];
                    !k1.
                        IMAGE (formsubst k1) B = B'
                        ==> (!x.
                                 k1 x IN
                                 herbase
                                 (functions (IMAGE interp hyps)))
                        ==> semresproof2 M hyps A /\
                            (?i.
                                 (!x.
                                      i x IN
                                      herbase
                                      (functions (IMAGE interp hyps))) /\
                                 A' = IMAGE (formsubst i) A)
                        ==> psemresproof (holds M w) ghyps
                            (resolve p A' B') /\
                            (?cl.
                                 semresproof2 M hyps cl /\
                                 (?i.
                                      (!x.
                                           i x IN
                                           herbase
                                           (functions
                                           (IMAGE interp hyps))) /\
                                      resolve p A' B' =
                                      IMAGE (formsubst i) cl)) [40]
                    proof
                      let k1 be num->term;
                      assume IMAGE (formsubst k1) B = B' [41];
                      assume !x.
                                 k1 x IN
                                 herbase
                                 (functions (IMAGE interp hyps)) [42];
                      semresproof2 M hyps A
                      ==> (?i.
                               (!x.
                                    i x IN
                                    herbase
                                    (functions (IMAGE interp hyps))) /\
                               A' = IMAGE (formsubst i) A)
                      ==> psemresproof (holds M w) ghyps
                          (resolve p A' B') /\
                          (?cl.
                               semresproof2 M hyps cl /\
                               (?i.
                                    (!x.
                                         i x IN
                                         herbase
                                         (functions
                                         (IMAGE interp hyps))) /\
                                    resolve p A' B' =
                                    IMAGE (formsubst i) cl)) [43]
                      proof
                        assume semresproof2 M hyps A [44];
                        !k2.
                            IMAGE (formsubst k2) A = A'
                            ==> (!x.
                                     k2 x IN
                                     herbase
                                     (functions (IMAGE interp hyps)))
                            ==> psemresproof (holds M w) ghyps
                                (resolve p A' B') /\
                                (?cl.
                                     semresproof2 M hyps cl /\
                                     (?i.
                                          (!x.
                                               i x IN
                                               herbase
                                               (functions
                                               (IMAGE interp hyps))) /\
                                          resolve p A' B' =
                                          IMAGE (formsubst i) cl)) [45]
                        proof
                          let k2 be num->term;
                          assume IMAGE (formsubst k2) A = A' [46];
                          assume !x.
                                     k2 x IN
                                     herbase
                                     (functions (IMAGE interp hyps)) [47];
                          psemresproof (holds M w) ghyps
                          (resolve p A' B') [48]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [psemresproof_RULES]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46;
                          !C.
                              IMAGE (formsubst (rename B (FVS A))) B =
                              C
                              ==> (clause A /\
                                   clause C /\
                                   FVS A INTER FVS C = {} /\
                                   A' instance_of A /\
                                   B' instance_of C /\
                                   p IN A' /\
                                   ~~ p IN B' /\
                                   resolve p A' B' = resolve p A' B'
                                   ==> (?A1 B1.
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
                                                      C DIFF B1))))
                              ==> (?cl.
                                       semresproof2 M hyps cl /\
                                       (?i.
                                            (!x.
                                                 i x IN
                                                 herbase
                                                 (functions
                                                 (IMAGE interp hyps))) /\
                                            resolve p A' B' =
                                            IMAGE (formsubst i) cl)) [49]
                          proof
                            let C be form->bool;
                            assume IMAGE (formsubst (rename B (FVS A)))
                                   B =
                                   C [50];
                            FINITE (FVS A) /\ clause B [51]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FVS_CLAUSE_FINITE; SEMRESPROOF2_CLAUSE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50;
                            FVS C INTER FVS A = {}
                            ==> (?j.
                                     termsubst j o
                                     termsubst (rename B (FVS A)) =
                                     I /\
                                     termsubst (rename B (FVS A)) o
                                     termsubst j =
                                     I)
                            ==> (clause A /\
                                 clause C /\
                                 FVS A INTER FVS C = {} /\
                                 A' instance_of A /\
                                 B' instance_of C
                                 ==> (?A1 B1.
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
                                                   IMAGE (formsubst j)
                                                   (A DIFF A1 UNION
                                                    C DIFF B1))))
                            ==> (?cl.
                                     semresproof2 M hyps cl /\
                                     (?i.
                                          (!x.
                                               i x IN
                                               herbase
                                               (functions
                                               (IMAGE interp hyps))) /\
                                          resolve p A' B' =
                                          IMAGE (formsubst i) cl)) [52]
                            proof
                              assume FVS C INTER FVS A = {} [53];
                              !j.
                                  (!x.
                                       termsubst j
                                       (termsubst (rename B (FVS A)) x) =
                                       x)
                                  ==> (clause A /\
                                       clause C /\
                                       FVS A INTER FVS C = {} /\
                                       A' instance_of A /\
                                       B' instance_of C
                                       ==> (?A1 B1.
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
                                                     ==> resolve p A'
                                                         B' instance_of
                                                         IMAGE
                                                         (formsubst j)
                                                         (A DIFF A1 UNION
                                                          C DIFF B1))))
                                  ==> (?cl.
                                           semresproof2 M hyps cl /\
                                           (?i.
                                                (!x.
                                                     i x IN
                                                     herbase
                                                     (functions
                                                     (IMAGE interp
                                                     hyps))) /\
                                                resolve p A' B' =
                                                IMAGE (formsubst i) cl)) [54]
                              proof
                                let j be num->term;
                                assume !x.
                                           termsubst j
                                           (termsubst
                                            (rename B (FVS A))
                                           x) =
                                           x [55];
                                clause A [56]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SEMRESPROOF2_CLAUSE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55;
                                clause C [57]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE; SEMRESPROOF2_CLAUSE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55;
                                FVS A INTER FVS C = {} [58]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [INTER_COMM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,53;
                                A' instance_of A [59]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [instance_of]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55;
                                B' instance_of B [60]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [instance_of]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55;
                                !k.
                                    ?i.
                                        IMAGE (formsubst k) B =
                                        IMAGE (formsubst i) C [61]
                                proof
                                  let k be num->term;
                                  !v.
                                      termsubst k (V v) =
                                      (termsubst (termsubst k o j) o
                                       termsubst (rename B (FVS A)))
                                      (V v) [62]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; GSYM TERMSUBST_TERMSUBST; o_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55;
                                  !l.
                                      ALL
                                      (\x.
                                           termsubst k x =
                                           termsubst (termsubst k o j)
                                           (termsubst
                                            (rename B (FVS A))
                                           x))
                                      l
                                      ==> MAP (termsubst k) l =
                                          MAP
                                          (termsubst (termsubst k o j) o
                                           termsubst (rename B (FVS A)))
                                          l [63]
                                  proof
                                    let l be (term)list;
                                    assume ALL
                                           (\x.
                                                termsubst k x =
                                                termsubst
                                                (termsubst k o j)
                                                (termsubst
                                                 (rename B (FVS A))
                                                x))
                                           l [64];
                                    ALL
                                    (\x.
                                         termsubst k x =
                                         (termsubst (termsubst k o j) o
                                          termsubst (rename B (FVS A)))
                                         x)
                                    l [65]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [o_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,64;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,64,65;
                                  !s l.
                                      ALL
                                      (\x.
                                           termsubst k x =
                                           (termsubst (termsubst k o j) o
                                            termsubst
                                            (rename B (FVS A)))
                                           x)
                                      l
                                      ==> termsubst k (Fn s l) =
                                          (termsubst (termsubst k o j) o
                                           termsubst (rename B (FVS A)))
                                          (Fn s l) [66]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [termsubst; term_INJ; o_THM; GSYM MAP_o]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,63;
                                  (!v.
                                       termsubst k (V v) =
                                       (termsubst (termsubst k o j) o
                                        termsubst (rename B (FVS A)))
                                       (V v)) /\
                                  (!s l.
                                       ALL
                                       (\x.
                                            termsubst k x =
                                            (termsubst
                                             (termsubst k o j) o
                                             termsubst
                                             (rename B (FVS A)))
                                            x)
                                       l
                                       ==> termsubst k (Fn s l) =
                                           (termsubst (termsubst k o j) o
                                            termsubst
                                            (rename B (FVS A)))
                                           (Fn s l)) [67]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,62,66;
                                  !x.
                                      termsubst k x =
                                      (termsubst (termsubst k o j) o
                                       termsubst (rename B (FVS A)))
                                      x [68]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,67;
                                  termsubst k =
                                  termsubst (termsubst k o j) o
                                  termsubst (rename B (FVS A)) [69]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,68;
                                  (!p.
                                       qfree p
                                       ==> formsubst k p =
                                           formsubst (termsubst k o j)
                                           (formsubst
                                            (rename B (FVS A))
                                           p))
                                  ==> (!x.
                                           (?x'.
                                                x = formsubst k x' /\
                                                x' IN B) =
                                           (?x'.
                                                x =
                                                formsubst
                                                (termsubst k o j)
                                                (formsubst
                                                 (rename B (FVS A))
                                                x') /\
                                                x' IN B)) [70]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SEMRESPROOF2_CLAUSE; clause; QFREE_LITERAL]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55;
                                  (!p.
                                       qfree p
                                       ==> formsubst k p =
                                           formsubst (termsubst k o j)
                                           (formsubst
                                            (rename B (FVS A))
                                           p))
                                  ==> IMAGE (formsubst k) B =
                                      IMAGE
                                      (formsubst (termsubst k o j) o
                                       formsubst (rename B (FVS A)))
                                      B [71]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; o_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,70;
                                  termsubst k =
                                  termsubst (termsubst k o j) o
                                  termsubst (rename B (FVS A))
                                  ==> IMAGE (formsubst k) B =
                                      IMAGE
                                      (formsubst (termsubst k o j) o
                                       formsubst (rename B (FVS A)))
                                      B [72]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FORMSUBST_TERMSUBST_LEMMA]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,71;
                                  IMAGE (formsubst k) B =
                                  IMAGE
                                  (formsubst (termsubst k o j) o
                                   formsubst (rename B (FVS A)))
                                  B [73]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termsubst k = termsubst (termsubst k o j) o termsubst (rename B (FVS A))")
  MP_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,69,72;
                                  ?i.
                                      IMAGE (formsubst k) B =
                                      IMAGE
                                      (formsubst i o
                                       formsubst (rename B (FVS A)))
                                      B [74]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "termsubst k o (j:num->term)")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,73;
                                  ?i.
                                      IMAGE (formsubst k) B =
                                      IMAGE (formsubst i)
                                      (IMAGE
                                       (formsubst (rename B (FVS A)))
                                      B) [75]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IMAGE_o]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,74;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,75;
                                (?i. B' = IMAGE (formsubst i) B)
                                ==> (?i. B' = IMAGE (formsubst i) C) [76]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num->term") SUBST1_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,61;
                                B' instance_of B ==> B' instance_of C [77]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,76;
                                B' instance_of C [78]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "B' instance_of B") MP_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,60,77;
                                clause A /\
                                clause C /\
                                FVS A INTER FVS C = {} /\
                                A' instance_of A /\
                                B' instance_of C [79]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 5 (REPEAT CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,56,57,58,59,78;
                                !A1 B1.
                                    A1 SUBSET A /\
                                    B1 SUBSET C /\
                                    ~(A1 = {}) /\
                                    ~(B1 = {}) /\
                                    (?i.
                                         Unifies i
                                         (A1 UNION {~~ l | l IN B1})) /\
                                    (!j.
                                         ismgu
                                         (A1 UNION {~~ l | l IN B1})
                                         j
                                         ==> resolve p A' B' instance_of
                                             IMAGE (formsubst j)
                                             (A DIFF A1 UNION
                                              C DIFF B1))
                                    ==> (?cl.
                                             semresproof2 M hyps cl /\
                                             (?i.
                                                  (!x.
                                                       i x IN
                                                       herbase
                                                       (functions
                                                       (IMAGE interp
                                                       hyps))) /\
                                                  resolve p A' B' =
                                                  IMAGE (formsubst i)
                                                  cl)) [80]
                                proof
                                  let A1 B1 be form->bool;
                                  (?i.
                                       Unifies i
                                       (A1 UNION {~~ l | l IN B1}))
                                  ==> ~(B1 = {})
                                  ==> ~(A1 = {})
                                  ==> B1 SUBSET C
                                  ==> A1 SUBSET A
                                  ==> (!j.
                                           ismgu
                                           (A1 UNION {~~ l | l IN B1})
                                           j
                                           ==> resolve p A' B' instance_of
                                               IMAGE (formsubst j)
                                               (A DIFF A1 UNION
                                                C DIFF B1))
                                  ==> (?cl.
                                           semresproof2 M hyps cl /\
                                           (?i.
                                                (!x.
                                                     i x IN
                                                     herbase
                                                     (functions
                                                     (IMAGE interp
                                                     hyps))) /\
                                                resolve p A' B' =
                                                IMAGE (formsubst i) cl)) [81]
                                  proof
                                    assume ?i.
                                               Unifies i
                                               (A1 UNION
                                                {~~ l | l IN B1}) [82];
                                    assume ~(B1 = {}) [83];
                                    assume ~(A1 = {}) [84];
                                    assume B1 SUBSET C [85];
                                    assume A1 SUBSET A [86];
                                    FINITE A1 [87]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SEMRESPROOF2_CLAUSE; clause; FINITE_SUBSET]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82;
                                    !x.
                                        (?l. l IN B1 /\ x = ~~ l) =
                                        (?x'. x = ~~ x' /\ x' IN B1) [88]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82;
                                    {~~ l | l IN B1} = IMAGE ~~ B1 [89]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,88;
                                    FINITE (IMAGE ~~ B1) [90]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SEMRESPROOF2_CLAUSE; clause; FINITE_SUBSET; FINITE_IMAGE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82;
                                    FINITE {~~ l | l IN B1} [91]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{~~l | l IN B1} = IMAGE (~~) B1") SUBST1_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,89,90;
                                    !p.
                                        p IN A1 \/
                                        (?l. l IN B1 /\ p = ~~ l)
                                        ==> qfree p [92]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [SEMRESPROOF2_CLAUSE;
  clause;
  QFREE_LITERAL;
  SUBSET;
  IMAGE_FORMSUBST_CLAUSE;
  QFREE_NEGATE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82;
                                    !p.
                                        p IN A1 UNION {~~ l | l IN B1}
                                        ==> qfree p [93]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,92;
                                    (FINITE A1 /\
                                     FINITE {~~ l | l IN B1}) /\
                                    (!p.
                                         p IN A1 UNION {~~ l | l IN B1}
                                         ==> qfree p) [94]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,87,91,93;
                                    FINITE (A1 UNION {~~ l | l IN B1}) /\
                                    (!p.
                                         p IN A1 UNION {~~ l | l IN B1}
                                         ==> qfree p) /\
                                    (?i.
                                         Unifies i
                                         (A1 UNION {~~ l | l IN B1})) [95]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNION]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,94;
                                    ismgu (A1 UNION {~~ l | l IN B1})
                                    (mgu (A1 UNION {~~ l | l IN B1})) [96]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ISMGU_MGU),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,95;
                                    resolve p A' B' instance_of
                                    IMAGE
                                    (formsubst
                                    (mgu (A1 UNION {~~ l | l IN B1})))
                                    (A DIFF A1 UNION C DIFF B1)
                                    ==> semresproof2 M hyps
                                        (IMAGE
                                         (formsubst
                                         (mgu
                                         (A1 UNION {~~ l | l IN B1})))
                                        (A DIFF A1 UNION C DIFF B1)) /\
                                        (?i.
                                             (!x.
                                                  i x IN
                                                  herbase
                                                  (functions
                                                  (IMAGE interp hyps))) /\
                                             resolve p A' B' =
                                             IMAGE (formsubst i)
                                             (IMAGE
                                              (formsubst
                                              (mgu
                                              (A1 UNION
                                               {~~ l | l IN B1})))
                                             (A DIFF A1 UNION
                                              C DIFF B1))) [97]
                                    proof
                                      assume resolve p A' B' instance_of
                                             IMAGE
                                             (formsubst
                                             (mgu
                                             (A1 UNION
                                              {~~ l | l IN B1})))
                                             (A DIFF A1 UNION
                                              C DIFF B1) [98];
                                      (!v.
                                           valuation M v
                                           ==> holds M v (interp A))
                                      ==> valuation M w
                                      ==> pholds (holds M w)
                                          (interp
                                          (IMAGE (formsubst k2) A)) [99]
                                      proof
                                        assume !v.
                                                   valuation M v
                                                   ==> holds M v
                                                       (interp A) [100];
                                        !x f l.
                                            ALL (\a. a IN Dom M) l
                                            ==> f,LENGTH l IN
                                                functions_term (k2 x)
                                            ==> f,LENGTH l IN
                                                functions
                                                (IMAGE interp hyps) [101]
                                        proof
                                          let x f be num;
                                          let l be (A)list;
                                          assume ALL (\a. a IN Dom M) l [102];
                                          assume f,LENGTH l IN
                                                 functions_term (k2 x) [103];
                                          k2 x IN
                                          herbase
                                          (functions
                                          (IMAGE interp hyps)) [104]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,102;
                                          functions_term (k2 x) SUBSET
                                          functions (IMAGE interp hyps) [105]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HERBASE_FUNCTIONS),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,102,104;
                                          !fn.
                                              fn IN
                                              functions_term (k2 x)
                                              ==> fn IN
                                                  functions
                                                  (IMAGE interp hyps) [106]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUBSET]),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,102,105;
                                          f,LENGTH l IN
                                          functions_term (k2 x)
                                          ==> f,LENGTH l IN
                                              functions
                                              (IMAGE interp hyps) [107]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "f:num,LENGTH(l:A list)"), (parse_term "fn:num#num"))),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,102,106;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "f,LENGTH(l:A list) IN functions_term (k2(x:num))")),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,103,102,107;
                                        clause A /\
                                        IMAGE (formsubst k2) A =
                                        IMAGE (formsubst k2) A /\
                                        (!v.
                                             valuation M v
                                             ==> holds M v (interp A)) /\
                                        (!x f l.
                                             f,LENGTH l IN
                                             functions_term (k2 x) /\
                                             ALL (\a. a IN Dom M) l
                                             ==> Fun M f l IN Dom M) [108]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (then_
  (then_
     (then_
        (thenl_ (then_ (ASM_REWRITE_TAC []) CONJ_TAC)
           [ASM_MESON_TAC [SEMRESPROOF2_CLAUSE]; ALL_TAC]) (REPEAT STRIP_TAC))
     (FIRST_ASSUM
        ((o) ((o) MATCH_MP_TAC (GEN_REWRITE_RULE I [interpretation]))
           (REWRITE_RULE [language])))) (ASM_REWRITE_TAC [])),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,101;
                                        ?A' i.
                                            clause A' /\
                                            IMAGE (formsubst k2) A =
                                            IMAGE (formsubst i) A' /\
                                            (!v.
                                                 valuation M v
                                                 ==> holds M v
                                                     (interp A')) /\
                                            (!x f l.
                                                 f,LENGTH l IN
                                                 functions_term (i x) /\
                                                 ALL (\a. a IN Dom M) l
                                                 ==> Fun M f l IN Dom M) [109]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "A:form->bool"; parse_term "k2:num->term"]),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,108;
                                        !w.
                                            valuation M w
                                            ==> pholds (holds M w)
                                                (interp
                                                (IMAGE (formsubst k2)
                                                A)) [110]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GEN_ALL LIFTING_FALSITY_CLAUSE)),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,109;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "w:num->A"), (parse_term "w:num->A"))),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,100,110;
                                      (!v.
                                           valuation M v
                                           ==> holds M v (interp B))
                                      ==> valuation M w
                                      ==> pholds (holds M w)
                                          (interp
                                          (IMAGE (formsubst k1) B)) [111]
                                      proof
                                        assume !v.
                                                   valuation M v
                                                   ==> holds M v
                                                       (interp B) [112];
                                        !x f l.
                                            ALL (\a. a IN Dom M) l
                                            ==> f,LENGTH l IN
                                                functions_term (k1 x)
                                            ==> f,LENGTH l IN
                                                functions
                                                (IMAGE interp hyps) [113]
                                        proof
                                          let x f be num;
                                          let l be (A)list;
                                          assume ALL (\a. a IN Dom M) l [114];
                                          assume f,LENGTH l IN
                                                 functions_term (k1 x) [115];
                                          k1 x IN
                                          herbase
                                          (functions
                                          (IMAGE interp hyps)) [116]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,114;
                                          functions_term (k1 x) SUBSET
                                          functions (IMAGE interp hyps) [117]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HERBASE_FUNCTIONS),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,114,116;
                                          !fn.
                                              fn IN
                                              functions_term (k1 x)
                                              ==> fn IN
                                                  functions
                                                  (IMAGE interp hyps) [118]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUBSET]),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,114,117;
                                          f,LENGTH l IN
                                          functions_term (k1 x)
                                          ==> f,LENGTH l IN
                                              functions
                                              (IMAGE interp hyps) [119]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "f:num,LENGTH(l:A list)"), (parse_term "fn:num#num"))),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,114,118;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "f,LENGTH(l:A list) IN functions_term (k1(x:num))")),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,115,114,119;
                                        clause B /\
                                        IMAGE (formsubst k1) B =
                                        IMAGE (formsubst k1) B /\
                                        (!v.
                                             valuation M v
                                             ==> holds M v (interp B)) /\
                                        (!x f l.
                                             f,LENGTH l IN
                                             functions_term (k1 x) /\
                                             ALL (\a. a IN Dom M) l
                                             ==> Fun M f l IN Dom M) [120]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (then_
  (then_
     (then_
        (thenl_ (then_ (ASM_REWRITE_TAC []) CONJ_TAC)
           [ASM_MESON_TAC [SEMRESPROOF2_CLAUSE]; ALL_TAC]) (REPEAT STRIP_TAC))
     (FIRST_ASSUM
        ((o) ((o) MATCH_MP_TAC (GEN_REWRITE_RULE I [interpretation]))
           (REWRITE_RULE [language])))) (ASM_REWRITE_TAC [])),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,113;
                                        ?A i.
                                            clause A /\
                                            IMAGE (formsubst k1) B =
                                            IMAGE (formsubst i) A /\
                                            (!v.
                                                 valuation M v
                                                 ==> holds M v
                                                     (interp A)) /\
                                            (!x f l.
                                                 f,LENGTH l IN
                                                 functions_term (i x) /\
                                                 ALL (\a. a IN Dom M) l
                                                 ==> Fun M f l IN Dom M) [121]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "B:form->bool"; parse_term "k1:num->term"]),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,120;
                                        !w.
                                            valuation M w
                                            ==> pholds (holds M w)
                                                (interp
                                                (IMAGE (formsubst k1)
                                                B)) [122]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GEN_ALL LIFTING_FALSITY_CLAUSE)),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,121;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "w:num->A"), (parse_term "w:num->A"))),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,112,122;
                                      ((!v.
                                            valuation M v
                                            ==> holds M v (interp A))
                                       ==> valuation M w
                                       ==> pholds (holds M w)
                                           (interp
                                           (IMAGE (formsubst k2) A))) /\
                                      ((!v.
                                            valuation M v
                                            ==> holds M v (interp B))
                                       ==> valuation M w
                                       ==> pholds (holds M w)
                                           (interp
                                           (IMAGE (formsubst k1) B))) [123]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,99,111;
                                      valuation M w
                                      ==> ~pholds (holds M w)
                                           (interp
                                           (IMAGE (formsubst k2) A)) \/
                                          ~pholds (holds M w)
                                           (interp
                                           (IMAGE (formsubst k1) B))
                                      ==> ~(!v.
                                                valuation M v
                                                ==> holds M v
                                                    (interp A)) \/
                                          ~(!v.
                                                valuation M v
                                                ==> holds M v
                                                    (interp B)) [124]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(d ==> a ==> b) /\\ (e ==> a ==> c)\n      ==> a ==> ~b \\/ ~c ==> ~d \\/ ~e"))),6,5,4,3,10,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,123;
                                      ~pholds (holds M w)
                                       (interp
                                       (IMAGE (formsubst k2) A)) \/
                                      ~pholds (holds M w)
                                       (interp
                                       (IMAGE (formsubst k1) B))
                                      ==> ~(!v.
                                                valuation M v
                                                ==> holds M v
                                                    (interp A)) \/
                                          ~(!v.
                                                valuation M v
                                                ==> holds M v
                                                    (interp B)) [125]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M (w:num->A)")),6,5,4,3,10,22,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,124;
                                      ~pholds (holds M w) (interp A') \/
                                      ~pholds (holds M w) (interp B')
                                      ==> ~(!v.
                                                valuation M v
                                                ==> holds M v
                                                    (interp A)) \/
                                          ~(!v.
                                                valuation M v
                                                ==> holds M v
                                                    (interp B)) [126]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A'"; "B'"]),6,5,4,3,10,22,24,31,33,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,125;
                                      ~(!v.
                                            valuation M v
                                            ==> holds M v (interp A)) \/
                                      ~(!v.
                                            valuation M v
                                            ==> holds M v (interp B)) [127]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_disj)) concl)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,126;
                                      semresproof2 M hyps A /\
                                      semresproof2 M hyps B /\
                                      (~(!v.
                                             valuation M v
                                             ==> holds M v (interp A)) \/
                                       ~(!v.
                                             valuation M v
                                             ==> holds M v (interp B))) /\
                                      IMAGE
                                      (formsubst (rename B (FVS A)))
                                      B =
                                      C /\
                                      A1 SUBSET A /\
                                      B1 SUBSET C /\
                                      ~(A1 = {}) /\
                                      ~(B1 = {}) /\
                                      (?i.
                                           Unifies i
                                           (A1 UNION {~~ p | p IN B1})) /\
                                      mgu (A1 UNION {~~ p | p IN B1}) =
                                      mgu (A1 UNION {~~ l | l IN B1}) [128]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,127;
                                      ?cl2.
                                          semresproof2 M hyps A /\
                                          semresproof2 M hyps cl2 /\
                                          (~(!v.
                                                 valuation M v
                                                 ==> holds M v
                                                     (interp A)) \/
                                           ~(!v.
                                                 valuation M v
                                                 ==> holds M v
                                                     (interp cl2))) /\
                                          IMAGE
                                          (formsubst
                                          (rename cl2 (FVS A)))
                                          cl2 =
                                          C /\
                                          A1 SUBSET A /\
                                          B1 SUBSET C /\
                                          ~(A1 = {}) /\
                                          ~(B1 = {}) /\
                                          (?i.
                                               Unifies i
                                               (A1 UNION
                                                {~~ p | p IN B1})) /\
                                          mgu
                                          (A1 UNION {~~ p | p IN B1}) =
                                          mgu
                                          (A1 UNION {~~ l | l IN B1}) [129]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "B:form->bool")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,128;
                                      semresproof2 M hyps
                                      (IMAGE
                                       (formsubst
                                       (mgu
                                       (A1 UNION {~~ l | l IN B1})))
                                      (A DIFF A1 UNION C DIFF B1)) [130]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL semresproof2_RULES))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,129;
                                      !i.
                                          resolve p A' B' =
                                          IMAGE (formsubst i)
                                          (IMAGE
                                           (formsubst
                                           (mgu
                                           (A1 UNION {~~ l | l IN B1})))
                                          (A DIFF A1 UNION C DIFF B1))
                                          ==> (?i.
                                                   (!x.
                                                        i x IN
                                                        herbase
                                                        (functions
                                                        (IMAGE interp
                                                        hyps))) /\
                                                   resolve p A' B' =
                                                   IMAGE (formsubst i)
                                                   (IMAGE
                                                    (formsubst
                                                    (mgu
                                                    (A1 UNION
                                                     {~~ l | l IN B1})))
                                                   (A DIFF A1 UNION
                                                    C DIFF B1))) [131]
                                      proof
                                        let i be num->term;
                                        assume resolve p A' B' =
                                               IMAGE (formsubst i)
                                               (IMAGE
                                                (formsubst
                                                (mgu
                                                (A1 UNION
                                                 {~~ l | l IN B1})))
                                               (A DIFF A1 UNION
                                                C DIFF B1)) [132];
                                        !D.
                                            IMAGE
                                            (formsubst
                                            (mgu
                                            (A1 UNION {~~ l | l IN B1})))
                                            (A DIFF A1 UNION C DIFF B1) =
                                            D
                                            ==> resolve p A' B' =
                                                IMAGE (formsubst i) D
                                            ==> (?i.
                                                     (!x.
                                                          i x IN
                                                          herbase
                                                          (functions
                                                          (IMAGE interp
                                                          hyps))) /\
                                                     resolve p A' B' =
                                                     IMAGE
                                                     (formsubst i)
                                                     D) [133]
                                        proof
                                          let D be form->bool;
                                          assume IMAGE
                                                 (formsubst
                                                 (mgu
                                                 (A1 UNION
                                                  {~~ l | l IN B1})))
                                                 (A DIFF A1 UNION
                                                  C DIFF B1) =
                                                 D [134];
                                          assume resolve p A' B' =
                                                 IMAGE (formsubst i) D [135];
                                          !i'.
                                              (\x.
                                                   if i x IN
                                                      herbase
                                                      (functions
                                                      (IMAGE interp
                                                      hyps))
                                                   then i x
                                                   else @x.
                                                            x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE
                                                             interp
                                                            hyps))) =
                                              i'
                                              ==> (?i.
                                                       (!x.
                                                            i x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE
                                                             interp
                                                            hyps))) /\
                                                       resolve p A' B' =
                                                       IMAGE
                                                       (formsubst i)
                                                       D) [136]
                                          proof
                                            let i' be num->term;
                                            assume (\x.
                                                        if i x IN
                                                           herbase
                                                           (functions
                                                           (IMAGE
                                                            interp
                                                           hyps))
                                                        then i x
                                                        else @x.
                                                              x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) =
                                                   i' [137];
                                            !x.
                                                i' x IN
                                                herbase
                                                (functions
                                                (IMAGE interp hyps)) [138]
                                            proof
                                              let x be num;
                                              ~(i x IN
                                                herbase
                                                (functions
                                                (IMAGE interp hyps)))
                                              ==> (@x.
                                                       x IN
                                                       herbase
                                                       (functions
                                                       (IMAGE interp
                                                       hyps))) IN
                                                  herbase
                                                  (functions
                                                  (IMAGE interp hyps)) [139]
                                              proof
                                                assume ~(i x IN
                                                         herbase
                                                         (functions
                                                         (IMAGE interp
                                                         hyps))) [140];
                                                ?x.
                                                    x IN
                                                    herbase
                                                    (functions
                                                    (IMAGE interp hyps)) [141]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [HERBASE_NONEMPTY]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,140;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,140,141;
                                              (if i x IN
                                                  herbase
                                                  (functions
                                                  (IMAGE interp hyps))
                                               then i x
                                               else @x.
                                                        x IN
                                                        herbase
                                                        (functions
                                                        (IMAGE interp
                                                        hyps))) IN
                                              herbase
                                              (functions
                                              (IMAGE interp hyps)) [142]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (COND_CASES_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,139;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "i'"),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,142;
                                            !q.
                                                q IN D
                                                ==> functions_form
                                                    (formsubst i q) SUBSET
                                                    functions
                                                    (IMAGE interp
                                                    ghyps) /\
                                                    (?v q'.
                                                         (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                         formsubst i q =
                                                         formsubst v q') [143]
                                            proof
                                              let q be form;
                                              q IN D
                                              ==> functions_form
                                                  (formsubst i q) SUBSET
                                                  functions
                                                  (IMAGE interp ghyps) /\
                                                  (?v q'.
                                                       (!x.
                                                            v x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE
                                                             interp
                                                            hyps))) /\
                                                       formsubst i q =
                                                       formsubst v q') [144]
                                              proof
                                                assume q IN D [145];
                                                formsubst i q IN
                                                resolve p A' B' [146]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [EXTENSION; IN_IMAGE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145;
                                                formsubst i q IN
                                                resolve p A' B'
                                                ==> functions_form
                                                    (formsubst i q) SUBSET
                                                    functions
                                                    (IMAGE interp
                                                    ghyps) /\
                                                    (?v q'.
                                                         (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                         formsubst i q =
                                                         formsubst v q') [147]
                                                proof
                                                  assume formsubst i q IN
                                                         resolve p A'
                                                         B' [148];
                                                  !x.
                                                      x IN
                                                      functions_form
                                                      (formsubst i q)
                                                      ==> (?t.
                                                              (?f.
                                                              f IN
                                                              resolve p
                                                              A'
                                                              B' /\
                                                              t =
                                                              functions_form
                                                              f) /\
                                                              x IN t) [149]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148;
                                                  functions_form
                                                  (formsubst i q) SUBSET
                                                  functions
                                                  (resolve p A' B') [150]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions; SUBSET; IN_UNIONS; IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,149;
                                                  !cl.
                                                      (?v cl'.
                                                           (cl' IN hyps /\
                                                            (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps)))) /\
                                                           cl =
                                                           IMAGE
                                                           (formsubst
                                                           v)
                                                           cl')
                                                      ==> clause cl [151]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IMAGE_FORMSUBST_CLAUSE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148;
                                                  !cl.
                                                      cl IN
                                                      {IMAGE
                                                       (formsubst v')
                                                       cl | cl IN hyps /\
                                                            (!x.
                                                              v' x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps)))}
                                                      ==> clause cl [152]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,151;
                                                  !cl.
                                                      cl IN ghyps
                                                      ==> clause cl [153]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "ghyps"),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,152;
                                                  !cl.
                                                      psemresproof
                                                      (holds M w)
                                                      ghyps
                                                      cl
                                                      ==> functions cl SUBSET
                                                          functions
                                                          (IMAGE interp
                                                          ghyps) [154]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PSEMRESPROOF_FUNCTIONS),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,153;
                                                  psemresproof
                                                  (holds M w)
                                                  ghyps
                                                  (resolve p A' B')
                                                  ==> functions
                                                      (resolve p A' B') SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      ghyps) [155]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "resolve p A' B'"), (parse_term "cl:form->bool"))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,154;
                                                  functions
                                                  (resolve p A' B') SUBSET
                                                  functions
                                                  (IMAGE interp ghyps) [156]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "psemresproof (holds M (w:num->A)) ghyps (resolve p A' B')")
  MP_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,48,155;
                                                  functions_form
                                                  (formsubst i q) SUBSET
                                                  functions
                                                  (resolve p A' B') /\
                                                  functions
                                                  (resolve p A' B') SUBSET
                                                  functions
                                                  (IMAGE interp ghyps) [157]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,150,156;
                                                  ?t.
                                                      functions_form
                                                      (formsubst i q) SUBSET
                                                      t /\
                                                      t SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      ghyps) [158]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions(resolve p A' B')")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,157;
                                                  functions_form
                                                  (formsubst i q) SUBSET
                                                  functions
                                                  (IMAGE interp ghyps) [159]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,158;
                                                  formsubst i q IN
                                                  IMAGE (formsubst k2)
                                                  A /\
                                                  ~(formsubst i q = p) \/
                                                  formsubst i q IN
                                                  IMAGE (formsubst k1)
                                                  B /\
                                                  ~(formsubst i q =
                                                    ~~ p)
                                                  ==> (?v q'.
                                                           (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                           formsubst i
                                                           q =
                                                           formsubst v
                                                           q') [160]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_IMAGE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145;
                                                  formsubst i q IN A' /\
                                                  ~(formsubst i q = p) \/
                                                  formsubst i q IN B' /\
                                                  ~(formsubst i q =
                                                    ~~ p)
                                                  ==> (?v q'.
                                                           (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                           formsubst i
                                                           q =
                                                           formsubst v
                                                           q') [161]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["A'"; "B'"]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,160;
                                                  formsubst i q IN
                                                  resolve p A' B'
                                                  ==> (?v q'.
                                                           (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                           formsubst i
                                                           q =
                                                           formsubst v
                                                           q') [162]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolve; IN_UNION; IN_DELETE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,161;
                                                  ?v q'.
                                                      (!x.
                                                           v x IN
                                                           herbase
                                                           (functions
                                                           (IMAGE
                                                            interp
                                                           hyps))) /\
                                                      formsubst i q =
                                                      formsubst v q' [163]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(formsubst i q) IN resolve p A' B'")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,162;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,148,159,163;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(formsubst i q) IN resolve p A' B'") ASSUME_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,145,146,147;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,144;
                                            !p.
                                                p IN D
                                                ==> functions_form
                                                    (formsubst i p) SUBSET
                                                    functions
                                                    (IMAGE interp
                                                    ghyps) /\
                                                    (?v q.
                                                         (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                         formsubst i p =
                                                         formsubst v q) [164]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,143;
                                            !q.
                                                (q IN D
                                                 ==> functions_form
                                                     (formsubst i q) SUBSET
                                                     functions
                                                     (IMAGE interp
                                                     ghyps) /\
                                                     (?v q'.
                                                          (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                          formsubst i q =
                                                          formsubst v
                                                          q'))
                                                ==> q IN D
                                                ==> (?v q'.
                                                         (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                         functions_form
                                                         q' SUBSET
                                                         functions
                                                         (IMAGE interp
                                                         hyps) /\
                                                         formsubst i q =
                                                         formsubst v q') [165]
                                            proof
                                              let q be form;
                                              q IN D
                                              ==> (q IN D
                                                   ==> functions_form
                                                       (formsubst i q) SUBSET
                                                       functions
                                                       (IMAGE interp
                                                       ghyps) /\
                                                       (?v q'.
                                                            (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                            formsubst i
                                                            q =
                                                            formsubst v
                                                            q'))
                                              ==> (?v q'.
                                                       (!x.
                                                            v x IN
                                                            herbase
                                                            (functions
                                                            (IMAGE
                                                             interp
                                                            hyps))) /\
                                                       functions_form
                                                       q' SUBSET
                                                       functions
                                                       (IMAGE interp
                                                       hyps) /\
                                                       formsubst i q =
                                                       formsubst v q') [166]
                                              proof
                                                assume q IN D [167];
                                                !ii.
                                                    (?q'.
                                                         (!x.
                                                              ii x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                         formsubst i q =
                                                         formsubst ii
                                                         q')
                                                    ==> functions_form
                                                        (formsubst i q) SUBSET
                                                        functions
                                                        (IMAGE interp
                                                        ghyps)
                                                    ==> (?v q'.
                                                             (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                             functions_form
                                                             q' SUBSET
                                                             functions
                                                             (IMAGE
                                                              interp
                                                             hyps) /\
                                                             formsubst
                                                             i
                                                             q =
                                                             formsubst
                                                             v
                                                             q') [168]
                                                proof
                                                  let ii be num->term;
                                                  !r.
                                                      formsubst i q =
                                                      formsubst ii r
                                                      ==> (!x.
                                                              ii x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps)))
                                                      ==> functions_form
                                                          (formsubst i
                                                          q) SUBSET
                                                          functions
                                                          (IMAGE interp
                                                          ghyps)
                                                      ==> (?v q'.
                                                              (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                              functions_form
                                                              q' SUBSET
                                                              functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps) /\
                                                              formsubst
                                                              i
                                                              q =
                                                              formsubst
                                                              v
                                                              q') [169]
                                                  proof
                                                    let r be form;
                                                    assume formsubst i
                                                           q =
                                                           formsubst ii
                                                           r [170];
                                                    assume !x.
                                                               ii x IN
                                                               herbase
                                                               (functions
                                                               (IMAGE
                                                                interp
                                                               hyps)) [171];
                                                    functions_form
                                                    (formsubst i q) SUBSET
                                                    functions
                                                    (IMAGE interp
                                                    ghyps)
                                                    ==> (?v q'.
                                                             (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                             functions_form
                                                             q' SUBSET
                                                             functions
                                                             (IMAGE
                                                              interp
                                                             hyps) /\
                                                             formsubst
                                                             i
                                                             q =
                                                             formsubst
                                                             v
                                                             q') [172]
                                                    proof
                                                      assume functions_form
                                                             (formsubst
                                                              i
                                                             q) SUBSET
                                                             functions
                                                             (IMAGE
                                                              interp
                                                             ghyps) [173];
                                                      functions_form r SUBSET
                                                      functions_form r UNION
                                                      {x | ?y.
                                                               y IN
                                                               FV r /\
                                                               x IN
                                                               functions_term
                                                               (ii y)} [174]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [SUBSET; IN_UNION]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173;
                                                      functions_form r SUBSET
                                                      functions_form
                                                      (formsubst ii r) [175]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FUNCTIONS_FORM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,174;
                                                      functions_form r SUBSET
                                                      functions_form
                                                      (formsubst i q) [176]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,175;
                                                      !v cl c.
                                                          c =
                                                          IMAGE
                                                          (formsubst v)
                                                          cl
                                                          ==> (!x.
                                                               v x IN
                                                               herbase
                                                               (functions
                                                               (
                                                               IMAGE
                                                               interp
                                                               hyps)))
                                                          ==> cl IN
                                                              hyps
                                                          ==> FINITE c [177]
                                                      proof
                                                        let v be num->term;
                                                        let cl c be form->bool;
                                                        assume c =
                                                               IMAGE
                                                               (formsubst
                                                               v)
                                                               cl [178];
                                                        assume !x.
                                                                   v x IN
                                                                   herbase
                                                                   (functions
                                                                   (
                                                                   IMAGE
                                                                   interp
                                                                   hyps)) [179];
                                                        assume cl IN
                                                               hyps [180];
                                                      qed
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_IMAGE; CLAUSE_FINITE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,180,179,178;
                                                      !c.
                                                          (?v cl.
                                                               (cl IN
                                                               hyps /\
                                                               (!x.
                                                               v x IN
                                                               herbase
                                                               (functions
                                                               (
                                                               IMAGE
                                                               interp
                                                               hyps)))) /\
                                                               c =
                                                               IMAGE
                                                               (formsubst
                                                               v)
                                                               cl)
                                                          ==> FINITE c [181]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,177;
                                                      !c.
                                                          c IN
                                                          {IMAGE
                                                           (formsubst
                                                           v')
                                                           cl | 
                                                          cl IN hyps /\
                                                          (!x.
                                                               v' x IN
                                                               herbase
                                                               (functions
                                                               (
                                                               IMAGE
                                                               interp
                                                               hyps)))}
                                                          ==> FINITE c [182]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,181;
                                                      !c.
                                                          c IN ghyps
                                                          ==> FINITE c [183]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "ghyps"),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,182;
                                                      functions
                                                      (IMAGE interp
                                                      ghyps) =
                                                      UNIONS
                                                      {functions p | 
                                                      p IN
                                                      ghyps} [184]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FUNCTIONS_IMAGE_INTERP),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,183;
                                                      !fn.
                                                          (?t.
                                                               (?p.
                                                               p IN
                                                               ghyps /\
                                                               t =
                                                               functions
                                                               p) /\
                                                               fn IN t)
                                                          ==> fn IN
                                                              functions
                                                              (IMAGE
                                                               interp
                                                              hyps) [185]
                                                      proof
                                                        let fn be num#num;
                                                        !t.
                                                            fn IN t
                                                            ==> (?p.
                                                                p IN
                                                                ghyps /\
                                                                t =
                                                                functions
                                                                p)
                                                            ==> fn IN
                                                                functions
                                                                (
                                                                IMAGE
                                                                interp
                                                                hyps) [186]
                                                        proof
                                                          let t be num#num->bool;
                                                          assume fn IN
                                                                 t [187];
                                                          !cl.
                                                              fn IN
                                                              functions
                                                              cl
                                                              ==> 
                                                              cl IN
                                                              ghyps
                                                              ==> 
                                                              fn IN
                                                              functions
                                                              (IMAGE
                                                               interp
                                                              hyps) [188]
                                                          proof
                                                            let cl be form->bool;
                                                            assume fn IN
                                                                   functions
                                                                   cl [189];
                                                            !vv.
                                                                (?cl'.
                                                                  (cl' IN
                                                                  hyps /\
                                                                  (!x.
                                                                  vv x IN
                                                                  herbase
                                                                  (functions
                                                                  (
                                                                  IMAGE
                                                                  interp
                                                                  hyps)))) /\
                                                                  cl =
                                                                  IMAGE
                                                                  (formsubst
                                                                  vv)
                                                                  cl')
                                                                ==> 
                                                                fn IN
                                                                functions
                                                                (IMAGE
                                                                 interp
                                                                hyps) [190]
                                                            proof
                                                              let vv be num->term;
                                                              !c.
                                                                  (c IN
                                                                   hyps /\
                                                                   (!x.
                                                                   vv x IN
                                                                   herbase
                                                                   (functions
                                                                   (
                                                                   IMAGE
                                                                   interp
                                                                   hyps)))) /\
                                                                  cl =
                                                                  IMAGE
                                                                  (formsubst
                                                                  vv)
                                                                  c
                                                                  ==> 
                                                                  fn IN
                                                                  functions
                                                                  (IMAGE
                                                                   interp
                                                                  hyps) [191]
                                                              proof
                                                                let c be form->bool;
                                                                (!x.
                                                                    vv
                                                                    x IN
                                                                    herbase
                                                                    (functions
                                                                    (
                                                                    IMAGE
                                                                    interp
                                                                    hyps)))
                                                                ==> c IN
                                                                    hyps
                                                                ==> fn IN
                                                                    functions
                                                                    (
                                                                    IMAGE
                                                                    (formsubst
                                                                    vv)
                                                                    c)
                                                                ==> fn IN
                                                                    functions
                                                                    (
                                                                    IMAGE
                                                                    interp
                                                                    hyps) [192]
                                                                proof
                                                                  assume !x. vv x IN herbase (functions (IMAGE interp hyps)) [193];
                                                                  assume c IN hyps [194];
                                                                  assume fn IN functions (IMAGE (formsubst vv) c) [195];
                                                                  !t.
                                                                     fn IN
                                                                     t
                                                                     ==> 
                                                                     (?f.
                                                                     (?x.
                                                                     f =
                                                                     formsubst
                                                                     vv
                                                                     x /\
                                                                     x IN
                                                                     c) /\
                                                                     t =
                                                                     functions_form
                                                                     f)
                                                                     ==> 
                                                                     fn IN
                                                                     functions
                                                                     (
                                                                     IMAGE
                                                                     interp
                                                                     hyps) [196]
                                                                  proof
                                                                    let t be num#num->bool;
                                                                    assume fn IN t [197];
                                                                    !f.
                                                                      fn IN
                                                                      functions_form
                                                                      f
                                                                      ==> 
                                                                      (?x.
                                                                      f =
                                                                      formsubst
                                                                      vv
                                                                      x /\
                                                                      x IN
                                                                      c)
                                                                      ==> 
                                                                      fn IN
                                                                      functions
                                                                      (
                                                                      IMAGE
                                                                      interp
                                                                      hyps) [198]
                                                                    proof
                                                                      let f be form;
                                                                      assume fn IN functions_form f [199];
                                                                      !s.
                                                                      s IN c
                                                                      ==> fn IN functions_form (formsubst vv s)
                                                                      ==> fn IN functions (IMAGE interp hyps) [200]
                                                                      proof
                                                                        let s be form;
                                                                        assume s IN c [201];
                                                                        assume fn IN functions_form (formsubst vv s) [202];
                                                                        fn IN functions_form s ==> fn IN functions (IMAGE interp hyps) [203]
                                                                        proof
                                                                          assume fn IN functions_form s [204];
                                                                          c IN hyps /\
                                                                          UNIONS {functions_form f | f IN c} = UNIONS {functions_form f | f IN c} [205]
                                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,204;
                                                                          ?p.
                                                                              p IN hyps /\
                                                                              UNIONS {functions_form f | f IN c} = UNIONS {functions_form f | f IN p} [206]
                                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c:form->bool")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,204,205;
                                                                          ?t. (?f. f IN c /\ t = functions_form f) /\ fn IN t [207]
                                                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,204;
                                                                          fn IN UNIONS {functions_form f | f IN c} [208]
                                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,204,207;
                                                                          (?p.
                                                                               p IN hyps /\
                                                                               UNIONS {functions_form f | f IN c} = UNIONS {functions_form f | f IN p}) /\
                                                                          fn IN UNIONS {functions_form f | f IN c} [209]
                                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,204,206,208;
                                                                          ?t. (?p. p IN hyps /\ t = UNIONS {functions_form f | f IN p}) /\ fn IN t [210]
                                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "UNIONS {functions_form f | f IN c}")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,204,209;
                                                                          fn IN UNIONS {functions p | p IN hyps} [211]
                                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; functions; IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,204,210;
                                                                        qed
                                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FUNCTIONS_IMAGE_INTERP; CLAUSE_FINITE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,204,211;
                                                                        (?y. y IN FV s /\ fn IN functions_term (vv y))
                                                                        ==> fn IN functions (IMAGE interp hyps) [212]
                                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HERBASE_FUNCTIONS; SUBSET]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201;
                                                                        fn IN functions_form s \/ (?y. y IN FV s /\ fn IN functions_term (vv y))
                                                                        ==> fn IN functions (IMAGE interp hyps) [213]
                                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,203,212;
                                                                        fn IN
                                                                        functions_form s UNION {x | ?y. y IN FV s /\ x IN functions_term (vv y)}
                                                                        ==> fn IN functions (IMAGE interp hyps) [214]
                                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,213;
                                                                        fn IN functions_form (formsubst vv s) ==> fn IN functions (IMAGE interp hyps) [215]
                                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FUNCTIONS_FORM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,201,214;
                                                                      qed
                                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "fn IN functions_form (formsubst vv s)")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,202,201,215;
                                                                    qed
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "s:form")
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,199,200;
                                                                  qed
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,197,198;
                                                                  (?t.
                                                                     (?f.
                                                                     (?x.
                                                                     f =
                                                                     formsubst
                                                                     vv
                                                                     x /\
                                                                     x IN
                                                                     c) /\
                                                                     t =
                                                                     functions_form
                                                                     f) /\
                                                                     fn IN
                                                                     t)
                                                                  ==> 
                                                                  fn IN
                                                                  functions
                                                                  (IMAGE
                                                                   interp
                                                                  hyps) [216]
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,196;
                                                                  fn IN
                                                                  UNIONS
                                                                  {functions_form
                                                                   f | 
                                                                  f IN
                                                                  IMAGE
                                                                  (formsubst
                                                                  vv)
                                                                  c}
                                                                  ==> 
                                                                  fn IN
                                                                  functions
                                                                  (IMAGE
                                                                   interp
                                                                  hyps) [217]
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM; IN_IMAGE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,216;
                                                                  fn IN
                                                                  functions
                                                                  (IMAGE
                                                                   (formsubst
                                                                   vv)
                                                                  c)
                                                                  ==> 
                                                                  fn IN
                                                                  functions
                                                                  (IMAGE
                                                                   interp
                                                                  hyps) [218]
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [functions]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,194,193,217;
                                                                qed
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "fn IN functions (IMAGE (formsubst vv) c)")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,195,194,193,218;
                                                              qed
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,189,192;
                                                            qed
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:form->bool") MP_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,189,191;
                                                            (?v cl'.
                                                                 (cl' IN
                                                                  hyps /\
                                                                  (!x.
                                                                  v x IN
                                                                  herbase
                                                                  (functions
                                                                  (
                                                                  IMAGE
                                                                  interp
                                                                  hyps)))) /\
                                                                 cl =
                                                                 IMAGE
                                                                 (formsubst
                                                                 v)
                                                                 cl')
                                                            ==> fn IN
                                                                functions
                                                                (IMAGE
                                                                 interp
                                                                hyps) [219]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "vv:num->term") MP_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,189,190;
                                                            cl IN
                                                            {IMAGE
                                                             (formsubst
                                                             v')
                                                             cl | cl IN
                                                                  hyps /\
                                                                  (!x.
                                                                  v' x IN
                                                                  herbase
                                                                  (functions
                                                                  (
                                                                  IMAGE
                                                                  interp
                                                                  hyps)))}
                                                            ==> fn IN
                                                                functions
                                                                (IMAGE
                                                                 interp
                                                                hyps) [220]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_IMAGE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,189,219;
                                                          qed
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "ghyps"),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,189,220;
                                                        qed
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "cl:form->bool")
     (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,187,188;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,186;
                                                      !x.
                                                          (?t.
                                                               (?p.
                                                               p IN
                                                               ghyps /\
                                                               t =
                                                               functions
                                                               p) /\
                                                               x IN t)
                                                          ==> x IN
                                                              functions
                                                              (IMAGE
                                                               interp
                                                              hyps) [221]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "fn:num#num")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,185;
                                                      UNIONS
                                                      {functions p | 
                                                      p IN
                                                      ghyps} SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      hyps) [222]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNIONS; IN_ELIM_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,221;
                                                      functions
                                                      (IMAGE interp
                                                      ghyps) SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      hyps) [223]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "functions(IMAGE interp ghyps) = UNIONS {functions p | p IN ghyps}")
  SUBST1_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,184,222;
                                                      functions_form
                                                      (formsubst i q) SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      ghyps) /\
                                                      functions
                                                      (IMAGE interp
                                                      ghyps) SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      hyps) [224]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,223;
                                                      ?t.
                                                          functions_form
                                                          (formsubst i
                                                          q) SUBSET
                                                          t /\
                                                          t SUBSET
                                                          functions
                                                          (IMAGE interp
                                                          hyps) [225]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions(IMAGE interp ghyps)")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,224;
                                                      functions_form
                                                      (formsubst i q) SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      hyps) [226]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,225;
                                                      functions_form r SUBSET
                                                      functions_form
                                                      (formsubst i q) /\
                                                      functions_form
                                                      (formsubst i q) SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      hyps) [227]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,176,226;
                                                      ?t.
                                                          functions_form
                                                          r SUBSET
                                                          t /\
                                                          t SUBSET
                                                          functions
                                                          (IMAGE interp
                                                          hyps) [228]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions_form(formsubst i q)")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,227;
                                                      functions_form r SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      hyps) [229]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,228;
                                                      (!x.
                                                           ii x IN
                                                           herbase
                                                           (functions
                                                           (IMAGE
                                                            interp
                                                           hyps))) /\
                                                      functions_form r SUBSET
                                                      functions
                                                      (IMAGE interp
                                                      hyps) /\
                                                      formsubst i q =
                                                      formsubst ii r [230]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,229;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "ii:num->term"; parse_term "r:form"]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,173,230;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,171,170,172;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:form") STRIP_ASSUME_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,169;
                                                functions_form
                                                (formsubst i q) SUBSET
                                                functions
                                                (IMAGE interp ghyps) /\
                                                (?v q'.
                                                     (!x.
                                                          v x IN
                                                          herbase
                                                          (functions
                                                          (IMAGE interp
                                                          hyps))) /\
                                                     formsubst i q =
                                                     formsubst v q')
                                                ==> (?v q'.
                                                         (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                         functions_form
                                                         q' SUBSET
                                                         functions
                                                         (IMAGE interp
                                                         hyps) /\
                                                         formsubst i q =
                                                         formsubst v q') [231]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN (parse_term "ii:num->term") MP_TAC))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,168;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,167,231;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,166;
                                            !p.
                                                (p IN D
                                                 ==> functions_form
                                                     (formsubst i p) SUBSET
                                                     functions
                                                     (IMAGE interp
                                                     ghyps) /\
                                                     (?v q.
                                                          (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                          formsubst i p =
                                                          formsubst v q))
                                                ==> p IN D
                                                ==> (?v q.
                                                         (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                         functions_form
                                                         q SUBSET
                                                         functions
                                                         (IMAGE interp
                                                         hyps) /\
                                                         formsubst i p =
                                                         formsubst v q) [232]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,165;
                                            (!p.
                                                 p IN D
                                                 ==> functions_form
                                                     (formsubst i p) SUBSET
                                                     functions
                                                     (IMAGE interp
                                                     ghyps) /\
                                                     (?v q.
                                                          (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                          formsubst i p =
                                                          formsubst v q))
                                            ==> (!p.
                                                     p IN D
                                                     ==> (?v q.
                                                              (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                              functions_form
                                                              q SUBSET
                                                              functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps) /\
                                                              formsubst
                                                              i
                                                              p =
                                                              formsubst
                                                              v
                                                              q)) [233]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,232;
                                            !p.
                                                p IN D
                                                ==> (?v q.
                                                         (!x.
                                                              v x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) /\
                                                         functions_form
                                                         q SUBSET
                                                         functions
                                                         (IMAGE interp
                                                         hyps) /\
                                                         formsubst i p =
                                                         formsubst v q) [234]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. p IN D ==> functions_form(formsubst i p) SUBSET\n                      functions(IMAGE interp ghyps) /\\\n                   ?v q. (!x. v x IN herbase(functions(IMAGE interp hyps))) /\\\n                         (formsubst i p = formsubst v q)")
  MP_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,164,233;
                                            !p x.
                                                p IN D /\ x IN FV p
                                                ==> i x IN
                                                    herbase
                                                    (functions
                                                    (IMAGE interp hyps)) [235]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!p. p IN D ==> ?v q. (!x. v x IN herbase(functions(IMAGE interp hyps))) /\\\n                         functions_form q SUBSET\n                            functions(IMAGE interp hyps) /\\\n                         (formsubst i p = formsubst v q)")
  (fun th -> ASM_MESON_TAC [th; HERBASE_LEMMA])),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,234;
                                            !p' x.
                                                x IN FV p'
                                                ==> p' IN D
                                                ==> (!p x.
                                                         p IN D /\
                                                         x IN FV p
                                                         ==> i x IN
                                                             herbase
                                                             (functions
                                                             (IMAGE
                                                              interp
                                                             hyps)))
                                                ==> (if i x IN
                                                        herbase
                                                        (functions
                                                        (IMAGE interp
                                                        hyps))
                                                     then i x
                                                     else @x.
                                                              x IN
                                                              herbase
                                                              (functions
                                                              (
                                                              IMAGE
                                                              interp
                                                              hyps))) =
                                                    i x [236]
                                            proof
                                              let p' be form;
                                              let x be num;
                                              assume x IN FV p' [237];
                                              assume p' IN D [238];
                                              assume !p x.
                                                         p IN D /\
                                                         x IN FV p
                                                         ==> i x IN
                                                             herbase
                                                             (functions
                                                             (IMAGE
                                                              interp
                                                             hyps)) [239];
                                              i x IN
                                              herbase
                                              (functions
                                              (IMAGE interp hyps))
                                              ==> i x = i x [240]
                                              proof
                                                assume i x IN
                                                       herbase
                                                       (functions
                                                       (IMAGE interp
                                                       hyps)) [241];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,239,238,237,241;
                                              ~(i x IN
                                                herbase
                                                (functions
                                                (IMAGE interp hyps)))
                                              ==> (@x.
                                                       x IN
                                                       herbase
                                                       (functions
                                                       (IMAGE interp
                                                       hyps))) =
                                                  i x [242]
                                              proof
                                                assume ~(i x IN
                                                         herbase
                                                         (functions
                                                         (IMAGE interp
                                                         hyps))) [243];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,239,238,237,243;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,239,238,237,240,242;
                                            (!p x.
                                                 p IN D /\ x IN FV p
                                                 ==> i x IN
                                                     herbase
                                                     (functions
                                                     (IMAGE interp
                                                     hyps)))
                                            ==> (!p x.
                                                     p IN D /\
                                                     x IN FV p
                                                     ==> (if i x IN
                                                             herbase
                                                             (functions
                                                             (IMAGE
                                                              interp
                                                             hyps))
                                                          then 
                                                         i x
                                                          else 
                                                         @x.
                                                             x IN
                                                             herbase
                                                             (functions
                                                             (IMAGE
                                                              interp
                                                             hyps))) =
                                                         i x) [244]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,236;
                                            (!p x.
                                                 p IN D /\ x IN FV p
                                                 ==> i x IN
                                                     herbase
                                                     (functions
                                                     (IMAGE interp
                                                     hyps)))
                                            ==> (!p x.
                                                     p IN D /\
                                                     x IN FV p
                                                     ==> i' x = i x) [245]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "i'"),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,244;
                                            !p x.
                                                p IN D /\ x IN FV p
                                                ==> i' x = i x [246]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p x. p IN D /\\ x IN FV(p)\n                      ==> i(x) IN herbase(functions (IMAGE interp hyps))")
  MP_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,235,245;
                                            (!p x.
                                                 p IN D /\ x IN FV p
                                                 ==> i' x = i x)
                                            ==> (!x.
                                                     (?x'.
                                                          x =
                                                          formsubst i
                                                          x' /\
                                                          x' IN D) =
                                                     (?x'.
                                                          x =
                                                          formsubst i'
                                                          x' /\
                                                          x' IN D)) [247]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [FORMSUBST_VALUATION]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137;
                                            (!p x.
                                                 p IN D /\ x IN FV p
                                                 ==> i' x = i x)
                                            ==> IMAGE (formsubst i) D =
                                                IMAGE (formsubst i') D [248]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,247;
                                            (!p x.
                                                 p IN D /\ x IN FV p
                                                 ==> i' x = i x)
                                            ==> resolve p A' B' =
                                                IMAGE (formsubst i') D [249]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,248;
                                            resolve p A' B' =
                                            IMAGE (formsubst i') D [250]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!p x. p IN D /\\ x IN FV(p) ==> (i'(x):term = i(x))") MP_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,246,249;
                                            (!x.
                                                 i' x IN
                                                 herbase
                                                 (functions
                                                 (IMAGE interp hyps))) /\
                                            resolve p A' B' =
                                            IMAGE (formsubst i') D [251]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,138,250;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "i':num->term")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,137,251;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "i' = \\x:num. if i(x) IN herbase (functions (IMAGE interp hyps))\n                 then i(x)\n                 else @x. x IN herbase (functions (IMAGE interp hyps))")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,135,134,136;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "D = IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))\n                        (A DIFF A1 UNION C DIFF B1)")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,132,133;
                                      (?i.
                                           resolve p A' B' =
                                           IMAGE (formsubst i)
                                           (IMAGE
                                            (formsubst
                                            (mgu
                                            (A1 UNION {~~ l | l IN B1})))
                                           (A DIFF A1 UNION C DIFF B1)))
                                      ==> (?i.
                                               (!x.
                                                    i x IN
                                                    herbase
                                                    (functions
                                                    (IMAGE interp hyps))) /\
                                               resolve p A' B' =
                                               IMAGE (formsubst i)
                                               (IMAGE
                                                (formsubst
                                                (mgu
                                                (A1 UNION
                                                 {~~ l | l IN B1})))
                                               (A DIFF A1 UNION
                                                C DIFF B1))) [252]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "i:num->term"))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,131;
                                      resolve p A' B' instance_of
                                      IMAGE
                                      (formsubst
                                      (mgu (A1 UNION {~~ l | l IN B1})))
                                      (A DIFF A1 UNION C DIFF B1)
                                      ==> (?i.
                                               (!x.
                                                    i x IN
                                                    herbase
                                                    (functions
                                                    (IMAGE interp hyps))) /\
                                               resolve p A' B' =
                                               IMAGE (formsubst i)
                                               (IMAGE
                                                (formsubst
                                                (mgu
                                                (A1 UNION
                                                 {~~ l | l IN B1})))
                                               (A DIFF A1 UNION
                                                C DIFF B1))) [253]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [instance_of]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,252;
                                      ?i.
                                          (!x.
                                               i x IN
                                               herbase
                                               (functions
                                               (IMAGE interp hyps))) /\
                                          resolve p A' B' =
                                          IMAGE (formsubst i)
                                          (IMAGE
                                           (formsubst
                                           (mgu
                                           (A1 UNION {~~ l | l IN B1})))
                                          (A DIFF A1 UNION C DIFF B1)) [254]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "resolve p A' B' instance_of\n     IMAGE (formsubst (mgu (A1 UNION {~~ l | l IN B1})))\n     (A DIFF A1 UNION C DIFF B1)")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,253;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,98,130,254;
                                    resolve p A' B' instance_of
                                    IMAGE
                                    (formsubst
                                    (mgu (A1 UNION {~~ l | l IN B1})))
                                    (A DIFF A1 UNION C DIFF B1)
                                    ==> (?cl.
                                             semresproof2 M hyps cl /\
                                             (?i.
                                                  (!x.
                                                       i x IN
                                                       herbase
                                                       (functions
                                                       (IMAGE interp
                                                       hyps))) /\
                                                  resolve p A' B' =
                                                  IMAGE (formsubst i)
                                                  cl)) [255]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (EXISTS_TAC (rand (concl th))))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,97;
                                    (ismgu (A1 UNION {~~ l | l IN B1})
                                     (mgu (A1 UNION {~~ l | l IN B1}))
                                     ==> resolve p A' B' instance_of
                                         IMAGE
                                         (formsubst
                                         (mgu
                                         (A1 UNION {~~ l | l IN B1})))
                                         (A DIFF A1 UNION C DIFF B1))
                                    ==> (?cl.
                                             semresproof2 M hyps cl /\
                                             (?i.
                                                  (!x.
                                                       i x IN
                                                       herbase
                                                       (functions
                                                       (IMAGE interp
                                                       hyps))) /\
                                                  resolve p A' B' =
                                                  IMAGE (formsubst i)
                                                  cl)) [256]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,96,255;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "mgu (A1 UNION {~~ l | l IN B1})")))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,86,85,84,83,82,256;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,81;
                                (?A1 B1.
                                     A1 SUBSET A /\
                                     B1 SUBSET C /\
                                     ~(A1 = {}) /\
                                     ~(B1 = {}) /\
                                     (?i.
                                          Unifies i
                                          (A1 UNION {~~ l | l IN B1})) /\
                                     (!j.
                                          ismgu
                                          (A1 UNION {~~ l | l IN B1})
                                          j
                                          ==> resolve p A' B' instance_of
                                              IMAGE (formsubst j)
                                              (A DIFF A1 UNION
                                               C DIFF B1)))
                                ==> (?cl.
                                         semresproof2 M hyps cl /\
                                         (?i.
                                              (!x.
                                                   i x IN
                                                   herbase
                                                   (functions
                                                   (IMAGE interp hyps))) /\
                                              resolve p A' B' =
                                              IMAGE (formsubst i) cl)) [257]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "A1:form->bool")
     (X_CHOOSE_THEN (parse_term "B1:form->bool") MP_TAC))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,80;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,55,79,257;
                              (?j.
                                   (!x.
                                        termsubst j
                                        (termsubst (rename B (FVS A))
                                        x) =
                                        x) /\
                                   (!x.
                                        termsubst (rename B (FVS A))
                                        (termsubst j x) =
                                        x))
                              ==> (clause A /\
                                   clause C /\
                                   FVS A INTER FVS C = {} /\
                                   A' instance_of A /\
                                   B' instance_of C
                                   ==> (?A1 B1.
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
                                                      C DIFF B1))))
                              ==> (?cl.
                                       semresproof2 M hyps cl /\
                                       (?i.
                                            (!x.
                                                 i x IN
                                                 herbase
                                                 (functions
                                                 (IMAGE interp hyps))) /\
                                            resolve p A' B' =
                                            IMAGE (formsubst i) cl)) [258]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "j:num->term") ((o) ASSUME_TAC CONJUNCT1))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,54;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
  [FUN_EQ_THM; o_THM; I_DEF; BETA_THM]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,53,258;
                            (?j.
                                 termsubst j o
                                 termsubst (rename B (FVS A)) =
                                 I /\
                                 termsubst (rename B (FVS A)) o
                                 termsubst j =
                                 I) /\
                            FVS C INTER FVS A = {}
                            ==> (clause A /\
                                 clause C /\
                                 FVS A INTER FVS C = {} /\
                                 A' instance_of A /\
                                 B' instance_of C
                                 ==> (?A1 B1.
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
                                                   IMAGE (formsubst j)
                                                   (A DIFF A1 UNION
                                                    C DIFF B1))))
                            ==> (?cl.
                                     semresproof2 M hyps cl /\
                                     (?i.
                                          (!x.
                                               i x IN
                                               herbase
                                               (functions
                                               (IMAGE interp hyps))) /\
                                          resolve p A' B' =
                                          IMAGE (formsubst i) cl)) [259]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,52;
                            renaming (rename B (FVS A)) /\
                            FVS
                            (IMAGE (formsubst (rename B (FVS A))) B) INTER
                            FVS A =
                            {}
                            ==> (clause A /\
                                 clause C /\
                                 FVS A INTER FVS C = {} /\
                                 A' instance_of A /\
                                 B' instance_of C /\
                                 p IN A' /\
                                 ~~ p IN B' /\
                                 resolve p A' B' = resolve p A' B'
                                 ==> (?A1 B1.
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
                                                   IMAGE (formsubst j)
                                                   (A DIFF A1 UNION
                                                    C DIFF B1))))
                            ==> (?cl.
                                     semresproof2 M hyps cl /\
                                     (?i.
                                          (!x.
                                               i x IN
                                               herbase
                                               (functions
                                               (IMAGE interp hyps))) /\
                                          resolve p A' B' =
                                          IMAGE (formsubst i) cl)) [260]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [renaming]),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,259;
                            (FINITE (FVS A) /\ clause B
                             ==> renaming (rename B (FVS A)) /\
                                 FVS
                                 (IMAGE (formsubst (rename B (FVS A)))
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
                                 resolve p A' B' = resolve p A' B'
                                 ==> (?A1 B1.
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
                                                   IMAGE (formsubst j)
                                                   (A DIFF A1 UNION
                                                    C DIFF B1))))
                            ==> (?cl.
                                     semresproof2 M hyps cl /\
                                     (?i.
                                          (!x.
                                               i x IN
                                               herbase
                                               (functions
                                               (IMAGE interp hyps))) /\
                                          resolve p A' B' =
                                          IMAGE (formsubst i) cl)) [261]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,51,260;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "B:form->bool"; parse_term "FVS(A)"] rename)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,50,261;
                          (clause A /\
                           clause
                           (IMAGE (formsubst (rename B (FVS A))) B) /\
                           FVS A INTER
                           FVS (IMAGE (formsubst (rename B (FVS A))) B) =
                           {} /\
                           A' instance_of A /\
                           B' instance_of
                           IMAGE (formsubst (rename B (FVS A))) B /\
                           p IN A' /\
                           ~~ p IN B' /\
                           resolve p A' B' = resolve p A' B'
                           ==> (?A1 B1.
                                    A1 SUBSET A /\
                                    B1 SUBSET
                                    IMAGE
                                    (formsubst (rename B (FVS A)))
                                    B /\
                                    ~(A1 = {}) /\
                                    ~(B1 = {}) /\
                                    (?i.
                                         Unifies i
                                         (A1 UNION {~~ l | l IN B1})) /\
                                    (!j.
                                         ismgu
                                         (A1 UNION {~~ l | l IN B1})
                                         j
                                         ==> resolve p A' B' instance_of
                                             IMAGE (formsubst j)
                                             (A DIFF A1 UNION
                                              IMAGE
                                              (formsubst
                                              (rename B (FVS A)))
                                              B DIFF
                                              B1))))
                          ==> (?cl.
                                   semresproof2 M hyps cl /\
                                   (?i.
                                        (!x.
                                             i x IN
                                             herbase
                                             (functions
                                             (IMAGE interp hyps))) /\
                                        resolve p A' B' =
                                        IMAGE (formsubst i) cl)) [262]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "C = IMAGE (formsubst (rename B (FVS A))) B")),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,49;
                          ?cl.
                              semresproof2 M hyps cl /\
                              (?i.
                                   (!x.
                                        i x IN
                                        herbase
                                        (functions (IMAGE interp hyps))) /\
                                   resolve p A' B' =
                                   IMAGE (formsubst i) cl) [263]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "A:form->bool";
     parse_term "IMAGE (formsubst (rename B (FVS A))) B";
     parse_term "A':form->bool";
     parse_term "B':form->bool";
     parse_term "resolve p A' B'";
     parse_term "p:form"] LIFTING_LEMMA)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,262;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,47,46,48,263;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k2:num->term") ((o) STRIP_ASSUME_TAC GSYM))),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,44,45;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,39,42,41,43;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k1:num->term") ((o) STRIP_ASSUME_TAC GSYM))),6,5,4,3,10,22,24,31,33,37,36,35,39,40;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,5,4,3,10,22,24,31,33,37,36,35,38;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),6,5,4,3,10,22,24,31,33,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN (parse_term "B:form->bool") MP_TAC)) MP_TAC)),6,5,4,3,10,22,24,31,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN (parse_term "A:form->bool") MP_TAC)) MP_TAC)),6,5,4,3,10,22,24,30;
          !p cl1 cl2.
              (psemresproof (holds M w) ghyps cl1 /\
               (?cl.
                    semresproof2 M hyps cl /\
                    (?i.
                         (!x.
                              i x IN
                              herbase (functions (IMAGE interp hyps))) /\
                         cl1 = IMAGE (formsubst i) cl))) /\
              (psemresproof (holds M w) ghyps cl2 /\
               (?cl.
                    semresproof2 M hyps cl /\
                    (?i.
                         (!x.
                              i x IN
                              herbase (functions (IMAGE interp hyps))) /\
                         cl2 = IMAGE (formsubst i) cl))) /\
              (~pholds (holds M w) (interp cl1) \/
               ~pholds (holds M w) (interp cl2)) /\
              p IN cl1 /\
              ~~ p IN cl2
              ==> psemresproof (holds M w) ghyps (resolve p cl1 cl2) /\
                  (?cl.
                       semresproof2 M hyps cl /\
                       (?i.
                            (!x.
                                 i x IN
                                 herbase
                                 (functions (IMAGE interp hyps))) /\
                            resolve p cl1 cl2 = IMAGE (formsubst i) cl)) [264] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:form";
  parse_term "A':form->bool";
  parse_term "B':form->bool"]),6,5,4,3,10,22,24,29;
          (!cl.
               cl IN ghyps
               ==> psemresproof (holds M w) ghyps cl /\
                   (?cl'.
                        semresproof2 M hyps cl' /\
                        (?i.
                             (!x.
                                  i x IN
                                  herbase
                                  (functions (IMAGE interp hyps))) /\
                             cl = IMAGE (formsubst i) cl'))) /\
          (!p cl1 cl2.
               (psemresproof (holds M w) ghyps cl1 /\
                (?cl.
                     semresproof2 M hyps cl /\
                     (?i.
                          (!x.
                               i x IN
                               herbase (functions (IMAGE interp hyps))) /\
                          cl1 = IMAGE (formsubst i) cl))) /\
               (psemresproof (holds M w) ghyps cl2 /\
                (?cl.
                     semresproof2 M hyps cl /\
                     (?i.
                          (!x.
                               i x IN
                               herbase (functions (IMAGE interp hyps))) /\
                          cl2 = IMAGE (formsubst i) cl))) /\
               (~pholds (holds M w) (interp cl1) \/
                ~pholds (holds M w) (interp cl2)) /\
               p IN cl1 /\
               ~~ p IN cl2
               ==> psemresproof (holds M w) ghyps (resolve p cl1 cl2) /\
                   (?cl.
                        semresproof2 M hyps cl /\
                        (?i.
                             (!x.
                                  i x IN
                                  herbase
                                  (functions (IMAGE interp hyps))) /\
                             resolve p cl1 cl2 = IMAGE (formsubst i) cl))) [265]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,10,22,24,28,264;
          !cl0.
              psemresproof (holds M w) ghyps cl0
              ==> psemresproof (holds M w) ghyps cl0 /\
                  (?cl.
                       semresproof2 M hyps cl /\
                       (?i.
                            (!x.
                                 i x IN
                                 herbase
                                 (functions (IMAGE interp hyps))) /\
                            cl0 = IMAGE (formsubst i) cl)) [266]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC psemresproof_INDUCT),6,5,4,3,10,22,24,265;
          !cl0.
              psemresproof (holds M w) ghyps cl0
              ==> (?cl.
                       semresproof2 M hyps cl /\
                       (?i.
                            (!x.
                                 i x IN
                                 herbase
                                 (functions (IMAGE interp hyps))) /\
                            cl0 = IMAGE (formsubst i) cl)) [267]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b <=> a ==> a /\\ b")]),6,5,4,3,10,22,24,266;
          (?cl.
               semresproof2 M hyps cl /\
               (?i.
                    (!x.
                         i x IN herbase (functions (IMAGE interp hyps))) /\
                    {} = IMAGE (formsubst i) cl))
          ==> semresproof2 M hyps {} [268]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [INSTANCE_OF_EMPTY; instance_of]),6,5,4,3,10,22,24;
          (psemresproof (holds M w) ghyps {}
           ==> (?cl.
                    semresproof2 M hyps cl /\
                    (?i.
                         (!x.
                              i x IN
                              herbase (functions (IMAGE interp hyps))) /\
                         {} = IMAGE (formsubst i) cl)))
          ==> psemresproof (holds M w) ghyps {}
          ==> semresproof2 M hyps {} [269]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> c) ==> (a ==> b) ==> (a ==> c)"))),6,5,4,3,10,22,24,268;
          (!cl0.
               psemresproof (holds M w) ghyps cl0
               ==> (?cl.
                        semresproof2 M hyps cl /\
                        (?i.
                             (!x.
                                  i x IN
                                  herbase
                                  (functions (IMAGE interp hyps))) /\
                             cl0 = IMAGE (formsubst i) cl)))
          ==> psemresproof (holds M w) ghyps {}
          ==> semresproof2 M hyps {} [270]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "{}:form->bool")))),6,5,4,3,10,22,24,269;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!cl0. psemresproof (holds M (w:num->A)) ghyps cl0\n           ==> ?cl. semresproof2 M hyps cl /\\\n                    ?i. (!x. i(x) IN herbase(functions(IMAGE interp hyps))) /\\\n                        (cl0 = IMAGE (formsubst i) cl)")
  MP_TAC),6,5,4,3,10,22,24,267,270;
        psemresproof (holds M w)
        {IMAGE (formsubst v') cl | cl IN hyps /\
                                   (!x.
                                        v' x IN
                                        herbase
                                        (functions (IMAGE interp hyps)))}
        {}
        ==> semresproof2 M hyps {} [271]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "ghyps = {IMAGE(formsubst v) cl | v,cl |\n              cl IN hyps /\\\n              (!x. v(x) IN herbase (functions (IMAGE interp hyps)))}")),6,5,4,3,10,22,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "holds M (w:num->A)")))),6,5,4,3,10,22,271;
      (!w.
           psemresproof w
           {IMAGE (formsubst v') cl | cl IN hyps /\
                                      (!x.
                                           v' x IN
                                           herbase
                                           (functions
                                           (IMAGE interp hyps)))}
           {})
      ==> semresproof2 M hyps {} [272]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "w:num->A")) (MATCH_MP VALUATION_EXISTS))),6,5,4,3,10,21;
      ((!cl.
            cl IN
            {IMAGE (formsubst v') cl | cl IN hyps /\
                                       (!x.
                                            v' x IN
                                            herbase
                                            (functions
                                            (IMAGE interp hyps)))}
            ==> clause cl)
       ==> (!w.
                psemresproof w
                {IMAGE (formsubst v') cl | cl IN hyps /\
                                           (!x.
                                                v' x IN
                                                herbase
                                                (functions
                                                (IMAGE interp hyps)))}
                {}))
      ==> semresproof2 M hyps {} [273]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,10,20,272;
      (!w.
           (!cl.
                cl IN
                {IMAGE (formsubst v') cl | cl IN hyps /\
                                           (!x.
                                                v' x IN
                                                herbase
                                                (functions
                                                (IMAGE interp hyps)))}
                ==> clause cl)
           ==> psemresproof w
               {IMAGE (formsubst v') cl | cl IN hyps /\
                                          (!x.
                                               v' x IN
                                               herbase
                                               (functions
                                               (IMAGE interp hyps)))}
               {})
      ==> semresproof2 M hyps {} [274]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),6,5,4,3,10,273;
      ~psatisfiable
       {interp cl | cl IN
                    {IMAGE (formsubst v') cl | cl IN hyps /\
                                               (!x.
                                                    v' x IN
                                                    herbase
                                                    (functions
                                                    (IMAGE interp hyps)))}}
      ==> semresproof2 M hyps {} [275]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] PSEMRESPROOF_REFUTATION_COMPLETE)))),6,5,4,3,10,274;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(psatisfiable\n        {interp cl |\n         cl IN {IMAGE(formsubst v) cl | v,cl |\n                cl IN hyps /\\\n                (!x. v(x) IN herbase (functions (IMAGE interp hyps)))}})")
  MP_TAC),6,5,4,3,10,18,275;
    ((!p. p IN IMAGE interp hyps ==> qfree p)
    ==> ~(?d.
     d psatisfies
     {formsubst v' p | (!x.
                            v' x IN
                            herbase (functions (IMAGE interp hyps))) /\
                       p IN IMAGE interp hyps}))
    ==> semresproof2 M hyps {} [276]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,8,9;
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
    ==> semresproof2 M hyps {} [277]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,276;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "IMAGE interp hyps") HERBRAND_THEOREM)),6,5,4,3,277;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ========================================================================= *)
(* Propositional logic as subsystem of FOL, leading to compactness.          *)
(* ========================================================================= *)

let pholds = new_recursive_definition form_RECURSION
  `(pholds v False <=> F) /\
   (pholds v (Atom p l) <=> v (Atom p l)) /\
   (pholds v (q --> r) <=> pholds v q ==> pholds v r) /\
   (pholds v (!!x q) <=> v (!!x q))`;;

let PHOLDS = Miz3_inline.prove
 (`(pholds v False <=> F) /\
   (pholds v True <=> T) /\
   (pholds v (Atom p l) <=> v (Atom p l)) /\
   (pholds v (Not q) <=> ~(pholds v q)) /\
   (pholds v (q || r) <=> pholds v q \/ pholds v r) /\
   (pholds v (q && r) <=> pholds v q /\ pholds v r) /\
   (pholds v (q --> r) <=> pholds v q ==> pholds v r) /\
   (pholds v (q <-> r) <=> (pholds v q = pholds v r))`,
  ("@binding:Logic/fol_prop.ml:11:4:PHOLDS:0", {miz|parameter p be num;
parameter l be (term)list;
parameter q r be form;
parameter v be form->bool;
(pholds:(form->bool)->form->bool) (v:form->bool) (False:form) =
(F:bool) /\
(pholds:(form->bool)->form->bool) (v:form->bool) (True:form) = (T:bool) /\
(pholds:(form->bool)->form->bool) (v:form->bool)
((Atom:num->(term)list->form) (p:num) (l:(term)list)) =
(v:form->bool) ((Atom:num->(term)list->form) (p:num) (l:(term)list)) /\
(pholds:(form->bool)->form->bool) (v:form->bool)
((Not:form->form) (q:form)) =
~(pholds:(form->bool)->form->bool) (v:form->bool) (q:form) /\
(pholds:(form->bool)->form->bool) (v:form->bool) ((q:form) || (r:form)) =
((pholds:(form->bool)->form->bool) (v:form->bool) (q:form) \/
 (pholds:(form->bool)->form->bool) (v:form->bool) (r:form)) /\
(pholds:(form->bool)->form->bool) (v:form->bool) ((q:form) && (r:form)) =
((pholds:(form->bool)->form->bool) (v:form->bool) (q:form) /\
 (pholds:(form->bool)->form->bool) (v:form->bool) (r:form)) /\
(pholds:(form->bool)->form->bool) (v:form->bool)
((q:form) --> (r:form)) =
((pholds:(form->bool)->form->bool) (v:form->bool) (q:form)
 ==> (pholds:(form->bool)->form->bool) (v:form->bool) (r:form)) /\
(pholds:(form->bool)->form->bool) (v:form->bool)
((q:form) <-> (r:form)) =
(pholds:(form->bool)->form->bool) (v:form->bool) (q:form) =
(pholds:(form->bool)->form->bool) (v:form->bool) (r:form) [1]
proof
  (((pholds:(form->bool)->form->bool) (v:form->bool) (q:form)
    ==> (pholds:(form->bool)->form->bool) (v:form->bool) (r:form))
   ==> (pholds:(form->bool)->form->bool) (v:form->bool) (r:form)) =
  ((pholds:(form->bool)->form->bool) (v:form->bool) (q:form) \/
   (pholds:(form->bool)->form->bool) (v:form->bool) (r:form)) /\
  ~((~(pholds:(form->bool)->form->bool) (v:form->bool) (q:form)
     ==> ~(pholds:(form->bool)->form->bool) (v:form->bool) (r:form))
    ==> ~(pholds:(form->bool)->form->bool) (v:form->bool) (r:form)) =
  ((pholds:(form->bool)->form->bool) (v:form->bool) (q:form) /\
   (pholds:(form->bool)->form->bool) (v:form->bool) (r:form)) /\
  ~((~((pholds:(form->bool)->form->bool) (v:form->bool) (q:form)
       ==> (pholds:(form->bool)->form->bool) (v:form->bool) (r:form))
     ==> ~((pholds:(form->bool)->form->bool) (v:form->bool) (r:form)
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               (q:form)))
    ==> ~((pholds:(form->bool)->form->bool) (v:form->bool) (r:form)
          ==> (pholds:(form->bool)->form->bool) (v:form->bool) (q:form))) =
  (pholds:(form->bool)->form->bool) (v:form->bool) (q:form) =
  (pholds:(form->bool)->form->bool) (v:form->bool) (r:form) [2]
    by CONV_TAC TAUT;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; pholds]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Propositional satisfaction.                                               *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("psatisfies",(10,"right"));;

let psatisfies = new_definition
  `v psatisfies s <=> !p. p IN s ==> pholds v p`;;

let psatisfiable = new_definition
  `psatisfiable s <=> ?v. !p. p IN s ==> pholds v p`;;

let PSATISFIABLE_MONO = Miz3_inline.prove
 (`!A B. psatisfiable A /\ B SUBSET A ==> psatisfiable B`,
  ("@binding:Logic/fol_prop.ml:36:4:PSATISFIABLE_MONO:0", {miz|!(A:form->bool) (B:form->bool).
    (psatisfiable:(form->bool)->bool) (A:form->bool) /\
    (B:form->bool) SUBSET (A:form->bool)
    ==> (psatisfiable:(form->bool)->bool) (B:form->bool) [1]
proof
  !(A:form->bool) (B:form->bool).
      (?(v:form->bool).
           !(p:form).
               (p:form) IN (A:form->bool)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form)) /\
      (B:form->bool) SUBSET (A:form->bool)
      ==> (?(v:form->bool).
               !(p:form).
                   (p:form) IN (B:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form)) [2] by MESON_TAC [SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psatisfiable]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extensibility of finitely satisfiable set.                                *)
(* ------------------------------------------------------------------------- *)

let finsat = new_definition
  `finsat A <=> !B. B SUBSET A /\ FINITE(B) ==> psatisfiable B`;;

let FINSAT_MONO = Miz3_inline.prove
 (`!A B. finsat A /\ B SUBSET A ==> finsat B`,
  ("@binding:Logic/fol_prop.ml:47:4:FINSAT_MONO:0", {miz|!(A:form->bool) (B:form->bool).
    (finsat:(form->bool)->bool) (A:form->bool) /\
    (B:form->bool) SUBSET (A:form->bool)
    ==> (finsat:(form->bool)->bool) (B:form->bool) [1]
proof
  !(A:form->bool) (B:form->bool).
      (!(B:form->bool).
           (B:form->bool) SUBSET (A:form->bool) /\
           (FINITE:(form->bool)->bool) (B:form->bool)
           ==> (psatisfiable:(form->bool)->bool) (B:form->bool)) /\
      (B:form->bool) SUBSET (A:form->bool)
      ==> (!(B':form->bool).
               (B':form->bool) SUBSET (B:form->bool) /\
               (FINITE:(form->bool)->bool) (B':form->bool)
               ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) [2]
    by MESON_TAC [SUBSET_TRANS; FINITE_SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finsat]),2;
|miz}));;

let SATISFIABLE_MONO = Miz3_inline.prove
 (`!A B. psatisfiable A /\ B SUBSET A ==> psatisfiable B`,
  ("@binding:Logic/fol_prop.ml:51:4:SATISFIABLE_MONO:0", {miz|!(A:form->bool) (B:form->bool).
    (psatisfiable:(form->bool)->bool) (A:form->bool) /\
    (B:form->bool) SUBSET (A:form->bool)
    ==> (psatisfiable:(form->bool)->bool) (B:form->bool) [1]
proof
  !(A:form->bool) (B:form->bool).
      (?(v:form->bool).
           !(p:form).
               (p:form) IN (A:form->bool)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form)) /\
      (B:form->bool) SUBSET (A:form->bool)
      ==> (?(v:form->bool).
               !(p:form).
                   (p:form) IN (B:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form)) [2] by MESON_TAC [SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psatisfiable]),2;
|miz}));;

let FINSAT_SATISFIABLE = Miz3_inline.prove
 (`psatisfiable B ==> finsat B`,
  ("@binding:Logic/fol_prop.ml:55:4:FINSAT_SATISFIABLE:0", {miz|parameter B be form->bool;
(psatisfiable:(form->bool)->bool) (B:form->bool)
==> (finsat:(form->bool)->bool) (B:form->bool) [1]
proof
  (psatisfiable:(form->bool)->bool) (B:form->bool)
  ==> (!(B':form->bool).
           (B':form->bool) SUBSET (B:form->bool) /\
           (FINITE:(form->bool)->bool) (B':form->bool)
           ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) [2]
    by MESON_TAC [SATISFIABLE_MONO; SUBSET_TRANS; FINITE_SUBSET];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finsat]),2;
|miz}));;

let FINSAT_MAX = Miz3_inline.prove
 (`!A. finsat(A) ==> ?B. A SUBSET B /\ finsat(B) /\
                         !C. B SUBSET C /\ finsat(C) ==> (C = B)`,
  ("@binding:Logic/fol_prop.ml:60:4:FINSAT_MAX:0", {miz|!(A:form->bool).
    (finsat:(form->bool)->bool) (A:form->bool)
    ==> (?(B:form->bool).
             (A:form->bool) SUBSET (B:form->bool) /\
             (finsat:(form->bool)->bool) (B:form->bool) /\
             (!(C:form->bool).
                  (B:form->bool) SUBSET (C:form->bool) /\
                  (finsat:(form->bool)->bool) (C:form->bool)
                  ==> (C:form->bool) = (B:form->bool))) [1]
proof
  let A be form->bool;
  assume (finsat:(form->bool)->bool) (A:form->bool) [2];
  (!(x:form->bool).
       (?(y:form->bool).
            (A:form->bool) SUBSET (x:form->bool) /\
            (x:form->bool) SUBSET (y:form->bool) /\
            (finsat:(form->bool)->bool) (y:form->bool) \/
            (A:form->bool) SUBSET (y:form->bool) /\
            (y:form->bool) SUBSET (x:form->bool) /\
            (finsat:(form->bool)->bool) (x:form->bool))
       ==> (A:form->bool) SUBSET (x:form->bool) /\
           (x:form->bool) SUBSET (x:form->bool) /\
           (finsat:(form->bool)->bool) (x:form->bool)) /\
  (!(x:form->bool) (y:form->bool) (z:form->bool).
       ((A:form->bool) SUBSET (x:form->bool) /\
        (x:form->bool) SUBSET (y:form->bool) /\
        (finsat:(form->bool)->bool) (y:form->bool)) /\
       (A:form->bool) SUBSET (y:form->bool) /\
       (y:form->bool) SUBSET (z:form->bool) /\
       (finsat:(form->bool)->bool) (z:form->bool)
       ==> (A:form->bool) SUBSET (x:form->bool) /\
           (x:form->bool) SUBSET (z:form->bool) /\
           (finsat:(form->bool)->bool) (z:form->bool)) /\
  (!(x:form->bool) (y:form->bool).
       ((A:form->bool) SUBSET (x:form->bool) /\
        (x:form->bool) SUBSET (y:form->bool) /\
        (finsat:(form->bool)->bool) (y:form->bool)) /\
       (A:form->bool) SUBSET (y:form->bool) /\
       (y:form->bool) SUBSET (x:form->bool) /\
       (finsat:(form->bool)->bool) (x:form->bool)
       ==> (x:form->bool) = (y:form->bool)) [3]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC [SUBSET_TRANS; SUBSET_REFL; FINSAT_MONO; SUBSET_ANTISYM]),2;
  (poset:((form->bool)->(form->bool)->bool)->bool)
  (\(B:form->bool) (C:form->bool).
       (A:form->bool) SUBSET (B:form->bool) /\
       (B:form->bool) SUBSET (C:form->bool) /\
       (finsat:(form->bool)->bool) (C:form->bool)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poset; fld; IN_ELIM_THM]),2,3;
  (poset:((form->bool)->(form->bool)->bool)->bool)
  (\(B:form->bool) (C:form->bool).
       (A:form->bool) SUBSET (B:form->bool) /\
       (B:form->bool) SUBSET (C:form->bool) /\
       (finsat:(form->bool)->bool) (C:form->bool))
  ==> ((poset:((form->bool)->(form->bool)->bool)->bool)
       (\(B:form->bool) (C:form->bool).
            (A:form->bool) SUBSET (B:form->bool) /\
            (B:form->bool) SUBSET (C:form->bool) /\
            (finsat:(form->bool)->bool) (C:form->bool)) /\
       (!(P:(form->bool)->bool).
            (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
            (\(B:form->bool) (C:form->bool).
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (B:form->bool) SUBSET (C:form->bool) /\
                 (finsat:(form->bool)->bool) (C:form->bool))
            (P:(form->bool)->bool)
            ==> (?(y:form->bool).
                     (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                     (\(B:form->bool) 
                          (C:form->bool).
                          (A:form->bool) SUBSET (B:form->bool) /\
                          (B:form->bool) SUBSET (C:form->bool) /\
                          (finsat:(form->bool)->bool) (C:form->bool))
                     (y:form->bool) /\
                     (!(x:form->bool).
                          (P:(form->bool)->bool) (x:form->bool)
                          ==> (A:form->bool) SUBSET (x:form->bool) /\
                              (x:form->bool) SUBSET (y:form->bool) /\
                              (finsat:(form->bool)->bool)
                              (y:form->bool))))
       ==> (?(y:form->bool).
                (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                (\(B:form->bool) 
                     (C:form->bool).
                     (A:form->bool) SUBSET (B:form->bool) /\
                     (B:form->bool) SUBSET (C:form->bool) /\
                     (finsat:(form->bool)->bool) (C:form->bool))
                (y:form->bool) /\
                (!(x:form->bool).
                     (A:form->bool) SUBSET (y:form->bool) /\
                     (y:form->bool) SUBSET (x:form->bool) /\
                     (finsat:(form->bool)->bool) (x:form->bool)
                     ==> (y:form->bool) = (x:form->bool))))
  ==> (?(B:form->bool).
           (A:form->bool) SUBSET (B:form->bool) /\
           (finsat:(form->bool)->bool) (B:form->bool) /\
           (!(C:form->bool).
                (B:form->bool) SUBSET (C:form->bool) /\
                (finsat:(form->bool)->bool) (C:form->bool)
                ==> (C:form->bool) = (B:form->bool))) [5]
  proof
    assume (poset:((form->bool)->(form->bool)->bool)->bool)
           (\(B:form->bool) (C:form->bool).
                (A:form->bool) SUBSET (B:form->bool) /\
                (B:form->bool) SUBSET (C:form->bool) /\
                (finsat:(form->bool)->bool) (C:form->bool)) [6];
    !(x:form->bool).
        (?(y:form->bool).
             (A:form->bool) SUBSET (x:form->bool) /\
             (x:form->bool) SUBSET (y:form->bool) /\
             (finsat:(form->bool)->bool) (y:form->bool) \/
             (A:form->bool) SUBSET (y:form->bool) /\
             (y:form->bool) SUBSET (x:form->bool) /\
             (finsat:(form->bool)->bool) (x:form->bool)) =
        ((A:form->bool) SUBSET (x:form->bool) /\
         (finsat:(form->bool)->bool) (x:form->bool)) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [SUBSET_TRANS; FINSAT_MONO; SUBSET_REFL]),2,6;
    (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
    (\(B:form->bool) (C:form->bool).
         (A:form->bool) SUBSET (B:form->bool) /\
         (B:form->bool) SUBSET (C:form->bool) /\
         (finsat:(form->bool)->bool) (C:form->bool)) =
    (\(B:form->bool).
         (A:form->bool) SUBSET (B:form->bool) /\
         (finsat:(form->bool)->bool) (B:form->bool)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; fld; IN_ELIM_THM]),2,6,7;
    (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
    (\(B:form->bool) (C:form->bool).
         (A:form->bool) SUBSET (B:form->bool) /\
         (B:form->bool) SUBSET (C:form->bool) /\
         (finsat:(form->bool)->bool) (C:form->bool)) =
    (\(B:form->bool).
         (A:form->bool) SUBSET (B:form->bool) /\
         (finsat:(form->bool)->bool) (B:form->bool))
    ==> ((!(P:(form->bool)->bool).
              (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
              (\(B:form->bool) (C:form->bool).
                   (A:form->bool) SUBSET (B:form->bool) /\
                   (B:form->bool) SUBSET (C:form->bool) /\
                   (finsat:(form->bool)->bool) (C:form->bool))
              (P:(form->bool)->bool)
              ==> (?(y:form->bool).
                       (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                       (\(B:form->bool) 
                            (C:form->bool).
                            (A:form->bool) SUBSET (B:form->bool) /\
                            (B:form->bool) SUBSET (C:form->bool) /\
                            (finsat:(form->bool)->bool) (C:form->bool))
                       (y:form->bool) /\
                       (!(x:form->bool).
                            (P:(form->bool)->bool) (x:form->bool)
                            ==> (A:form->bool) SUBSET (x:form->bool) /\
                                (x:form->bool) SUBSET (y:form->bool) /\
                                (finsat:(form->bool)->bool)
                                (y:form->bool))))
         ==> (?(y:form->bool).
                  (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                  (\(B:form->bool) 
                       (C:form->bool).
                       (A:form->bool) SUBSET (B:form->bool) /\
                       (B:form->bool) SUBSET (C:form->bool) /\
                       (finsat:(form->bool)->bool) (C:form->bool))
                  (y:form->bool) /\
                  (!(x:form->bool).
                       (A:form->bool) SUBSET (y:form->bool) /\
                       (y:form->bool) SUBSET (x:form->bool) /\
                       (finsat:(form->bool)->bool) (x:form->bool)
                       ==> (y:form->bool) = (x:form->bool))))
    ==> (?(B:form->bool).
             (A:form->bool) SUBSET (B:form->bool) /\
             (finsat:(form->bool)->bool) (B:form->bool) /\
             (!(C:form->bool).
                  (B:form->bool) SUBSET (C:form->bool) /\
                  (finsat:(form->bool)->bool) (C:form->bool)
                  ==> (C:form->bool) = (B:form->bool))) [9]
    proof
      assume (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
             (\(B:form->bool) (C:form->bool).
                  (A:form->bool) SUBSET (B:form->bool) /\
                  (B:form->bool) SUBSET (C:form->bool) /\
                  (finsat:(form->bool)->bool) (C:form->bool)) =
             (\(B:form->bool).
                  (A:form->bool) SUBSET (B:form->bool) /\
                  (finsat:(form->bool)->bool) (B:form->bool)) [10];
      !(C:(form->bool)->bool).
          (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
          (\(B:form->bool) (C:form->bool).
               (A:form->bool) SUBSET (B:form->bool) /\
               (B:form->bool) SUBSET (C:form->bool) /\
               (finsat:(form->bool)->bool) (C:form->bool))
          (C:(form->bool)->bool)
          ==> (?(y:form->bool).
                   ((A:form->bool) SUBSET (y:form->bool) /\
                    (finsat:(form->bool)->bool) (y:form->bool)) /\
                   (!(x:form->bool).
                        (C:(form->bool)->bool) (x:form->bool)
                        ==> (A:form->bool) SUBSET (x:form->bool) /\
                            (x:form->bool) SUBSET (y:form->bool) /\
                            (finsat:(form->bool)->bool) (y:form->bool))) [11]
      proof
        let C be (form->bool)->bool;
        (!(x:form->bool) (y:form->bool).
             (C:(form->bool)->bool) (x:form->bool) /\
             (C:(form->bool)->bool) (y:form->bool)
             ==> (A:form->bool) SUBSET (x:form->bool) /\
                 (x:form->bool) SUBSET (y:form->bool) /\
                 (finsat:(form->bool)->bool) (y:form->bool) \/
                 (A:form->bool) SUBSET (y:form->bool) /\
                 (y:form->bool) SUBSET (x:form->bool) /\
                 (finsat:(form->bool)->bool) (x:form->bool))
        ==> (?(y:form->bool).
                 ((A:form->bool) SUBSET (y:form->bool) /\
                  (finsat:(form->bool)->bool) (y:form->bool)) /\
                 (!(x:form->bool).
                      (C:(form->bool)->bool) (x:form->bool)
                      ==> (A:form->bool) SUBSET (x:form->bool) /\
                          (x:form->bool) SUBSET (y:form->bool) /\
                          (finsat:(form->bool)->bool) (y:form->bool))) [12]
        proof
          assume !(x:form->bool) (y:form->bool).
                     (C:(form->bool)->bool) (x:form->bool) /\
                     (C:(form->bool)->bool) (y:form->bool)
                     ==> (A:form->bool) SUBSET (x:form->bool) /\
                         (x:form->bool) SUBSET (y:form->bool) /\
                         (finsat:(form->bool)->bool) (y:form->bool) \/
                         (A:form->bool) SUBSET (y:form->bool) /\
                         (y:form->bool) SUBSET (x:form->bool) /\
                         (finsat:(form->bool)->bool) (x:form->bool) [13];
          (C:(form->bool)->bool) = {}
          ==> (?(y:form->bool).
                   ((A:form->bool) SUBSET (y:form->bool) /\
                    (finsat:(form->bool)->bool) (y:form->bool)) /\
                   (!(x:form->bool).
                        (C:(form->bool)->bool) (x:form->bool)
                        ==> (A:form->bool) SUBSET (x:form->bool) /\
                            (x:form->bool) SUBSET (y:form->bool) /\
                            (finsat:(form->bool)->bool) (y:form->bool))) [14]
          proof
            assume (C:(form->bool)->bool) = {} [15];
            ((A:form->bool) SUBSET (A:form->bool) /\
             (finsat:(form->bool)->bool) (A:form->bool)) /\
            (!(x:form->bool).
                 (C:(form->bool)->bool) (x:form->bool)
                 ==> (A:form->bool) SUBSET (x:form->bool) /\
                     (x:form->bool) SUBSET (A:form->bool) /\
                     (finsat:(form->bool)->bool) (A:form->bool)) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EMPTY; SUBSET_REFL]),2,6,10,13,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A:form->bool")),2,6,10,13,15,16;
          ~((C:(form->bool)->bool) = {})
          ==> (?(y:form->bool).
                   ((A:form->bool) SUBSET (y:form->bool) /\
                    (finsat:(form->bool)->bool) (y:form->bool)) /\
                   (!(x:form->bool).
                        (C:(form->bool)->bool) (x:form->bool)
                        ==> (A:form->bool) SUBSET (x:form->bool) /\
                            (x:form->bool) SUBSET (y:form->bool) /\
                            (finsat:(form->bool)->bool) (y:form->bool))) [17]
          proof
            assume ~((C:(form->bool)->bool) = {}) [18];
            !(u:form->bool).
                (u:form->bool) IN (C:(form->bool)->bool)
                ==> ((A:form->bool) SUBSET
                     (UNIONS:((form->bool)->bool)->form->bool)
                     (C:(form->bool)->bool) /\
                     (finsat:(form->bool)->bool)
                     ((UNIONS:((form->bool)->bool)->form->bool)
                     (C:(form->bool)->bool))) /\
                    (!(x:form->bool).
                         (C:(form->bool)->bool) (x:form->bool)
                         ==> (A:form->bool) SUBSET (x:form->bool) /\
                             (x:form->bool) SUBSET
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool) /\
                             (finsat:(form->bool)->bool)
                             ((UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool))) [19]
            proof
              let u be form->bool;
              (C:(form->bool)->bool) (u:form->bool)
              ==> ((A:form->bool) SUBSET
                   (UNIONS:((form->bool)->bool)->form->bool)
                   (C:(form->bool)->bool) /\
                   (finsat:(form->bool)->bool)
                   ((UNIONS:((form->bool)->bool)->form->bool)
                   (C:(form->bool)->bool))) /\
                  (!(x:form->bool).
                       (C:(form->bool)->bool) (x:form->bool)
                       ==> (A:form->bool) SUBSET (x:form->bool) /\
                           (x:form->bool) SUBSET
                           (UNIONS:((form->bool)->bool)->form->bool)
                           (C:(form->bool)->bool) /\
                           (finsat:(form->bool)->bool)
                           ((UNIONS:((form->bool)->bool)->form->bool)
                           (C:(form->bool)->bool))) [20]
              proof
                assume (C:(form->bool)->bool) (u:form->bool) [21];
                !(x:form).
                    (x:form) IN (A:form->bool)
                    ==> (?(u:form->bool).
                             (u:form->bool) IN (C:(form->bool)->bool) /\
                             (x:form) IN (u:form->bool)) [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; IN]),2,6,10,13,18,21;
                (A:form->bool) SUBSET
                (UNIONS:((form->bool)->bool)->form->bool)
                (C:(form->bool)->bool) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS; SUBSET; IN_ELIM_THM]),2,6,10,13,18,21,22;
                (A:form->bool) SUBSET
                (UNIONS:((form->bool)->bool)->form->bool)
                (C:(form->bool)->bool)
                ==> ((A:form->bool) SUBSET
                     (UNIONS:((form->bool)->bool)->form->bool)
                     (C:(form->bool)->bool) /\
                     (finsat:(form->bool)->bool)
                     ((UNIONS:((form->bool)->bool)->form->bool)
                     (C:(form->bool)->bool))) /\
                    (!(x:form->bool).
                         (C:(form->bool)->bool) (x:form->bool)
                         ==> (A:form->bool) SUBSET (x:form->bool) /\
                             (x:form->bool) SUBSET
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool) /\
                             (finsat:(form->bool)->bool)
                             ((UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool))) [24]
                proof
                  assume (A:form->bool) SUBSET
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (C:(form->bool)->bool) [25];
                  ?(U:form->bool).
                      (U:form->bool) IN (C:(form->bool)->bool) [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN]),2,6,10,13,18,21,25;
                  {} SUBSET
                  (UNIONS:((form->bool)->bool)->form->bool)
                  (C:(form->bool)->bool)
                  ==> (?(U:form->bool).
                           (U:form->bool) IN (C:(form->bool)->bool) /\
                           {} SUBSET (U:form->bool)) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EMPTY_SUBSET]),2,6,10,13,18,21,25,26;
                  !(p:form) (s:form->bool).
                      ((s:form->bool) SUBSET
                       (UNIONS:((form->bool)->bool)->form->bool)
                       (C:(form->bool)->bool)
                       ==> (?(U:form->bool).
                                (U:form->bool) IN
                                (C:(form->bool)->bool) /\
                                (s:form->bool) SUBSET (U:form->bool)))
                      ==> (p:form) INSERT (s:form->bool) SUBSET
                          (UNIONS:((form->bool)->bool)->form->bool)
                          (C:(form->bool)->bool)
                      ==> (?(U:form->bool).
                               (U:form->bool) IN (C:(form->bool)->bool) /\
                               (p:form) INSERT (s:form->bool) SUBSET
                               (U:form->bool)) [28]
                  proof
                    let p be form;
                    !(W:form->bool).
                        ((W:form->bool) SUBSET
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (C:(form->bool)->bool)
                         ==> (?(U:form->bool).
                                  (U:form->bool) IN
                                  (C:(form->bool)->bool) /\
                                  (W:form->bool) SUBSET (U:form->bool)))
                        ==> (p:form) INSERT (W:form->bool) SUBSET
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (C:(form->bool)->bool)
                        ==> (?(U:form->bool).
                                 (U:form->bool) IN
                                 (C:(form->bool)->bool) /\
                                 (p:form) INSERT (W:form->bool) SUBSET
                                 (U:form->bool)) [29]
                    proof
                      let W be form->bool;
                      (p:form) INSERT (W:form->bool) SUBSET
                      (UNIONS:((form->bool)->bool)->form->bool)
                      (C:(form->bool)->bool)
                      ==> ((W:form->bool) SUBSET
                           (UNIONS:((form->bool)->bool)->form->bool)
                           (C:(form->bool)->bool)
                           ==> (?(U:form->bool).
                                    (U:form->bool) IN
                                    (C:(form->bool)->bool) /\
                                    (W:form->bool) SUBSET
                                    (U:form->bool)))
                      ==> (p:form) INSERT (W:form->bool) SUBSET
                          (UNIONS:((form->bool)->bool)->form->bool)
                          (C:(form->bool)->bool)
                      ==> (?(U:form->bool).
                               (U:form->bool) IN (C:(form->bool)->bool) /\
                               (p:form) INSERT (W:form->bool) SUBSET
                               (U:form->bool)) [30]
                      proof
                        assume (p:form) INSERT (W:form->bool) SUBSET
                               (UNIONS:((form->bool)->bool)->form->bool)
                               (C:(form->bool)->bool) [31];
                        (W:form->bool) SUBSET
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (C:(form->bool)->bool) [32]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; IN_INSERT; IN]),2,6,10,13,18,21,25,31;
                        (W:form->bool) SUBSET
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (C:(form->bool)->bool)
                        ==> ((W:form->bool) SUBSET
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool)
                             ==> (?(U:form->bool).
                                      (U:form->bool) IN
                                      (C:(form->bool)->bool) /\
                                      (W:form->bool) SUBSET
                                      (U:form->bool)))
                        ==> (?(U:form->bool).
                                 (U:form->bool) IN
                                 (C:(form->bool)->bool) /\
                                 (p:form) INSERT (W:form->bool) SUBSET
                                 (U:form->bool)) [33]
                        proof
                          assume (W:form->bool) SUBSET
                                 (UNIONS:((form->bool)->bool)->form->bool)
                                 (C:(form->bool)->bool) [34];
                          !(v1:form->bool).
                              (!(x:form).
                                   (W:form->bool) (x:form)
                                   ==> (v1:form->bool) (x:form))
                              ==> (C:(form->bool)->bool)
                                  (v1:form->bool)
                              ==> (?(U:form->bool).
                                       (C:(form->bool)->bool)
                                       (U:form->bool) /\
                                       (!(x:form).
                                            (W:form->bool) (x:form) \/
                                            (x:form) = (p:form)
                                            ==> (U:form->bool) (x:form))) [35]
                          proof
                            let v1 be form->bool;
                            assume !(x:form).
                                       (W:form->bool) (x:form)
                                       ==> (v1:form->bool) (x:form) [36];
                            assume (C:(form->bool)->bool)
                                   (v1:form->bool) [37];
                            !(v2:form->bool).
                                (v2:form->bool) (p:form)
                                ==> (C:(form->bool)->bool)
                                    (v2:form->bool)
                                ==> (?(U:form->bool).
                                         (C:(form->bool)->bool)
                                         (U:form->bool) /\
                                         (!(x:form).
                                              (W:form->bool) (x:form) \/
                                              (x:form) = (p:form)
                                              ==> (U:form->bool)
                                                  (x:form))) [38]
                            proof
                              let v2 be form->bool;
                              assume (v2:form->bool) (p:form) [39];
                              assume (C:(form->bool)->bool)
                                     (v2:form->bool) [40];
                              (finsat:(form->bool)->bool)
                              (v2:form->bool)
                              ==> (v1:form->bool) SUBSET
                                  (v2:form->bool)
                              ==> (A:form->bool) SUBSET (v1:form->bool)
                              ==> (?(U:form->bool).
                                       (C:(form->bool)->bool)
                                       (U:form->bool) /\
                                       (!(x:form).
                                            (W:form->bool) (x:form) \/
                                            (x:form) = (p:form)
                                            ==> (U:form->bool) (x:form))) [41]
                              proof
                                assume (finsat:(form->bool)->bool)
                                       (v2:form->bool) [42];
                                assume (v1:form->bool) SUBSET
                                       (v2:form->bool) [43];
                                assume (A:form->bool) SUBSET
                                       (v1:form->bool) [44];
                                (finsat:(form->bool)->bool)
                                (v2:form->bool)
                                ==> (!(x:form).
                                         (v1:form->bool) (x:form)
                                         ==> (v2:form->bool) (x:form))
                                ==> (!(x:form).
                                         (A:form->bool) (x:form)
                                         ==> (v1:form->bool) (x:form))
                                ==> (v2:form->bool) (p:form)
                                ==> (C:(form->bool)->bool)
                                    (v2:form->bool)
                                ==> (!(x:form).
                                         (W:form->bool) (x:form)
                                         ==> (v1:form->bool) (x:form))
                                ==> (C:(form->bool)->bool)
                                    (v1:form->bool)
                                ==> (!(x:form).
                                         (W:form->bool) (x:form)
                                         ==> (UNIONS:((form->bool)->bool)->form->bool)
                                             (C:(form->bool)->bool)
                                             (x:form))
                                ==> (!(x:form).
                                         (A:form->bool) (x:form)
                                         ==> (UNIONS:((form->bool)->bool)->form->bool)
                                             (C:(form->bool)->bool)
                                             (x:form))
                                ==> (C:(form->bool)->bool)
                                    (u:form->bool)
                                ==> ~((C:(form->bool)->bool) = {})
                                ==> (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                                    (\(B:form->bool) (C:form->bool).
                                         (!(x:form).
                                              (A:form->bool) (x:form)
                                              ==> (B:form->bool)
                                                  (x:form)) /\
                                         (!(x:form).
                                              (B:form->bool) (x:form)
                                              ==> (C:form->bool)
                                                  (x:form)) /\
                                         (finsat:(form->bool)->bool)
                                         (C:form->bool)) =
                                    (\(B:form->bool).
                                         (!(x:form).
                                              (A:form->bool) (x:form)
                                              ==> (B:form->bool)
                                                  (x:form)) /\
                                         (finsat:(form->bool)->bool)
                                         (B:form->bool))
                                ==> (poset:((form->bool)->(form->bool)->bool)->bool)
                                    (\(B:form->bool) (C:form->bool).
                                         (!(x:form).
                                              (A:form->bool) (x:form)
                                              ==> (B:form->bool)
                                                  (x:form)) /\
                                         (!(x:form).
                                              (B:form->bool) (x:form)
                                              ==> (C:form->bool)
                                                  (x:form)) /\
                                         (finsat:(form->bool)->bool)
                                         (C:form->bool))
                                ==> (!(x:form).
                                         (W:form->bool) (x:form) \/
                                         (x:form) = (p:form)
                                         ==> (v2:form->bool) (x:form)) [45]
                                proof
                                  assume (finsat:(form->bool)->bool)
                                         (v2:form->bool) [46];
                                  assume !(x:form).
                                             (v1:form->bool) (x:form)
                                             ==> (v2:form->bool)
                                                 (x:form) [47];
                                  assume !(x:form).
                                             (A:form->bool) (x:form)
                                             ==> (v1:form->bool)
                                                 (x:form) [48];
                                  assume (v2:form->bool) (p:form) [49];
                                  assume (C:(form->bool)->bool)
                                         (v2:form->bool) [50];
                                  assume !(x:form).
                                             (W:form->bool) (x:form)
                                             ==> (v1:form->bool)
                                                 (x:form) [51];
                                  assume (C:(form->bool)->bool)
                                         (v1:form->bool) [52];
                                  assume !(x:form).
                                             (W:form->bool) (x:form)
                                             ==> (UNIONS:((form->bool)->bool)->form->bool)
                                                 (C:(form->bool)->bool)
                                                 (x:form) [53];
                                  assume !(x:form).
                                             (A:form->bool) (x:form)
                                             ==> (UNIONS:((form->bool)->bool)->form->bool)
                                                 (C:(form->bool)->bool)
                                                 (x:form) [54];
                                  assume (C:(form->bool)->bool)
                                         (u:form->bool) [55];
                                  assume ~((C:(form->bool)->bool) = {}) [56];
                                  assume (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                                         (\(B:form->bool) (C:form->bool).
                                              (!(x:form).
                                                   (A:form->bool)
                                                   (x:form)
                                                   ==> (B:form->bool)
                                                       (x:form)) /\
                                              (!(x:form).
                                                   (B:form->bool)
                                                   (x:form)
                                                   ==> (C:form->bool)
                                                       (x:form)) /\
                                              (finsat:(form->bool)->bool)
                                              (C:form->bool)) =
                                         (\(B:form->bool).
                                              (!(x:form).
                                                   (A:form->bool)
                                                   (x:form)
                                                   ==> (B:form->bool)
                                                       (x:form)) /\
                                              (finsat:(form->bool)->bool)
                                              (B:form->bool)) [57];
                                  assume (poset:((form->bool)->(form->bool)->bool)->bool)
                                         (\(B:form->bool) (C:form->bool).
                                              (!(x:form).
                                                   (A:form->bool)
                                                   (x:form)
                                                   ==> (B:form->bool)
                                                       (x:form)) /\
                                              (!(x:form).
                                                   (B:form->bool)
                                                   (x:form)
                                                   ==> (C:form->bool)
                                                       (x:form)) /\
                                              (finsat:(form->bool)->bool)
                                              (C:form->bool)) [58];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,58,57,56,55,54,53,52,51,50,49,48,47,46;
                                !(x:form).
                                    (W:form->bool) (x:form) \/
                                    (x:form) = (p:form)
                                    ==> (v2:form->bool) (x:form) [59]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN])),2,6,10,18,21,25,34,37,36,40,39,44,43,42,45;
                                (C:(form->bool)->bool) (v2:form->bool) /\
                                (!(x:form).
                                     (W:form->bool) (x:form) \/
                                     (x:form) = (p:form)
                                     ==> (v2:form->bool) (x:form)) [60]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,18,21,25,34,37,36,40,39,44,43,42,59;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v2:form->bool")),2,6,10,18,21,25,34,37,36,40,39,44,43,42,60;
                              (finsat:(form->bool)->bool)
                              (v1:form->bool)
                              ==> (v2:form->bool) SUBSET
                                  (v1:form->bool)
                              ==> (A:form->bool) SUBSET (v2:form->bool)
                              ==> (?(U:form->bool).
                                       (C:(form->bool)->bool)
                                       (U:form->bool) /\
                                       (!(x:form).
                                            (W:form->bool) (x:form) \/
                                            (x:form) = (p:form)
                                            ==> (U:form->bool) (x:form))) [61]
                              proof
                                assume (finsat:(form->bool)->bool)
                                       (v1:form->bool) [62];
                                assume (v2:form->bool) SUBSET
                                       (v1:form->bool) [63];
                                assume (A:form->bool) SUBSET
                                       (v2:form->bool) [64];
                                (finsat:(form->bool)->bool)
                                (v1:form->bool)
                                ==> (!(x:form).
                                         (v2:form->bool) (x:form)
                                         ==> (v1:form->bool) (x:form))
                                ==> (!(x:form).
                                         (A:form->bool) (x:form)
                                         ==> (v2:form->bool) (x:form))
                                ==> (v2:form->bool) (p:form)
                                ==> (C:(form->bool)->bool)
                                    (v2:form->bool)
                                ==> (!(x:form).
                                         (W:form->bool) (x:form)
                                         ==> (v1:form->bool) (x:form))
                                ==> (C:(form->bool)->bool)
                                    (v1:form->bool)
                                ==> (!(x:form).
                                         (W:form->bool) (x:form)
                                         ==> (UNIONS:((form->bool)->bool)->form->bool)
                                             (C:(form->bool)->bool)
                                             (x:form))
                                ==> (!(x:form).
                                         (A:form->bool) (x:form)
                                         ==> (UNIONS:((form->bool)->bool)->form->bool)
                                             (C:(form->bool)->bool)
                                             (x:form))
                                ==> (C:(form->bool)->bool)
                                    (u:form->bool)
                                ==> ~((C:(form->bool)->bool) = {})
                                ==> (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                                    (\(B:form->bool) (C:form->bool).
                                         (!(x:form).
                                              (A:form->bool) (x:form)
                                              ==> (B:form->bool)
                                                  (x:form)) /\
                                         (!(x:form).
                                              (B:form->bool) (x:form)
                                              ==> (C:form->bool)
                                                  (x:form)) /\
                                         (finsat:(form->bool)->bool)
                                         (C:form->bool)) =
                                    (\(B:form->bool).
                                         (!(x:form).
                                              (A:form->bool) (x:form)
                                              ==> (B:form->bool)
                                                  (x:form)) /\
                                         (finsat:(form->bool)->bool)
                                         (B:form->bool))
                                ==> (poset:((form->bool)->(form->bool)->bool)->bool)
                                    (\(B:form->bool) (C:form->bool).
                                         (!(x:form).
                                              (A:form->bool) (x:form)
                                              ==> (B:form->bool)
                                                  (x:form)) /\
                                         (!(x:form).
                                              (B:form->bool) (x:form)
                                              ==> (C:form->bool)
                                                  (x:form)) /\
                                         (finsat:(form->bool)->bool)
                                         (C:form->bool))
                                ==> (!(x:form).
                                         (W:form->bool) (x:form) \/
                                         (x:form) = (p:form)
                                         ==> (v1:form->bool) (x:form)) [65]
                                proof
                                  assume (finsat:(form->bool)->bool)
                                         (v1:form->bool) [66];
                                  assume !(x:form).
                                             (v2:form->bool) (x:form)
                                             ==> (v1:form->bool)
                                                 (x:form) [67];
                                  assume !(x:form).
                                             (A:form->bool) (x:form)
                                             ==> (v2:form->bool)
                                                 (x:form) [68];
                                  assume (v2:form->bool) (p:form) [69];
                                  assume (C:(form->bool)->bool)
                                         (v2:form->bool) [70];
                                  assume !(x:form).
                                             (W:form->bool) (x:form)
                                             ==> (v1:form->bool)
                                                 (x:form) [71];
                                  assume (C:(form->bool)->bool)
                                         (v1:form->bool) [72];
                                  assume !(x:form).
                                             (W:form->bool) (x:form)
                                             ==> (UNIONS:((form->bool)->bool)->form->bool)
                                                 (C:(form->bool)->bool)
                                                 (x:form) [73];
                                  assume !(x:form).
                                             (A:form->bool) (x:form)
                                             ==> (UNIONS:((form->bool)->bool)->form->bool)
                                                 (C:(form->bool)->bool)
                                                 (x:form) [74];
                                  assume (C:(form->bool)->bool)
                                         (u:form->bool) [75];
                                  assume ~((C:(form->bool)->bool) = {}) [76];
                                  assume (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                                         (\(B:form->bool) (C:form->bool).
                                              (!(x:form).
                                                   (A:form->bool)
                                                   (x:form)
                                                   ==> (B:form->bool)
                                                       (x:form)) /\
                                              (!(x:form).
                                                   (B:form->bool)
                                                   (x:form)
                                                   ==> (C:form->bool)
                                                       (x:form)) /\
                                              (finsat:(form->bool)->bool)
                                              (C:form->bool)) =
                                         (\(B:form->bool).
                                              (!(x:form).
                                                   (A:form->bool)
                                                   (x:form)
                                                   ==> (B:form->bool)
                                                       (x:form)) /\
                                              (finsat:(form->bool)->bool)
                                              (B:form->bool)) [77];
                                  assume (poset:((form->bool)->(form->bool)->bool)->bool)
                                         (\(B:form->bool) (C:form->bool).
                                              (!(x:form).
                                                   (A:form->bool)
                                                   (x:form)
                                                   ==> (B:form->bool)
                                                       (x:form)) /\
                                              (!(x:form).
                                                   (B:form->bool)
                                                   (x:form)
                                                   ==> (C:form->bool)
                                                       (x:form)) /\
                                              (finsat:(form->bool)->bool)
                                              (C:form->bool)) [78];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,78,77,76,75,74,73,72,71,70,69,68,67,66;
                                !(x:form).
                                    (W:form->bool) (x:form) \/
                                    (x:form) = (p:form)
                                    ==> (v1:form->bool) (x:form) [79]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN])),2,6,10,18,21,25,34,37,36,40,39,64,63,62,65;
                                (C:(form->bool)->bool) (v1:form->bool) /\
                                (!(x:form).
                                     (W:form->bool) (x:form) \/
                                     (x:form) = (p:form)
                                     ==> (v1:form->bool) (x:form)) [80]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,18,21,25,34,37,36,40,39,64,63,62,79;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "v1:form->bool")),2,6,10,18,21,25,34,37,36,40,39,64,63,62,80;
                              (A:form->bool) SUBSET (v1:form->bool) /\
                              (v1:form->bool) SUBSET (v2:form->bool) /\
                              (finsat:(form->bool)->bool)
                              (v2:form->bool) \/
                              (A:form->bool) SUBSET (v2:form->bool) /\
                              (v2:form->bool) SUBSET (v1:form->bool) /\
                              (finsat:(form->bool)->bool)
                              (v1:form->bool)
                              ==> (?(U:form->bool).
                                       (C:(form->bool)->bool)
                                       (U:form->bool) /\
                                       (!(x:form).
                                            (W:form->bool) (x:form) \/
                                            (x:form) = (p:form)
                                            ==> (U:form->bool) (x:form))) [81]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),2,6,10,18,21,25,34,37,36,40,39,41,61;
                              ((C:(form->bool)->bool) (v1:form->bool) /\
                               (C:(form->bool)->bool) (v2:form->bool)
                               ==> (A:form->bool) SUBSET
                                   (v1:form->bool) /\
                                   (v1:form->bool) SUBSET
                                   (v2:form->bool) /\
                                   (finsat:(form->bool)->bool)
                                   (v2:form->bool) \/
                                   (A:form->bool) SUBSET
                                   (v2:form->bool) /\
                                   (v2:form->bool) SUBSET
                                   (v1:form->bool) /\
                                   (finsat:(form->bool)->bool)
                                   (v1:form->bool))
                              ==> (?(U:form->bool).
                                       (C:(form->bool)->bool)
                                       (U:form->bool) /\
                                       (!(x:form).
                                            (W:form->bool) (x:form) \/
                                            (x:form) = (p:form)
                                            ==> (U:form->bool) (x:form))) [82]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,18,21,25,34,37,36,40,39,81;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "v1:form->bool"; parse_term "v2:form->bool"]))),2,6,10,13,18,21,25,34,37,36,40,39,82;
                            (?(u:form->bool).
                                 (C:(form->bool)->bool) (u:form->bool) /\
                                 (u:form->bool) (p:form))
                            ==> (?(U:form->bool).
                                     (C:(form->bool)->bool)
                                     (U:form->bool) /\
                                     (!(x:form).
                                          (W:form->bool) (x:form) \/
                                          (x:form) = (p:form)
                                          ==> (U:form->bool) (x:form))) [83]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v2:form->bool") STRIP_ASSUME_TAC)),2,6,10,13,18,21,25,34,37,36,38;
                            (?(u:form->bool).
                                 (u:form->bool) IN
                                 (C:(form->bool)->bool) /\
                                 (p:form) IN (u:form->bool))
                            ==> (?(U:form->bool).
                                     (C:(form->bool)->bool)
                                     (U:form->bool) /\
                                     (!(x:form).
                                          (W:form->bool) (x:form) \/
                                          (x:form) = (p:form)
                                          ==> (U:form->bool) (x:form))) [84]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),2,6,10,13,18,21,25,34,37,36,83;
                            ((p:form) = (p:form) \/
                             (p:form) IN (W:form->bool)
                             ==> (?(u:form->bool).
                                      (u:form->bool) IN
                                      (C:(form->bool)->bool) /\
                                      (p:form) IN (u:form->bool)))
                            ==> (?(U:form->bool).
                                     (C:(form->bool)->bool)
                                     (U:form->bool) /\
                                     (!(x:form).
                                          (W:form->bool) (x:form) \/
                                          (x:form) = (p:form)
                                          ==> (U:form->bool) (x:form))) [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),2,6,10,13,18,21,25,34,37,36,84;
                            (!(x:form).
                                 (x:form) = (p:form) \/
                                 (x:form) IN (W:form->bool)
                                 ==> (?(u:form->bool).
                                          (u:form->bool) IN
                                          (C:(form->bool)->bool) /\
                                          (x:form) IN (u:form->bool)))
                            ==> (?(U:form->bool).
                                     (C:(form->bool)->bool)
                                     (U:form->bool) /\
                                     (!(x:form).
                                          (W:form->bool) (x:form) \/
                                          (x:form) = (p:form)
                                          ==> (U:form->bool) (x:form))) [86]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p:form")))),2,6,10,13,18,21,25,34,37,36,85;
                            (p:form) INSERT (W:form->bool) SUBSET
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (C:(form->bool)->bool)
                            ==> (?(U:form->bool).
                                     (C:(form->bool)->bool)
                                     (U:form->bool) /\
                                     (!(x:form).
                                          (W:form->bool) (x:form) \/
                                          (x:form) = (p:form)
                                          ==> (U:form->bool) (x:form))) [87]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; SUBSET; UNIONS; IN_ELIM_THM]),2,6,10,13,18,21,25,34,37,36,86;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form INSERT W SUBSET UNIONS C")),2,6,10,13,18,21,25,31,34,37,36,87;
                          (?(U:form->bool).
                               (C:(form->bool)->bool) (U:form->bool) /\
                               (!(x:form).
                                    (W:form->bool) (x:form)
                                    ==> (U:form->bool) (x:form)))
                          ==> (?(U:form->bool).
                                   (C:(form->bool)->bool)
                                   (U:form->bool) /\
                                   (!(x:form).
                                        (W:form->bool) (x:form) \/
                                        (x:form) = (p:form)
                                        ==> (U:form->bool) (x:form))) [88]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v1:form->bool") STRIP_ASSUME_TAC)),2,6,10,13,18,21,25,31,34,35;
                          (?(U:form->bool).
                               (U:form->bool) IN (C:(form->bool)->bool) /\
                               (W:form->bool) SUBSET (U:form->bool))
                          ==> (?(U:form->bool).
                                   (U:form->bool) IN
                                   (C:(form->bool)->bool) /\
                                   (p:form) INSERT (W:form->bool) SUBSET
                                   (U:form->bool)) [89]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN; SUBSET; INSERT; IN_ELIM_THM]),2,6,10,13,18,21,25,31,34,88;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,31,34,89;
                        ((W:form->bool) SUBSET
                         (UNIONS:((form->bool)->bool)->form->bool)
                         (C:(form->bool)->bool)
                         ==> (?(U:form->bool).
                                  (U:form->bool) IN
                                  (C:(form->bool)->bool) /\
                                  (W:form->bool) SUBSET (U:form->bool)))
                        ==> (?(U:form->bool).
                                 (U:form->bool) IN
                                 (C:(form->bool)->bool) /\
                                 (p:form) INSERT (W:form->bool) SUBSET
                                 (U:form->bool)) [90]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "W:form->bool SUBSET (UNIONS C)") ASSUME_TAC),2,6,10,13,18,21,25,31,32,33;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,31,90;
                      ~((p:form) INSERT (W:form->bool) SUBSET
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (C:(form->bool)->bool))
                      ==> ((W:form->bool) SUBSET
                           (UNIONS:((form->bool)->bool)->form->bool)
                           (C:(form->bool)->bool)
                           ==> (?(U:form->bool).
                                    (U:form->bool) IN
                                    (C:(form->bool)->bool) /\
                                    (W:form->bool) SUBSET
                                    (U:form->bool)))
                      ==> (p:form) INSERT (W:form->bool) SUBSET
                          (UNIONS:((form->bool)->bool)->form->bool)
                          (C:(form->bool)->bool)
                      ==> (?(U:form->bool).
                               (U:form->bool) IN (C:(form->bool)->bool) /\
                               (p:form) INSERT (W:form->bool) SUBSET
                               (U:form->bool)) [91]
                      proof
                        assume ~((p:form) INSERT (W:form->bool) SUBSET
                                 (UNIONS:((form->bool)->bool)->form->bool)
                                 (C:(form->bool)->bool)) [92];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,92;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(p:form INSERT W) SUBSET (UNIONS C)")),2,6,10,13,18,21,25,30,91;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "W:form->bool")),2,6,10,13,18,21,25,29;
                  !(x:form) (s:form->bool).
                      ((s:form->bool) SUBSET
                       (UNIONS:((form->bool)->bool)->form->bool)
                       (C:(form->bool)->bool)
                       ==> (?(U:form->bool).
                                (U:form->bool) IN
                                (C:(form->bool)->bool) /\
                                (s:form->bool) SUBSET (U:form->bool)))
                      ==> (x:form) INSERT (s:form->bool) SUBSET
                          (UNIONS:((form->bool)->bool)->form->bool)
                          (C:(form->bool)->bool)
                      ==> (?(U:form->bool).
                               (U:form->bool) IN (C:(form->bool)->bool) /\
                               (x:form) INSERT (s:form->bool) SUBSET
                               (U:form->bool)) [93]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:form")),2,6,10,13,18,21,25,28;
                  ({} SUBSET
                   (UNIONS:((form->bool)->bool)->form->bool)
                   (C:(form->bool)->bool)
                   ==> (?(U:form->bool).
                            (U:form->bool) IN (C:(form->bool)->bool) /\
                            {} SUBSET (U:form->bool))) /\
                  (!(x:form) (s:form->bool).
                       ((s:form->bool) SUBSET
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (C:(form->bool)->bool)
                        ==> (?(U:form->bool).
                                 (U:form->bool) IN
                                 (C:(form->bool)->bool) /\
                                 (s:form->bool) SUBSET (U:form->bool)))
                       ==> (x:form) INSERT (s:form->bool) SUBSET
                           (UNIONS:((form->bool)->bool)->form->bool)
                           (C:(form->bool)->bool)
                       ==> (?(U:form->bool).
                                (U:form->bool) IN
                                (C:(form->bool)->bool) /\
                                (x:form) INSERT (s:form->bool) SUBSET
                                (U:form->bool))) [94]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,6,10,13,18,21,25,27,93;
                  !(B:form->bool).
                      (FINITE:(form->bool)->bool) (B:form->bool)
                      ==> (B:form->bool) SUBSET
                          (UNIONS:((form->bool)->bool)->form->bool)
                          (C:(form->bool)->bool)
                      ==> (?(U:form->bool).
                               (U:form->bool) IN (C:(form->bool)->bool) /\
                               (B:form->bool) SUBSET (U:form->bool)) [95]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT),2,6,10,13,18,21,25,94;
                  (!(B:form->bool).
                       (FINITE:(form->bool)->bool) (B:form->bool)
                       ==> (B:form->bool) SUBSET
                           (UNIONS:((form->bool)->bool)->form->bool)
                           (C:(form->bool)->bool)
                       ==> (?(U:form->bool).
                                (U:form->bool) IN
                                (C:(form->bool)->bool) /\
                                (B:form->bool) SUBSET (U:form->bool)))
                  ==> (finsat:(form->bool)->bool)
                      ((UNIONS:((form->bool)->bool)->form->bool)
                      (C:(form->bool)->bool)) /\
                      (!(x:form->bool).
                           (C:(form->bool)->bool) (x:form->bool)
                           ==> (A:form->bool) SUBSET (x:form->bool) /\
                               (x:form->bool) SUBSET
                               (UNIONS:((form->bool)->bool)->form->bool)
                               (C:(form->bool)->bool) /\
                               (finsat:(form->bool)->bool)
                               ((UNIONS:((form->bool)->bool)->form->bool)
                               (C:(form->bool)->bool))) [96]
                  proof
                    assume !(B:form->bool).
                               (FINITE:(form->bool)->bool)
                               (B:form->bool)
                               ==> (B:form->bool) SUBSET
                                   (UNIONS:((form->bool)->bool)->form->bool)
                                   (C:(form->bool)->bool)
                               ==> (?(U:form->bool).
                                        (U:form->bool) IN
                                        (C:(form->bool)->bool) /\
                                        (B:form->bool) SUBSET
                                        (U:form->bool)) [97];
                    !(B:form->bool).
                        (B:form->bool) SUBSET
                        (UNIONS:((form->bool)->bool)->form->bool)
                        (C:(form->bool)->bool) /\
                        (FINITE:(form->bool)->bool) (B:form->bool)
                        ==> (psatisfiable:(form->bool)->bool)
                            (B:form->bool) [98]
                    proof
                      let B be form->bool;
                      (FINITE:(form->bool)->bool) (B:form->bool)
                      ==> (B:form->bool) SUBSET
                          (UNIONS:((form->bool)->bool)->form->bool)
                          (C:(form->bool)->bool)
                      ==> (psatisfiable:(form->bool)->bool)
                          (B:form->bool) [99]
                      proof
                        assume (FINITE:(form->bool)->bool)
                               (B:form->bool) [100];
                        assume (B:form->bool) SUBSET
                               (UNIONS:((form->bool)->bool)->form->bool)
                               (C:(form->bool)->bool) [101];
                        !(v:form->bool).
                            (B:form->bool) SUBSET (v:form->bool)
                            ==> (v:form->bool) IN
                                (C:(form->bool)->bool)
                            ==> (psatisfiable:(form->bool)->bool)
                                (B:form->bool) [102]
                        proof
                          let v be form->bool;
                          assume (B:form->bool) SUBSET (v:form->bool) [103];
                          assume (v:form->bool) IN
                                 (C:(form->bool)->bool) [104];
                          (B:form->bool) SUBSET (v:form->bool)
                          ==> (C:(form->bool)->bool) (v:form->bool)
                          ==> ((C:(form->bool)->bool) (v:form->bool) /\
                               (C:(form->bool)->bool) (v:form->bool)
                               ==> (A:form->bool) SUBSET (v:form->bool) /\
                                   (v:form->bool) SUBSET (v:form->bool) /\
                                   (finsat:(form->bool)->bool)
                                   (v:form->bool) \/
                                   (A:form->bool) SUBSET (v:form->bool) /\
                                   (v:form->bool) SUBSET (v:form->bool) /\
                                   (finsat:(form->bool)->bool)
                                   (v:form->bool))
                          ==> (psatisfiable:(form->bool)->bool)
                              (B:form->bool) [105]
                          proof
                            assume (B:form->bool) SUBSET (v:form->bool) [106];
                            assume (C:(form->bool)->bool)
                                   (v:form->bool) [107];
                            (A:form->bool) SUBSET (v:form->bool) /\
                            (v:form->bool) SUBSET (v:form->bool) /\
                            (finsat:(form->bool)->bool) (v:form->bool)
                            ==> (psatisfiable:(form->bool)->bool)
                                (B:form->bool) [108]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [finsat]),2,6,10,18,21,25,101,100,107,106;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,18,21,25,101,100,107,106,108;
                          ((C:(form->bool)->bool) (v:form->bool) /\
                           (C:(form->bool)->bool) (v:form->bool)
                           ==> (A:form->bool) SUBSET (v:form->bool) /\
                               (v:form->bool) SUBSET (v:form->bool) /\
                               (finsat:(form->bool)->bool)
                               (v:form->bool) \/
                               (A:form->bool) SUBSET (v:form->bool) /\
                               (v:form->bool) SUBSET (v:form->bool) /\
                               (finsat:(form->bool)->bool)
                               (v:form->bool))
                          ==> (psatisfiable:(form->bool)->bool)
                              (B:form->bool) [109]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),2,6,10,18,21,25,101,100,104,103,105;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "v:form->bool"; parse_term "v:form->bool"]))),2,6,10,13,18,21,25,101,100,104,103,109;
                        (?(U:form->bool).
                             (U:form->bool) IN (C:(form->bool)->bool) /\
                             (B:form->bool) SUBSET (U:form->bool))
                        ==> (psatisfiable:(form->bool)->bool)
                            (B:form->bool) [110]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:form->bool") STRIP_ASSUME_TAC)),2,6,10,13,18,21,25,101,100,102;
                        ((FINITE:(form->bool)->bool) (B:form->bool)
                         ==> (B:form->bool) SUBSET
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool)
                         ==> (?(U:form->bool).
                                  (U:form->bool) IN
                                  (C:(form->bool)->bool) /\
                                  (B:form->bool) SUBSET (U:form->bool)))
                        ==> (psatisfiable:(form->bool)->bool)
                            (B:form->bool) [111]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,101,100,110;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "B:form->bool")))),2,6,10,13,18,21,25,97,101,100,111;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,6,10,13,18,21,25,97,99;
                    (finsat:(form->bool)->bool)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (C:(form->bool)->bool)) [112]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [finsat]),2,6,10,13,18,21,25,97,98;
                    (finsat:(form->bool)->bool)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (C:(form->bool)->bool))
                    ==> (finsat:(form->bool)->bool)
                        ((UNIONS:((form->bool)->bool)->form->bool)
                        (C:(form->bool)->bool)) /\
                        (!(x:form->bool).
                             (C:(form->bool)->bool) (x:form->bool)
                             ==> (A:form->bool) SUBSET (x:form->bool) /\
                                 (x:form->bool) SUBSET
                                 (UNIONS:((form->bool)->bool)->form->bool)
                                 (C:(form->bool)->bool) /\
                                 (finsat:(form->bool)->bool)
                                 ((UNIONS:((form->bool)->bool)->form->bool)
                                 (C:(form->bool)->bool))) [113]
                    proof
                      assume (finsat:(form->bool)->bool)
                             ((UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool)) [114];
                      !(v:form->bool).
                          (C:(form->bool)->bool) (v:form->bool)
                          ==> (A:form->bool) SUBSET (v:form->bool) /\
                              (v:form->bool) SUBSET
                              (UNIONS:((form->bool)->bool)->form->bool)
                              (C:(form->bool)->bool) [115]
                      proof
                        let v be form->bool;
                        (C:(form->bool)->bool) (v:form->bool)
                        ==> (A:form->bool) SUBSET (v:form->bool) /\
                            (v:form->bool) SUBSET
                            (UNIONS:((form->bool)->bool)->form->bool)
                            (C:(form->bool)->bool) [116]
                        proof
                          assume (C:(form->bool)->bool) (v:form->bool) [117];
                          (A:form->bool) SUBSET (v:form->bool) [118]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,6,10,13,18,21,25,97,114,117;
                          !(x:form).
                              (v:form->bool) (x:form)
                              ==> (?(u:form->bool).
                                       (C:(form->bool)->bool)
                                       (u:form->bool) /\
                                       (u:form->bool) (x:form)) [119]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,6,10,13,18,21,25,97,114,117;
                          (v:form->bool) SUBSET
                          (UNIONS:((form->bool)->bool)->form->bool)
                          (C:(form->bool)->bool) [120]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; UNIONS; IN_ELIM_THM; IN]),2,6,10,13,18,21,25,97,114,117,119;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,6,10,13,18,21,25,97,114,117,118,120;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,6,10,13,18,21,25,97,114,116;
                      !(x:form->bool).
                          (C:(form->bool)->bool) (x:form->bool)
                          ==> (A:form->bool) SUBSET (x:form->bool) /\
                              (x:form->bool) SUBSET
                              (UNIONS:((form->bool)->bool)->form->bool)
                              (C:(form->bool)->bool) [121]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:form->bool")),2,6,10,13,18,21,25,97,114,115;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,97,114,121;
                    (finsat:(form->bool)->bool)
                    ((UNIONS:((form->bool)->bool)->form->bool)
                    (C:(form->bool)->bool)) /\
                    (!(x:form->bool).
                         (C:(form->bool)->bool) (x:form->bool)
                         ==> (A:form->bool) SUBSET (x:form->bool) /\
                             (x:form->bool) SUBSET
                             (UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool) /\
                             (finsat:(form->bool)->bool)
                             ((UNIONS:((form->bool)->bool)->form->bool)
                             (C:(form->bool)->bool))) [122]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "finsat (UNIONS C :form->bool)") ASSUME_TAC),2,6,10,13,18,21,25,97,112,113;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),2,6,10,13,18,21,25,97,122;
                  (finsat:(form->bool)->bool)
                  ((UNIONS:((form->bool)->bool)->form->bool)
                  (C:(form->bool)->bool)) /\
                  (!(x:form->bool).
                       (C:(form->bool)->bool) (x:form->bool)
                       ==> (A:form->bool) SUBSET (x:form->bool) /\
                           (x:form->bool) SUBSET
                           (UNIONS:((form->bool)->bool)->form->bool)
                           (C:(form->bool)->bool) /\
                           (finsat:(form->bool)->bool)
                           ((UNIONS:((form->bool)->bool)->form->bool)
                           (C:(form->bool)->bool))) [123] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!B:form->bool. FINITE B ==> B SUBSET (UNIONS C)\n                               ==> ?U. U IN C /\\ B SUBSET U")
  ASSUME_TAC),2,6,10,13,18,21,25,95,96;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,13,18,21,25,123;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "A:form->bool SUBSET (UNIONS C)") ASSUME_TAC),2,6,10,13,18,21,23,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),2,6,10,13,18,20;
            ((A:form->bool) SUBSET
             (UNIONS:((form->bool)->bool)->form->bool)
             (C:(form->bool)->bool) /\
             (finsat:(form->bool)->bool)
             ((UNIONS:((form->bool)->bool)->form->bool)
             (C:(form->bool)->bool))) /\
            (!(x:form->bool).
                 (C:(form->bool)->bool) (x:form->bool)
                 ==> (A:form->bool) SUBSET (x:form->bool) /\
                     (x:form->bool) SUBSET
                     (UNIONS:((form->bool)->bool)->form->bool)
                     (C:(form->bool)->bool) /\
                     (finsat:(form->bool)->bool)
                     ((UNIONS:((form->bool)->bool)->form->bool)
                     (C:(form->bool)->bool))) [124] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "u:form->bool") MP_TAC)
     (REWRITE_RULE [GSYM MEMBER_NOT_EMPTY]))),2,6,10,13,18,19;
            ?(y:form->bool).
                ((A:form->bool) SUBSET (y:form->bool) /\
                 (finsat:(form->bool)->bool) (y:form->bool)) /\
                (!(x:form->bool).
                     (C:(form->bool)->bool) (x:form->bool)
                     ==> (A:form->bool) SUBSET (x:form->bool) /\
                         (x:form->bool) SUBSET (y:form->bool) /\
                         (finsat:(form->bool)->bool) (y:form->bool)) [125]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "UNIONS (C:(form->bool)->bool)")),2,6,10,13,18,124;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),2,6,10,13,18,125;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "C:(form->bool)->bool = EMPTY")),2,6,10,13,14,17;
        (!(x:form->bool) (y:form->bool).
             (x:form->bool) IN (C:(form->bool)->bool) /\
             (y:form->bool) IN (C:(form->bool)->bool)
             ==> (A:form->bool) SUBSET (x:form->bool) /\
                 (x:form->bool) SUBSET (y:form->bool) /\
                 (finsat:(form->bool)->bool) (y:form->bool) \/
                 (A:form->bool) SUBSET (y:form->bool) /\
                 (y:form->bool) SUBSET (x:form->bool) /\
                 (finsat:(form->bool)->bool) (x:form->bool))
        ==> (?(y:form->bool).
                 ((A:form->bool) SUBSET (y:form->bool) /\
                  (finsat:(form->bool)->bool) (y:form->bool)) /\
                 (!(x:form->bool).
                      (C:(form->bool)->bool) (x:form->bool)
                      ==> (A:form->bool) SUBSET (x:form->bool) /\
                          (x:form->bool) SUBSET (y:form->bool) /\
                          (finsat:(form->bool)->bool) (y:form->bool))) [126]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN]),2,6,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [chain]),2,6,10,126;
      !(P:(form->bool)->bool).
          (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
          (\(B:form->bool) (C:form->bool).
               (A:form->bool) SUBSET (B:form->bool) /\
               (B:form->bool) SUBSET (C:form->bool) /\
               (finsat:(form->bool)->bool) (C:form->bool))
          (P:(form->bool)->bool)
          ==> (?(y:form->bool).
                   ((A:form->bool) SUBSET (y:form->bool) /\
                    (finsat:(form->bool)->bool) (y:form->bool)) /\
                   (!(x:form->bool).
                        (P:(form->bool)->bool) (x:form->bool)
                        ==> (A:form->bool) SUBSET (x:form->bool) /\
                            (x:form->bool) SUBSET (y:form->bool) /\
                            (finsat:(form->bool)->bool) (y:form->bool))) [127]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "C:(form->bool)->bool")),2,6,10,11;
      (?(y:form->bool).
           ((A:form->bool) SUBSET (y:form->bool) /\
            (finsat:(form->bool)->bool) (y:form->bool)) /\
           (!(x:form->bool).
                (A:form->bool) SUBSET (y:form->bool) /\
                (y:form->bool) SUBSET (x:form->bool) /\
                (finsat:(form->bool)->bool) (x:form->bool)
                ==> (y:form->bool) = (x:form->bool)))
      ==> (?(B:form->bool).
               (A:form->bool) SUBSET (B:form->bool) /\
               (finsat:(form->bool)->bool) (B:form->bool) /\
               (!(C:form->bool).
                    (B:form->bool) SUBSET (C:form->bool) /\
                    (finsat:(form->bool)->bool) (C:form->bool)
                    ==> (C:form->bool) = (B:form->bool))) [128]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [SUBSET_TRANS]),2,6,10;
      ((!(P:(form->bool)->bool).
            (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
            (\(B:form->bool) (C:form->bool).
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (B:form->bool) SUBSET (C:form->bool) /\
                 (finsat:(form->bool)->bool) (C:form->bool))
            (P:(form->bool)->bool)
            ==> (?(y:form->bool).
                     ((A:form->bool) SUBSET (y:form->bool) /\
                      (finsat:(form->bool)->bool) (y:form->bool)) /\
                     (!(x:form->bool).
                          (P:(form->bool)->bool) (x:form->bool)
                          ==> (A:form->bool) SUBSET (x:form->bool) /\
                              (x:form->bool) SUBSET (y:form->bool) /\
                              (finsat:(form->bool)->bool)
                              (y:form->bool))))
       ==> (?(y:form->bool).
                ((A:form->bool) SUBSET (y:form->bool) /\
                 (finsat:(form->bool)->bool) (y:form->bool)) /\
                (!(x:form->bool).
                     (A:form->bool) SUBSET (y:form->bool) /\
                     (y:form->bool) SUBSET (x:form->bool) /\
                     (finsat:(form->bool)->bool) (x:form->bool)
                     ==> (y:form->bool) = (x:form->bool))))
      ==> (?(B:form->bool).
               (A:form->bool) SUBSET (B:form->bool) /\
               (finsat:(form->bool)->bool) (B:form->bool) /\
               (!(C:form->bool).
                    (B:form->bool) SUBSET (C:form->bool) /\
                    (finsat:(form->bool)->bool) (C:form->bool)
                    ==> (C:form->bool) = (B:form->bool))) [129] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),2,6,10,127,128;
      ((!(P:(form->bool)->bool).
            (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
            (\(B:form->bool) (C:form->bool).
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (B:form->bool) SUBSET (C:form->bool) /\
                 (finsat:(form->bool)->bool) (C:form->bool))
            (P:(form->bool)->bool)
            ==> (?(y:form->bool).
                     (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                     (\(B:form->bool) 
                          (C:form->bool).
                          (A:form->bool) SUBSET (B:form->bool) /\
                          (B:form->bool) SUBSET (C:form->bool) /\
                          (finsat:(form->bool)->bool) (C:form->bool))
                     (y:form->bool) /\
                     (!(x:form->bool).
                          (P:(form->bool)->bool) (x:form->bool)
                          ==> (A:form->bool) SUBSET (x:form->bool) /\
                              (x:form->bool) SUBSET (y:form->bool) /\
                              (finsat:(form->bool)->bool)
                              (y:form->bool))))
       ==> (?(y:form->bool).
                (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                (\(B:form->bool) (C:form->bool).
                     (A:form->bool) SUBSET (B:form->bool) /\
                     (B:form->bool) SUBSET (C:form->bool) /\
                     (finsat:(form->bool)->bool) (C:form->bool))
                (y:form->bool) /\
                (!(x:form->bool).
                     (A:form->bool) SUBSET (y:form->bool) /\
                     (y:form->bool) SUBSET (x:form->bool) /\
                     (finsat:(form->bool)->bool) (x:form->bool)
                     ==> (y:form->bool) = (x:form->bool))))
      ==> (?(B:form->bool).
               (A:form->bool) SUBSET (B:form->bool) /\
               (finsat:(form->bool)->bool) (B:form->bool) /\
               (!(C:form->bool).
                    (B:form->bool) SUBSET (C:form->bool) /\
                    (finsat:(form->bool)->bool) (C:form->bool)
                    ==> (C:form->bool) = (B:form->bool))) [130]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,10,129;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),2,6,10,130;
    ((!(P:(form->bool)->bool).
          (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
          (\(B:form->bool) (C:form->bool).
               (A:form->bool) SUBSET (B:form->bool) /\
               (B:form->bool) SUBSET (C:form->bool) /\
               (finsat:(form->bool)->bool) (C:form->bool))
          (P:(form->bool)->bool)
          ==> (?(y:form->bool).
                   (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                   (\(B:form->bool) 
                        (C:form->bool).
                        (A:form->bool) SUBSET (B:form->bool) /\
                        (B:form->bool) SUBSET (C:form->bool) /\
                        (finsat:(form->bool)->bool) (C:form->bool))
                   (y:form->bool) /\
                   (!(x:form->bool).
                        (P:(form->bool)->bool) (x:form->bool)
                        ==> (A:form->bool) SUBSET (x:form->bool) /\
                            (x:form->bool) SUBSET (y:form->bool) /\
                            (finsat:(form->bool)->bool) (y:form->bool))))
     ==> (?(y:form->bool).
              (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
              (\(B:form->bool) (C:form->bool).
                   (A:form->bool) SUBSET (B:form->bool) /\
                   (B:form->bool) SUBSET (C:form->bool) /\
                   (finsat:(form->bool)->bool) (C:form->bool))
              (y:form->bool) /\
              (!(x:form->bool).
                   (A:form->bool) SUBSET (y:form->bool) /\
                   (y:form->bool) SUBSET (x:form->bool) /\
                   (finsat:(form->bool)->bool) (x:form->bool)
                   ==> (y:form->bool) = (x:form->bool))))
    ==> (?(B:form->bool).
             (A:form->bool) SUBSET (B:form->bool) /\
             (finsat:(form->bool)->bool) (B:form->bool) /\
             (!(C:form->bool).
                  (B:form->bool) SUBSET (C:form->bool) /\
                  (finsat:(form->bool)->bool) (C:form->bool)
                  ==> (C:form->bool) = (B:form->bool))) [131] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "fld(\\B C. A SUBSET B /\\ B SUBSET C /\\ finsat(C)) =\n                 \\B. A SUBSET B /\\ finsat(B)")
  ASSUME_TAC),2,6,8,9;
    ((poset:((form->bool)->(form->bool)->bool)->bool)
     (\(B:form->bool) (C:form->bool).
          (A:form->bool) SUBSET (B:form->bool) /\
          (B:form->bool) SUBSET (C:form->bool) /\
          (finsat:(form->bool)->bool) (C:form->bool)) /\
     (!(P:(form->bool)->bool).
          (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
          (\(B:form->bool) (C:form->bool).
               (A:form->bool) SUBSET (B:form->bool) /\
               (B:form->bool) SUBSET (C:form->bool) /\
               (finsat:(form->bool)->bool) (C:form->bool))
          (P:(form->bool)->bool)
          ==> (?(y:form->bool).
                   (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                   (\(B:form->bool) 
                        (C:form->bool).
                        (A:form->bool) SUBSET (B:form->bool) /\
                        (B:form->bool) SUBSET (C:form->bool) /\
                        (finsat:(form->bool)->bool) (C:form->bool))
                   (y:form->bool) /\
                   (!(x:form->bool).
                        (P:(form->bool)->bool) (x:form->bool)
                        ==> (A:form->bool) SUBSET (x:form->bool) /\
                            (x:form->bool) SUBSET (y:form->bool) /\
                            (finsat:(form->bool)->bool) (y:form->bool))))
     ==> (?(y:form->bool).
              (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
              (\(B:form->bool) (C:form->bool).
                   (A:form->bool) SUBSET (B:form->bool) /\
                   (B:form->bool) SUBSET (C:form->bool) /\
                   (finsat:(form->bool)->bool) (C:form->bool))
              (y:form->bool) /\
              (!(x:form->bool).
                   (A:form->bool) SUBSET (y:form->bool) /\
                   (y:form->bool) SUBSET (x:form->bool) /\
                   (finsat:(form->bool)->bool) (x:form->bool)
                   ==> (y:form->bool) = (x:form->bool))))
    ==> (?(B:form->bool).
             (A:form->bool) SUBSET (B:form->bool) /\
             (finsat:(form->bool)->bool) (B:form->bool) /\
             (!(C:form->bool).
                  (B:form->bool) SUBSET (C:form->bool) /\
                  (finsat:(form->bool)->bool) (C:form->bool)
                  ==> (C:form->bool) = (B:form->bool))) [132]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,6,131;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),2,6,132;
  ((poset:((form->bool)->(form->bool)->bool)->bool)
   (\(B:form->bool) (C:form->bool).
        (A:form->bool) SUBSET (B:form->bool) /\
        (B:form->bool) SUBSET (C:form->bool) /\
        (finsat:(form->bool)->bool) (C:form->bool)) /\
   (!(P:(form->bool)->bool).
        (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
        (\(B:form->bool) (C:form->bool).
             (A:form->bool) SUBSET (B:form->bool) /\
             (B:form->bool) SUBSET (C:form->bool) /\
             (finsat:(form->bool)->bool) (C:form->bool))
        (P:(form->bool)->bool)
        ==> (?(y:form->bool).
                 (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                 (\(B:form->bool) 
                      (C:form->bool).
                      (A:form->bool) SUBSET (B:form->bool) /\
                      (B:form->bool) SUBSET (C:form->bool) /\
                      (finsat:(form->bool)->bool) (C:form->bool))
                 (y:form->bool) /\
                 (!(x:form->bool).
                      (P:(form->bool)->bool) (x:form->bool)
                      ==> (A:form->bool) SUBSET (x:form->bool) /\
                          (x:form->bool) SUBSET (y:form->bool) /\
                          (finsat:(form->bool)->bool) (y:form->bool))))
   ==> (?(y:form->bool).
            (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
            (\(B:form->bool) (C:form->bool).
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (B:form->bool) SUBSET (C:form->bool) /\
                 (finsat:(form->bool)->bool) (C:form->bool))
            (y:form->bool) /\
            (!(x:form->bool).
                 (A:form->bool) SUBSET (y:form->bool) /\
                 (y:form->bool) SUBSET (x:form->bool) /\
                 (finsat:(form->bool)->bool) (x:form->bool)
                 ==> (y:form->bool) = (x:form->bool))))
  ==> (?(B:form->bool).
           (A:form->bool) SUBSET (B:form->bool) /\
           (finsat:(form->bool)->bool) (B:form->bool) /\
           (!(C:form->bool).
                (B:form->bool) SUBSET (C:form->bool) /\
                (finsat:(form->bool)->bool) (C:form->bool)
                ==> (C:form->bool) = (B:form->bool))) [133] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "poset (\\B C. A SUBSET B /\\ B SUBSET C /\\ finsat(C))")
  ASSUME_TAC),2,4,5;
  ((poset:((form->bool)->(form->bool)->bool)->bool)
   (\(B:form->bool) (C:form->bool).
        (A:form->bool) SUBSET (B:form->bool) /\
        (B:form->bool) SUBSET (C:form->bool) /\
        (finsat:(form->bool)->bool) (C:form->bool)) /\
   (!(P:(form->bool)->bool).
        (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
        (\(B:form->bool) (C:form->bool).
             (A:form->bool) SUBSET (B:form->bool) /\
             (B:form->bool) SUBSET (C:form->bool) /\
             (finsat:(form->bool)->bool) (C:form->bool))
        (P:(form->bool)->bool)
        ==> (?(y:form->bool).
                 (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                 (\(B:form->bool) 
                      (C:form->bool).
                      (A:form->bool) SUBSET (B:form->bool) /\
                      (B:form->bool) SUBSET (C:form->bool) /\
                      (finsat:(form->bool)->bool) (C:form->bool))
                 (y:form->bool) /\
                 (!(x:form->bool).
                      (P:(form->bool)->bool) (x:form->bool)
                      ==> (\(C:form->bool).
                               (A:form->bool) SUBSET (x:form->bool) /\
                               (x:form->bool) SUBSET (C:form->bool) /\
                               (finsat:(form->bool)->bool)
                               (C:form->bool))
                          (y:form->bool))))
   ==> (?(y:form->bool).
            (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
            (\(B:form->bool) (C:form->bool).
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (B:form->bool) SUBSET (C:form->bool) /\
                 (finsat:(form->bool)->bool) (C:form->bool))
            (y:form->bool) /\
            (!(x:form->bool).
                 (\(C:form->bool).
                      (A:form->bool) SUBSET (y:form->bool) /\
                      (y:form->bool) SUBSET (C:form->bool) /\
                      (finsat:(form->bool)->bool) (C:form->bool))
                 (x:form->bool)
                 ==> (y:form->bool) = (x:form->bool))))
  ==> (?(B:form->bool).
           (A:form->bool) SUBSET (B:form->bool) /\
           (finsat:(form->bool)->bool) (B:form->bool) /\
           (!(C:form->bool).
                (B:form->bool) SUBSET (C:form->bool) /\
                (finsat:(form->bool)->bool) (C:form->bool)
                ==> (C:form->bool) = (B:form->bool))) [134]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),2,133;
  ((poset:((form->bool)->(form->bool)->bool)->bool)
   (\(B:form->bool) (C:form->bool).
        (A:form->bool) SUBSET (B:form->bool) /\
        (B:form->bool) SUBSET (C:form->bool) /\
        (finsat:(form->bool)->bool) (C:form->bool)) /\
   (!(P:(form->bool)->bool).
        (chain:((form->bool)->(form->bool)->bool)->((form->bool)->bool)->bool)
        (\(B:form->bool) (C:form->bool).
             (A:form->bool) SUBSET (B:form->bool) /\
             (B:form->bool) SUBSET (C:form->bool) /\
             (finsat:(form->bool)->bool) (C:form->bool))
        (P:(form->bool)->bool)
        ==> (?(y:form->bool).
                 (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
                 (\(B:form->bool) 
                      (C:form->bool).
                      (A:form->bool) SUBSET (B:form->bool) /\
                      (B:form->bool) SUBSET (C:form->bool) /\
                      (finsat:(form->bool)->bool) (C:form->bool))
                 (y:form->bool) /\
                 (!(x:form->bool).
                      (P:(form->bool)->bool) (x:form->bool)
                      ==> (\(B:form->bool) 
                               (C:form->bool).
                               (A:form->bool) SUBSET (B:form->bool) /\
                               (B:form->bool) SUBSET (C:form->bool) /\
                               (finsat:(form->bool)->bool)
                               (C:form->bool))
                          (x:form->bool)
                          (y:form->bool))))
   ==> (?(y:form->bool).
            (fld:((form->bool)->(form->bool)->bool)->(form->bool)->bool)
            (\(B:form->bool) (C:form->bool).
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (B:form->bool) SUBSET (C:form->bool) /\
                 (finsat:(form->bool)->bool) (C:form->bool))
            (y:form->bool) /\
            (!(x:form->bool).
                 (\(B:form->bool) 
                      (C:form->bool).
                      (A:form->bool) SUBSET (B:form->bool) /\
                      (B:form->bool) SUBSET (C:form->bool) /\
                      (finsat:(form->bool)->bool) (C:form->bool))
                 (y:form->bool)
                 (x:form->bool)
                 ==> (y:form->bool) = (x:form->bool))))
  ==> (?(B:form->bool).
           (A:form->bool) SUBSET (B:form->bool) /\
           (finsat:(form->bool)->bool) (B:form->bool) /\
           (!(C:form->bool).
                (B:form->bool) SUBSET (C:form->bool) /\
                (finsat:(form->bool)->bool) (C:form->bool)
                ==> (C:form->bool) = (B:form->bool))) [135]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (PBETA_TAC)),2,134;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPEC (parse_term "\\B C. A SUBSET B /\\ B SUBSET C /\\ finsat(C)") ZL)),2,135;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Compactness.                                                              *)
(* ------------------------------------------------------------------------- *)

let FINSAT_EXTEND = Miz3_inline.prove
 (`finsat(B) ==> finsat(p INSERT B) \/ finsat(Not p INSERT B)`,
  ("@binding:Logic/fol_prop.ml:134:4:FINSAT_EXTEND:0", {miz|parameter p be form;
parameter B be form->bool;
(finsat:(form->bool)->bool) (B:form->bool)
==> (finsat:(form->bool)->bool) ((p:form) INSERT (B:form->bool)) \/
    (finsat:(form->bool)->bool)
    ((Not:form->form) (p:form) INSERT (B:form->bool)) [1]
proof
  (!(B':form->bool).
       (B':form->bool) SUBSET (B:form->bool) /\
       (FINITE:(form->bool)->bool) (B':form->bool)
       ==> (psatisfiable:(form->bool)->bool) (B':form->bool))
  ==> (!(B':form->bool).
           (B':form->bool) SUBSET (p:form) INSERT (B:form->bool) /\
           (FINITE:(form->bool)->bool) (B':form->bool)
           ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) \/
      (!(B':form->bool).
           (B':form->bool) SUBSET
           (Not:form->form) (p:form) INSERT (B:form->bool) /\
           (FINITE:(form->bool)->bool) (B':form->bool)
           ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) [2]
  proof
    assume !(B':form->bool).
               (B':form->bool) SUBSET (B:form->bool) /\
               (FINITE:(form->bool)->bool) (B':form->bool)
               ==> (psatisfiable:(form->bool)->bool) (B':form->bool) [3];
    !(D:form->bool) (C:form->bool).
        ~(psatisfiable:(form->bool)->bool) (D:form->bool)
        ==> (FINITE:(form->bool)->bool) (D:form->bool)
        ==> (D:form->bool) SUBSET
            (Not:form->form) (p:form) INSERT (B:form->bool)
        ==> ~(psatisfiable:(form->bool)->bool) (C:form->bool)
        ==> (FINITE:(form->bool)->bool) (C:form->bool)
        ==> (C:form->bool) SUBSET (p:form) INSERT (B:form->bool)
        ==> (F:bool) [4]
    proof
      let D C be form->bool;
      assume ~(psatisfiable:(form->bool)->bool) (D:form->bool) [5];
      assume (FINITE:(form->bool)->bool) (D:form->bool) [6];
      assume (D:form->bool) SUBSET
             (Not:form->form) (p:form) INSERT (B:form->bool) [7];
      assume ~(psatisfiable:(form->bool)->bool) (C:form->bool) [8];
      assume (FINITE:(form->bool)->bool) (C:form->bool) [9];
      assume (C:form->bool) SUBSET (p:form) INSERT (B:form->bool) [10];
      (C:form->bool) DELETE (p:form) UNION
      (D:form->bool) DELETE (Not:form->form) (p:form) SUBSET
      (B:form->bool) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASSUM_LIST SET_TAC),10,9,8,7,6,5;
      (!(v:form->bool).
           ?(p:form).
               (p:form) IN (C:form->bool) /\
               ~(pholds:(form->bool)->form->bool) (v:form->bool)
                (p:form))
      ==> (!(v:form->bool).
               ?(p:form).
                   (p:form) IN (D:form->bool) /\
                   ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (p:form))
      ==> (!(v:form->bool).
               ?(p':form).
                   ((p':form) IN (C:form->bool) /\
                    ~((p':form) = (p:form)) \/
                    (p':form) IN (D:form->bool) /\
                    ~((p':form) = (Not:form->form) (p:form))) /\
                   ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (p':form)) [12]
      proof
        assume !(v:form->bool).
                   ?(p:form).
                       (p:form) IN (C:form->bool) /\
                       ~(pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (p:form) [13];
        assume !(v:form->bool).
                   ?(p:form).
                       (p:form) IN (D:form->bool) /\
                       ~(pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (p:form) [14];
        !(v:form->bool).
            ?(p':form).
                ((p':form) IN (C:form->bool) /\ ~((p':form) = (p:form)) \/
                 (p':form) IN (D:form->bool) /\
                 ~((p':form) = (Not:form->form) (p:form))) /\
                ~(pholds:(form->bool)->form->bool) (v:form->bool)
                 (p':form) [15]
        proof
          let v be form->bool;
          !(q:form).
              ~(pholds:(form->bool)->form->bool) (v:form->bool)
               (q:form)
              ==> (q:form) IN (C:form->bool)
              ==> (?(p':form).
                       ((p':form) IN (C:form->bool) /\
                        ~((p':form) = (p:form)) \/
                        (p':form) IN (D:form->bool) /\
                        ~((p':form) = (Not:form->form) (p:form))) /\
                       ~(pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (p':form)) [16]
          proof
            let q be form;
            assume ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form) [17];
            assume (q:form) IN (C:form->bool) [18];
            (p:form) = (q:form)
            ==> (?(p':form).
                     ((p':form) IN (C:form->bool) /\
                      ~((p':form) = (p:form)) \/
                      (p':form) IN (D:form->bool) /\
                      ~((p':form) = (Not:form->form) (p:form))) /\
                     ~(pholds:(form->bool)->form->bool) (v:form->bool)
                      (p':form)) [19]
            proof
              assume (p:form) = (q:form) [20];
              !(r:form).
                  ~(pholds:(form->bool)->form->bool) (v:form->bool)
                   (r:form)
                  ==> (r:form) IN (D:form->bool)
                  ==> (?(p':form).
                           ((p':form) IN (C:form->bool) /\
                            ~((p':form) = (p:form)) \/
                            (p':form) IN (D:form->bool) /\
                            ~((p':form) = (Not:form->form) (p:form))) /\
                           ~(pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            (p':form)) [21]
              proof
                let r be form;
                assume ~(pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (r:form) [22];
                assume (r:form) IN (D:form->bool) [23];
                ~(pholds:(form->bool)->form->bool) (v:form->bool)
                 ((Not:form->form) (q:form))
                ==> (Not:form->form) (q:form) IN (D:form->bool)
                ==> (F:bool) [24]
                proof
                  assume ~(pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          ((Not:form->form) (q:form)) [25];
                  assume (Not:form->form) (q:form) IN (D:form->bool) [26];
                  ~(pholds:(form->bool)->form->bool) (v:form->bool)
                   ((Not:form->form) (q:form))
                  ==> (F:bool) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [PHOLDS]),10,9,7,6,18,17,20,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~pholds v (Not q)")),10,9,7,6,18,17,20,26,25,27;
                ~((r:form) = (Not:form->form) (q:form)) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),10,9,7,6,18,17,20,23,22,24;
                (r:form) IN (C:form->bool) /\ ~((r:form) = (q:form)) \/
                ~((r:form) = (Not:form->form) (q:form)) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),10,9,7,6,18,17,20,23,22,28;
                ((r:form) IN (C:form->bool) /\ ~((r:form) = (p:form)) \/
                 (r:form) IN (D:form->bool) /\
                 ~((r:form) = (Not:form->form) (p:form))) /\
                ~(pholds:(form->bool)->form->bool) (v:form->bool)
                 (r:form) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,7,6,18,17,20,23,22,29;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "r:form")),10,9,7,6,18,17,20,23,22,30;
              (?(p:form).
                   (p:form) IN (D:form->bool) /\
                   ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (p:form))
              ==> (?(p':form).
                       ((p':form) IN (C:form->bool) /\
                        ~((p':form) = (p:form)) \/
                        (p':form) IN (D:form->bool) /\
                        ~((p':form) = (Not:form->form) (p:form))) /\
                       ~(pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (p':form)) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:form") STRIP_ASSUME_TAC)),10,9,7,6,18,17,20,21;
              ?(p':form).
                  ((p':form) IN (C:form->bool) /\
                   ~((p':form) = (p:form)) \/
                   (p':form) IN (D:form->bool) /\
                   ~((p':form) = (Not:form->form) (p:form))) /\
                  ~(pholds:(form->bool)->form->bool) (v:form->bool)
                   (p':form) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "v:form->bool")))),10,9,7,6,14,18,17,20,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),10,9,7,6,14,18,17,20,32;
            ~((p:form) = (q:form))
            ==> (?(p':form).
                     ((p':form) IN (C:form->bool) /\
                      ~((p':form) = (p:form)) \/
                      (p':form) IN (D:form->bool) /\
                      ~((p':form) = (Not:form->form) (p:form))) /\
                     ~(pholds:(form->bool)->form->bool) (v:form->bool)
                      (p':form)) [33]
            proof
              assume ~((p:form) = (q:form)) [34];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),10,9,7,6,14,18,17,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p:form = q")),10,9,7,6,14,18,17,19,33;
          (?(p:form).
               (p:form) IN (C:form->bool) /\
               ~(pholds:(form->bool)->form->bool) (v:form->bool)
                (p:form))
          ==> (?(p':form).
                   ((p':form) IN (C:form->bool) /\
                    ~((p':form) = (p:form)) \/
                    (p':form) IN (D:form->bool) /\
                    ~((p':form) = (Not:form->form) (p:form))) /\
                   ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (p':form)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:form") STRIP_ASSUME_TAC)),10,9,7,6,14,16;
          (!(v:form->bool).
               ?(p:form).
                   (p:form) IN (C:form->bool) /\
                   ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (p:form))
          ==> (?(p':form).
                   ((p':form) IN (C:form->bool) /\
                    ~((p':form) = (p:form)) \/
                    (p':form) IN (D:form->bool) /\
                    ~((p':form) = (Not:form->form) (p:form))) /\
                   ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (p':form)) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "v:form->bool")))),10,9,7,6,14,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!v. ?p. p IN C /\\ ~pholds v p")),10,9,7,6,14,13,36;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:form->bool")),10,9,7,6,14,13,15;
      (!(v:form->bool).
           ?(p:form).
               (p:form) IN (D:form->bool) /\
               ~(pholds:(form->bool)->form->bool) (v:form->bool)
                (p:form))
      ==> (!(v:form->bool).
               ?(p:form).
                   (p:form) IN (C:form->bool) /\
                   ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (p:form))
      ==> (!(v:form->bool).
               ?(p':form).
                   ((p':form) IN (C:form->bool) /\
                    ~((p':form) = (p:form)) \/
                    (p':form) IN (D:form->bool) /\
                    ~((p':form) = (Not:form->form) (p:form))) /\
                   ~(pholds:(form->bool)->form->bool) (v:form->bool)
                    (p':form)) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT DISCH_TAC),10,9,7,6,12;
      ~(?(v:form->bool).
            !(p:form).
                (p:form) IN (D:form->bool)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (p:form))
      ==> ~(?(v:form->bool).
                !(p:form).
                    (p:form) IN (C:form->bool)
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (p:form))
      ==> ~(?(v:form->bool).
                !(p':form).
                    (p':form) IN (C:form->bool) /\
                    ~((p':form) = (p:form)) \/
                    (p':form) IN (D:form->bool) /\
                    ~((p':form) = (Not:form->form) (p:form))
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (p':form)) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP]),10,9,7,6,37;
      ~(psatisfiable:(form->bool)->bool) (D:form->bool)
      ==> ~(psatisfiable:(form->bool)->bool) (C:form->bool)
      ==> ~(psatisfiable:(form->bool)->bool)
           ((C:form->bool) DELETE (p:form) UNION
            (D:form->bool) DELETE (Not:form->form) (p:form)) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [psatisfiable; IN_DELETE; IN_UNION]),10,9,7,6,38;
      ~(psatisfiable:(form->bool)->bool) (C:form->bool)
      ==> ~(psatisfiable:(form->bool)->bool)
           ((C:form->bool) DELETE (p:form) UNION
            (D:form->bool) DELETE (Not:form->form) (p:form)) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(psatisfiable D)")),10,9,7,6,5,39;
      ~(psatisfiable:(form->bool)->bool)
       ((C:form->bool) DELETE (p:form) UNION
        (D:form->bool) DELETE (Not:form->form) (p:form)) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(psatisfiable C)")),10,9,8,7,6,5,40;
      (C:form->bool) DELETE (p:form) UNION
      (D:form->bool) DELETE (Not:form->form) (p:form) SUBSET
      (B:form->bool) /\
      ~(psatisfiable:(form->bool)->bool)
       ((C:form->bool) DELETE (p:form) UNION
        (D:form->bool) DELETE (Not:form->form) (p:form)) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,7,6,5,11,41;
      ((C:form->bool) DELETE (p:form) UNION
       (D:form->bool) DELETE (Not:form->form) (p:form) SUBSET
       (B:form->bool) /\
       (FINITE:(form->bool)->bool)
       ((C:form->bool) DELETE (p:form) UNION
        (D:form->bool) DELETE (Not:form->form) (p:form))
       ==> (psatisfiable:(form->bool)->bool)
           ((C:form->bool) DELETE (p:form) UNION
            (D:form->bool) DELETE (Not:form->form) (p:form)))
      ==> (F:bool) [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IMP; FINITE_UNION; FINITE_DELETE]),10,9,8,7,6,5,42;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "(C DELETE p) UNION (D DELETE Not p)")))),3,10,9,8,7,6,5,43;
    (?(B':form->bool).
         ((B':form->bool) SUBSET (p:form) INSERT (B:form->bool) /\
          (FINITE:(form->bool)->bool) (B':form->bool)) /\
         ~(psatisfiable:(form->bool)->bool) (B':form->bool)) /\
    (?(B':form->bool).
         ((B':form->bool) SUBSET
          (Not:form->form) (p:form) INSERT (B:form->bool) /\
          (FINITE:(form->bool)->bool) (B':form->bool)) /\
         ~(psatisfiable:(form->bool)->bool) (B':form->bool))
    ==> (F:bool) [44] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "C:form->bool") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "D:form->bool") STRIP_ASSUME_TAC))),3,4;
    ~ ~((!(B':form->bool).
             (B':form->bool) SUBSET (p:form) INSERT (B:form->bool) /\
             (FINITE:(form->bool)->bool) (B':form->bool)
             ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) \/
        (!(B':form->bool).
             (B':form->bool) SUBSET
             (Not:form->form) (p:form) INSERT (B:form->bool) /\
             (FINITE:(form->bool)->bool) (B':form->bool)
             ==> (psatisfiable:(form->bool)->bool) (B':form->bool))) [45]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) MP_TAC (REWRITE_RULE [DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP]))),3,44;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "p <=> ~ ~ p")]),3,45;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [finsat]),2;
|miz}));;

let FINSAT_MAX_COMPLETE = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> !p. p IN B \/ Not(p) IN B`,
  ("@binding:Logic/fol_prop.ml:159:4:FINSAT_MAX_COMPLETE:0", {miz|parameter B be form->bool;
(finsat:(form->bool)->bool) (B:form->bool) /\
(!(C:form->bool).
     (B:form->bool) SUBSET (C:form->bool) /\
     (finsat:(form->bool)->bool) (C:form->bool)
     ==> (C:form->bool) = (B:form->bool))
==> (!(p:form).
         (p:form) IN (B:form->bool) \/
         (Not:form->form) (p:form) IN (B:form->bool)) [1]
proof
  !(p:form).
      (!(C:form->bool).
           (B:form->bool) SUBSET (C:form->bool) /\
           (finsat:(form->bool)->bool) (C:form->bool)
           ==> (C:form->bool) = (B:form->bool))
      ==> (finsat:(form->bool)->bool) (B:form->bool)
      ==> (p:form) IN (B:form->bool) \/
          (Not:form->form) (p:form) IN (B:form->bool) [2]
  proof
    let p be form;
    assume !(C:form->bool).
               (B:form->bool) SUBSET (C:form->bool) /\
               (finsat:(form->bool)->bool) (C:form->bool)
               ==> (C:form->bool) = (B:form->bool) [3];
    assume (finsat:(form->bool)->bool) (B:form->bool) [4];
    (finsat:(form->bool)->bool) ((p:form) INSERT (B:form->bool))
    ==> (p:form) IN (B:form->bool) \/
        (Not:form->form) (p:form) IN (B:form->bool) [5]
    proof
      assume (finsat:(form->bool)->bool)
             ((p:form) INSERT (B:form->bool)) [6];
      (B:form->bool) SUBSET (p:form) INSERT (B:form->bool) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),4,3,6;
      (B:form->bool) SUBSET (p:form) INSERT (B:form->bool) /\
      (finsat:(form->bool)->bool) ((p:form) INSERT (B:form->bool)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,7;
      (p:form) INSERT (B:form->bool) = (B:form->bool) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,6,8;
      (p:form) IN (B:form->bool) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ABSORPTION]),4,3,6,9;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ1_TAC),4,3,6,10;
    (finsat:(form->bool)->bool)
    ((Not:form->form) (p:form) INSERT (B:form->bool))
    ==> (p:form) IN (B:form->bool) \/
        (Not:form->form) (p:form) IN (B:form->bool) [11]
    proof
      assume (finsat:(form->bool)->bool)
             ((Not:form->form) (p:form) INSERT (B:form->bool)) [12];
      (B:form->bool) SUBSET
      (Not:form->form) (p:form) INSERT (B:form->bool) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),4,3,12;
      (B:form->bool) SUBSET
      (Not:form->form) (p:form) INSERT (B:form->bool) /\
      (finsat:(form->bool)->bool)
      ((Not:form->form) (p:form) INSERT (B:form->bool)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,12,13;
      (Not:form->form) (p:form) INSERT (B:form->bool) = (B:form->bool) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,12,14;
      (Not:form->form) (p:form) IN (B:form->bool) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ABSORPTION]),4,3,12,15;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),4,3,12,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (FIRST_ASSUM ((o) DISJ_CASES_TAC (MATCH_MP FINSAT_EXTEND))),4,3,5,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FINSAT_MAX_COMPLETE_STRONG = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> !p. Not(p) IN B <=> ~(p IN B)`,
  ("@binding:Logic/fol_prop.ml:168:4:FINSAT_MAX_COMPLETE_STRONG:0", {miz|parameter B be form->bool;
(finsat:(form->bool)->bool) (B:form->bool) /\
(!(C:form->bool).
     (B:form->bool) SUBSET (C:form->bool) /\
     (finsat:(form->bool)->bool) (C:form->bool)
     ==> (C:form->bool) = (B:form->bool))
==> (!(p:form).
         ((Not:form->form) (p:form) IN (B:form->bool)) =
         ~((p:form) IN (B:form->bool))) [1]
proof
  !(p:form).
      (!(C:form->bool).
           (B:form->bool) SUBSET (C:form->bool) /\
           (finsat:(form->bool)->bool) (C:form->bool)
           ==> (C:form->bool) = (B:form->bool))
      ==> (finsat:(form->bool)->bool) (B:form->bool)
      ==> ((Not:form->form) (p:form) IN (B:form->bool)) =
          ~((p:form) IN (B:form->bool)) [2]
  proof
    let p be form;
    assume !(C:form->bool).
               (B:form->bool) SUBSET (C:form->bool) /\
               (finsat:(form->bool)->bool) (C:form->bool)
               ==> (C:form->bool) = (B:form->bool) [3];
    assume (finsat:(form->bool)->bool) (B:form->bool) [4];
    (p:form) IN (B:form->bool) \/
    (Not:form->form) (p:form) IN (B:form->bool) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINSAT_MAX_COMPLETE]),4,3;
    (p:form) IN (B:form->bool) /\
    (Not:form->form) (p:form) IN (B:form->bool)
    ==> (F:bool) [6]
    proof
      assume (p:form) IN (B:form->bool) /\
             (Not:form->form) (p:form) IN (B:form->bool) [7];
      !(x:form).
          (x:form) = (p:form) \/ (x:form) = (Not:form->form) (p:form)
          ==> (x:form) IN (B:form->bool) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),3,7;
      !(v:form->bool).
          (!(p':form).
               (p':form) = (p:form) \/
               (p':form) = (Not:form->form) (p:form)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p':form))
          ==> (F:bool) [9]
      proof
        let v be form->bool;
        ~(pholds:(form->bool)->form->bool) (v:form->bool) (p:form) \/
        (pholds:(form->bool)->form->bool) (v:form->bool) (p:form) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC TAUT),3,7;
        ?(p':form).
            (p':form) = (p:form) /\
            ~(pholds:(form->bool)->form->bool) (v:form->bool) (p':form) \/
            (p':form) = (Not:form->form) (p:form) /\
            ~(pholds:(form->bool)->form->bool) (v:form->bool) (p':form) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_OR_THM; UNWIND_THM2; PHOLDS]),3,7,10;
        ?(p':form).
            ((p':form) = (p:form) \/
             (p':form) = (Not:form->form) (p:form)) /\
            ~(pholds:(form->bool)->form->bool) (v:form->bool) (p':form) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c")]),3,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM]),3,7,12;
      ~(?(v:form->bool).
            !(p':form).
                (p':form) = (p:form) \/
                (p':form) = (Not:form->form) (p:form)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (p':form)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CHOOSE_THEN MP_TAC)),3,7,9;
      (!(x:form).
           (x:form) = (p:form) \/ (x:form) = (Not:form->form) (p:form)
           ==> (x:form) IN (B:form->bool)) /\
      ~(?(v:form->bool).
            !(p':form).
                (p':form) = (p:form) \/
                (p':form) = (Not:form->form) (p:form)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (p':form)) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,7,8,13;
      ~((!(x:form).
             (x:form) = (p:form) \/
             (x:form) = (Not:form->form) (p:form)
             ==> (x:form) IN (B:form->bool))
        ==> (?(v:form->bool).
                 !(p':form).
                     (p':form) = (p:form) \/
                     (p':form) = (Not:form->form) (p:form)
                     ==> (pholds:(form->bool)->form->bool)
                         (v:form->bool)
                         (p':form))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IMP]),3,7,14;
      ~({(p:form), (Not:form->form) (p:form)} SUBSET (B:form->bool)
        ==> (psatisfiable:(form->bool)->bool)
            {(p:form), (Not:form->form) (p:form)}) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [psatisfiable; IN_INSERT; SUBSET; NOT_IN_EMPTY]),3,7,15;
      ({(p:form), (Not:form->form) (p:form)} SUBSET (B:form->bool) /\
       (FINITE:(form->bool)->bool)
       {(p:form), (Not:form->form) (p:form)}
       ==> (psatisfiable:(form->bool)->bool)
           {(p:form), (Not:form->form) (p:form)})
      ==> (F:bool) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FINITE_INSERT; FINITE_RULES]),3,7,16;
      ~(!(B':form->bool).
            (B':form->bool) SUBSET (B:form->bool) /\
            (FINITE:(form->bool)->bool) (B':form->bool)
            ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "{ p, (Not p) }")))),3,7,17;
      (finsat:(form->bool)->bool) (B:form->bool) ==> (F:bool) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [finsat]),3,7,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "finsat B")),4,3,7,19;
    ~((p:form) IN (B:form->bool) /\
      (Not:form->form) (p:form) IN (B:form->bool)) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,6;
    ((p:form) IN (B:form->bool) \/
     (Not:form->form) (p:form) IN (B:form->bool)) /\
    ~((p:form) IN (B:form->bool) /\
      (Not:form->form) (p:form) IN (B:form->bool)) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,5,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a \\/ b) /\\ ~(a /\\ b) ==> (b <=> ~a)"))),4,3,21;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FINSAT_DEDUCTION = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> !p. p IN B <=> ?A. FINITE(A) /\ A SUBSET B /\
                        !v. (!q. q IN A ==> pholds v q) ==> pholds v p`,
  ("@binding:Logic/fol_prop.ml:187:4:FINSAT_DEDUCTION:0", {miz|parameter B be form->bool;
(finsat:(form->bool)->bool) (B:form->bool) /\
(!(C:form->bool).
     (B:form->bool) SUBSET (C:form->bool) /\
     (finsat:(form->bool)->bool) (C:form->bool)
     ==> (C:form->bool) = (B:form->bool))
==> (!(p:form).
         ((p:form) IN (B:form->bool)) =
         (?(A:form->bool).
              (FINITE:(form->bool)->bool) (A:form->bool) /\
              (A:form->bool) SUBSET (B:form->bool) /\
              (!(v:form->bool).
                   (!(q:form).
                        (q:form) IN (A:form->bool)
                        ==> (pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            (q:form))
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form)))) [1]
proof
  !(p:form).
      (!(C:form->bool).
           (B:form->bool) SUBSET (C:form->bool) /\
           (finsat:(form->bool)->bool) (C:form->bool)
           ==> (C:form->bool) = (B:form->bool))
      ==> (finsat:(form->bool)->bool) (B:form->bool)
      ==> ((p:form) IN (B:form->bool)) =
          (?(A:form->bool).
               (FINITE:(form->bool)->bool) (A:form->bool) /\
               (A:form->bool) SUBSET (B:form->bool) /\
               (!(v:form->bool).
                    (!(q:form).
                         (q:form) IN (A:form->bool)
                         ==> (pholds:(form->bool)->form->bool)
                             (v:form->bool)
                             (q:form))
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (p:form))) [2]
  proof
    let p be form;
    assume !(C:form->bool).
               (B:form->bool) SUBSET (C:form->bool) /\
               (finsat:(form->bool)->bool) (C:form->bool)
               ==> (C:form->bool) = (B:form->bool) [3];
    assume (finsat:(form->bool)->bool) (B:form->bool) [4];
    (p:form) IN (B:form->bool)
    ==> (?(A:form->bool).
             (FINITE:(form->bool)->bool) (A:form->bool) /\
             (A:form->bool) SUBSET (B:form->bool) /\
             (!(v:form->bool).
                  (!(q:form).
                       (q:form) IN (A:form->bool)
                       ==> (pholds:(form->bool)->form->bool)
                           (v:form->bool)
                           (q:form))
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (p:form))) [5]
    proof
      assume (p:form) IN (B:form->bool) [6];
      (!(x:form). (x:form) = (p:form) ==> (x:form) IN (B:form->bool)) /\
      (!(v:form->bool).
           (!(q:form).
                (q:form) = (p:form)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               (p:form)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,3,6;
      {(p:form)} SUBSET (B:form->bool) /\
      (!(v:form->bool).
           (!(q:form).
                (q:form) IN {(p:form)}
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               (p:form)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY]),4,3,6,7;
      (FINITE:(form->bool)->bool) {(p:form)} /\
      {(p:form)} SUBSET (B:form->bool) /\
      (!(v:form->bool).
           (!(q:form).
                (q:form) IN {(p:form)}
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               (p:form)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_INSERT; FINITE_RULES]),4,3,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "{p:form}")),4,3,6,9;
    !(A:form->bool).
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 (p:form))
        ==> (A:form->bool) SUBSET (B:form->bool)
        ==> (FINITE:(form->bool)->bool) (A:form->bool)
        ==> (p:form) IN (B:form->bool) [10]
    proof
      let A be form->bool;
      assume !(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (p:form) [11];
      assume (A:form->bool) SUBSET (B:form->bool) [12];
      assume (FINITE:(form->bool)->bool) (A:form->bool) [13];
      (B:form->bool) SUBSET (p:form) INSERT (B:form->bool) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),4,3,13,12,11;
      !(A1:form->bool).
          ~(psatisfiable:(form->bool)->bool) (A1:form->bool)
          ==> (FINITE:(form->bool)->bool) (A1:form->bool)
          ==> (A1:form->bool) SUBSET (p:form) INSERT (B:form->bool)
          ==> (?(B':form->bool).
                   ((B':form->bool) SUBSET (B:form->bool) /\
                    (FINITE:(form->bool)->bool) (B':form->bool)) /\
                   ~(psatisfiable:(form->bool)->bool) (B':form->bool)) [15]
      proof
        let A1 be form->bool;
        assume ~(psatisfiable:(form->bool)->bool) (A1:form->bool) [16];
        assume (FINITE:(form->bool)->bool) (A1:form->bool) [17];
        assume (A1:form->bool) SUBSET (p:form) INSERT (B:form->bool) [18];
        (A:form->bool) UNION (A1:form->bool) DELETE (p:form) SUBSET
        (B:form->bool) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASSUM_LIST SET_TAC),3,13,12,11,18,17,16;
        ~(?(v:form->bool).
              !(p:form).
                  (p:form) IN (A1:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (p:form))
        ==> (!(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (p:form))
        ==> ~(?(v:form->bool).
                  !(p':form).
                      (p':form) IN (A:form->bool) \/
                      (p':form) IN (A1:form->bool) /\
                      ~((p':form) = (p:form))
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (p':form)) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),3,13,12,18,17;
        ~(psatisfiable:(form->bool)->bool) (A1:form->bool)
        ==> (!(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (p:form))
        ==> ~(psatisfiable:(form->bool)->bool)
             ((A:form->bool) UNION (A1:form->bool) DELETE (p:form)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfiable; IN_UNION; IN_DELETE]),3,13,12,18,17,20;
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 (p:form))
        ==> ~(psatisfiable:(form->bool)->bool)
             ((A:form->bool) UNION (A1:form->bool) DELETE (p:form)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(psatisfiable A1)")),3,13,12,18,17,16,21;
        ~(psatisfiable:(form->bool)->bool)
         ((A:form->bool) UNION (A1:form->bool) DELETE (p:form)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!v. (!q. q IN A ==> pholds v q) ==> pholds v p")),3,13,12,11,18,17,16,22;
        (A:form->bool) UNION (A1:form->bool) DELETE (p:form) SUBSET
        (B:form->bool) /\
        ~(psatisfiable:(form->bool)->bool)
         ((A:form->bool) UNION (A1:form->bool) DELETE (p:form)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,13,12,11,18,17,16,19,23;
        ((A:form->bool) UNION (A1:form->bool) DELETE (p:form) SUBSET
         (B:form->bool) /\
         (FINITE:(form->bool)->bool)
         ((A:form->bool) UNION (A1:form->bool) DELETE (p:form))) /\
        ~(psatisfiable:(form->bool)->bool)
         ((A:form->bool) UNION (A1:form->bool) DELETE (p:form)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNION; FINITE_DELETE]),3,13,12,11,18,17,16,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(A:form->bool) UNION (A1 DELETE p)")),3,13,12,11,18,17,16,25;
      (?(B':form->bool).
           ((B':form->bool) SUBSET (p:form) INSERT (B:form->bool) /\
            (FINITE:(form->bool)->bool) (B':form->bool)) /\
           ~(psatisfiable:(form->bool)->bool) (B':form->bool))
      ==> (?(B':form->bool).
               ((B':form->bool) SUBSET (B:form->bool) /\
                (FINITE:(form->bool)->bool) (B':form->bool)) /\
               ~(psatisfiable:(form->bool)->bool) (B':form->bool)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "A1:form->bool") STRIP_ASSUME_TAC)),3,13,12,11,15;
      ~(finsat:(form->bool)->bool) ((p:form) INSERT (B:form->bool))
      ==> ~(finsat:(form->bool)->bool) (B:form->bool) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [finsat; NOT_FORALL_THM; NOT_IMP]),3,13,12,11,26;
      (finsat:(form->bool)->bool) (B:form->bool)
      ==> (finsat:(form->bool)->bool) ((p:form) INSERT (B:form->bool)) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),3,13,12,11,27;
      (finsat:(form->bool)->bool) ((p:form) INSERT (B:form->bool)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "finsat B")),4,3,13,12,11,28;
      (B:form->bool) SUBSET (p:form) INSERT (B:form->bool) /\
      (finsat:(form->bool)->bool) ((p:form) INSERT (B:form->bool)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,13,12,11,14,29;
      (p:form) INSERT (B:form->bool) = (B:form->bool) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,13,12,11,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ABSORPTION]),4,3,13,12,11,31;
    (?(A:form->bool).
         (FINITE:(form->bool)->bool) (A:form->bool) /\
         (A:form->bool) SUBSET (B:form->bool) /\
         (!(v:form->bool).
              (!(q:form).
                   (q:form) IN (A:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (q:form))
              ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                  (p:form)))
    ==> (p:form) IN (B:form->bool) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,5,32;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let FINSAT_MAX_CONSISTENT = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> ~(False IN B)`,
  ("@binding:Logic/fol_prop.ml:210:4:FINSAT_MAX_CONSISTENT:0", {miz|parameter B be form->bool;
(finsat:(form->bool)->bool) (B:form->bool) /\
(!(C:form->bool).
     (B:form->bool) SUBSET (C:form->bool) /\
     (finsat:(form->bool)->bool) (C:form->bool)
     ==> (C:form->bool) = (B:form->bool))
==> ~((False:form) IN (B:form->bool)) [1]
proof
  (False:form) IN (B:form->bool)
  ==> ~(finsat:(form->bool)->bool) (B:form->bool) [2]
  proof
    assume (False:form) IN (B:form->bool) [3];
    !(x:form). (x:form) = (False:form) ==> (x:form) IN (B:form->bool) [4]
    proof
      let x be form;
      assume (x:form) = (False:form) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,5;
    !(v:form->bool).
        ?(p:form).
            (p:form) = (False:form) /\
            ~(pholds:(form->bool)->form->bool) (v:form->bool) (p:form) [6]
    proof
      let v be form->bool;
      ?(p:form).
          (p:form) = (False:form) /\
          ~(pholds:(form->bool)->form->bool) (v:form->bool) (p:form) [7]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [PHOLDS]),3;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,7;
    (!(x:form). (x:form) = (False:form) ==> (x:form) IN (B:form->bool)) /\
    (!(v:form->bool).
         ?(p:form).
             (p:form) = (False:form) /\
             ~(pholds:(form->bool)->form->bool) (v:form->bool) (p:form)) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),3,4,6;
    ~((!(x:form).
           (x:form) = (False:form) ==> (x:form) IN (B:form->bool))
      ==> (?(v:form->bool).
               !(p:form).
                   (p:form) = (False:form)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_IMP; NOT_FORALL_THM; NOT_EXISTS_THM]),3,8;
    ~({(False:form)} SUBSET (B:form->bool)
      ==> (?(v:form->bool).
               !(p:form).
                   (p:form) IN {(False:form)}
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; IN_INSERT; NOT_IN_EMPTY]),3,9;
    ({(False:form)} SUBSET (B:form->bool) /\
     (FINITE:(form->bool)->bool) {(False:form)}
     ==> (psatisfiable:(form->bool)->bool) {(False:form)})
    ==> (F:bool) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FINITE_INSERT; FINITE_RULES; psatisfiable]),3,10;
    ~(!(B':form->bool).
          (B':form->bool) SUBSET (B:form->bool) /\
          (FINITE:(form->bool)->bool) (B':form->bool)
          ==> (psatisfiable:(form->bool)->bool) (B':form->bool)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "{False}")))),3,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [finsat]),3,12;
  ~ ~((False:form) IN (B:form->bool))
  ==> ~(finsat:(form->bool)->bool) (B:form->bool) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),2;
  (finsat:(form->bool)->bool) (B:form->bool)
  ==> ~((False:form) IN (B:form->bool)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC CONTRAPOS_CONV),13;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),14;
|miz}));;

let FINSAT_MAX_HOMO = Miz3_inline.prove
 (`finsat(B) /\ (!C. B SUBSET C /\ finsat(C) ==> (C = B))
   ==> !p q. (p --> q) IN B <=> p IN B ==> q IN B`,
  ("@binding:Logic/fol_prop.ml:222:4:FINSAT_MAX_HOMO:0", {miz|parameter B be form->bool;
(finsat:(form->bool)->bool) (B:form->bool) /\
(!(C:form->bool).
     (B:form->bool) SUBSET (C:form->bool) /\
     (finsat:(form->bool)->bool) (C:form->bool)
     ==> (C:form->bool) = (B:form->bool))
==> (!(p:form) (q:form).
         ((p:form) --> (q:form) IN (B:form->bool)) =
         ((p:form) IN (B:form->bool) ==> (q:form) IN (B:form->bool))) [1]
proof
  assume (finsat:(form->bool)->bool) (B:form->bool) /\
         (!(C:form->bool).
              (B:form->bool) SUBSET (C:form->bool) /\
              (finsat:(form->bool)->bool) (C:form->bool)
              ==> (C:form->bool) = (B:form->bool)) [2];
  !(p:form) (q:form).
      ((p:form) --> (q:form) IN (B:form->bool)) =
      ((p:form) IN (B:form->bool) ==> (q:form) IN (B:form->bool)) [3]
  proof
    let p q be form;
    !(A1:form->bool).
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A1:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 ((p:form) --> (q:form)))
        ==> (A1:form->bool) SUBSET (B:form->bool)
        ==> (FINITE:(form->bool)->bool) (A1:form->bool)
        ==> (?(A:form->bool).
                 (FINITE:(form->bool)->bool) (A:form->bool) /\
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (!(v:form->bool).
                      (!(q:form).
                           (q:form) IN (A:form->bool)
                           ==> (pholds:(form->bool)->form->bool)
                               (v:form->bool)
                               (q:form))
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (p:form)))
        ==> (?(A:form->bool).
                 (FINITE:(form->bool)->bool) (A:form->bool) /\
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (!(v:form->bool).
                      (!(q:form).
                           (q:form) IN (A:form->bool)
                           ==> (pholds:(form->bool)->form->bool)
                               (v:form->bool)
                               (q:form))
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))) [4]
    proof
      let A1 be form->bool;
      assume !(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A1:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     ((p:form) --> (q:form)) [5];
      assume (A1:form->bool) SUBSET (B:form->bool) [6];
      assume (FINITE:(form->bool)->bool) (A1:form->bool) [7];
      !(A2:form->bool).
          (!(v:form->bool).
               (!(q:form).
                    (q:form) IN (A2:form->bool)
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (q:form))
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form))
          ==> (A2:form->bool) SUBSET (B:form->bool)
          ==> (FINITE:(form->bool)->bool) (A2:form->bool)
          ==> (?(A:form->bool).
                   (FINITE:(form->bool)->bool) (A:form->bool) /\
                   (A:form->bool) SUBSET (B:form->bool) /\
                   (!(v:form->bool).
                        (!(q:form).
                             (q:form) IN (A:form->bool)
                             ==> (pholds:(form->bool)->form->bool)
                                 (v:form->bool)
                                 (q:form))
                        ==> (pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            (q:form))) [8]
      proof
        let A2 be form->bool;
        assume !(v:form->bool).
                   (!(q:form).
                        (q:form) IN (A2:form->bool)
                        ==> (pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            (q:form))
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form) [9];
        assume (A2:form->bool) SUBSET (B:form->bool) [10];
        assume (FINITE:(form->bool)->bool) (A2:form->bool) [11];
        (A1:form->bool) UNION (A2:form->bool) SUBSET (B:form->bool) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASSUM_LIST SET_TAC),2,7,6,5,11,10,9;
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A1:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 (p:form)
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 (q:form))
        ==> (!(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A2:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (p:form))
        ==> (!(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A1:form->bool) \/
                      (q:form) IN (A2:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (q:form)) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),2,7,6,11,10;
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A1:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 ((p:form) --> (q:form)))
        ==> (!(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A2:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (p:form))
        ==> (!(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A1:form->bool) UNION (A2:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (q:form)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [entails; IN_UNION; PHOLDS]),2,7,6,11,10,13;
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A2:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 (p:form))
        ==> (!(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A1:form->bool) UNION (A2:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (q:form)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "!v. (!q. q IN A1 ==> pholds v q) ==> pholds v (p --> q)")),2,7,6,5,11,10,14;
        !(v:form->bool).
            (!(q:form).
                 (q:form) IN (A1:form->bool) UNION (A2:form->bool)
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (q:form))
            ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                (q:form) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!v. (!q. q IN A2 ==> pholds v q) ==> pholds v p")),2,7,6,5,11,10,9,15;
        (A1:form->bool) UNION (A2:form->bool) SUBSET (B:form->bool) /\
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A1:form->bool) UNION (A2:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 (q:form)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,7,6,5,11,10,9,12,16;
        (FINITE:(form->bool)->bool)
        ((A1:form->bool) UNION (A2:form->bool)) /\
        (A1:form->bool) UNION (A2:form->bool) SUBSET (B:form->bool) /\
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A1:form->bool) UNION (A2:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 (q:form)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNION]),2,7,6,5,11,10,9,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(A1:form->bool) UNION A2")),2,7,6,5,11,10,9,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "A2:form->bool") STRIP_ASSUME_TAC)),2,7,6,5,8;
    (?(A:form->bool).
         (FINITE:(form->bool)->bool) (A:form->bool) /\
         (A:form->bool) SUBSET (B:form->bool) /\
         (!(v:form->bool).
              (!(q:form).
                   (q:form) IN (A:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (q:form))
              ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                  ((p:form) --> (q:form))))
    ==> (?(A:form->bool).
             (FINITE:(form->bool)->bool) (A:form->bool) /\
             (A:form->bool) SUBSET (B:form->bool) /\
             (!(v:form->bool).
                  (!(q:form).
                       (q:form) IN (A:form->bool)
                       ==> (pholds:(form->bool)->form->bool)
                           (v:form->bool)
                           (q:form))
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (p:form)))
    ==> (?(A:form->bool).
             (FINITE:(form->bool)->bool) (A:form->bool) /\
             (A:form->bool) SUBSET (B:form->bool) /\
             (!(v:form->bool).
                  (!(q:form).
                       (q:form) IN (A:form->bool)
                       ==> (pholds:(form->bool)->form->bool)
                           (v:form->bool)
                           (q:form))
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "A1:form->bool") STRIP_ASSUME_TAC)),2,4;
    (p:form) --> (q:form) IN (B:form->bool)
    ==> (p:form) IN (B:form->bool)
    ==> (q:form) IN (B:form->bool) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FINSAT_DEDUCTION th])),2,19;
    !(A:form->bool).
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 ((Not:form->form) (p:form)))
        ==> (A:form->bool) SUBSET (B:form->bool)
        ==> (FINITE:(form->bool)->bool) (A:form->bool)
        ==> (?(A:form->bool).
                 (FINITE:(form->bool)->bool) (A:form->bool) /\
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (!(v:form->bool).
                      (!(q:form).
                           (q:form) IN (A:form->bool)
                           ==> (pholds:(form->bool)->form->bool)
                               (v:form->bool)
                               (q:form))
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          ((p:form) --> (q:form)))) [21]
    proof
      let A be form->bool;
      assume !(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     ((Not:form->form) (p:form)) [22];
      assume (A:form->bool) SUBSET (B:form->bool) [23];
      assume (FINITE:(form->bool)->bool) (A:form->bool) [24];
      (!(v:form->bool).
           (!(q:form).
                (q:form) IN (A:form->bool)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> ~(pholds:(form->bool)->form->bool) (v:form->bool)
                (p:form))
      ==> (!(v:form->bool).
               (!(q:form).
                    (q:form) IN (A:form->bool)
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (q:form))
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (q:form)) [25]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),2,24,23;
      (!(v:form->bool).
           (!(q:form).
                (q:form) IN (A:form->bool)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               ((Not:form->form) (p:form)))
      ==> (!(v:form->bool).
               (!(q:form).
                    (q:form) IN (A:form->bool)
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (q:form))
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   ((p:form) --> (q:form))) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PHOLDS]),2,24,23,25;
      !(v:form->bool).
          (!(q:form).
               (q:form) IN (A:form->bool)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (q:form))
          ==> (pholds:(form->bool)->form->bool) (v:form->bool)
              ((p:form) --> (q:form)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),2,24,23,22,26;
      (FINITE:(form->bool)->bool) (A:form->bool) /\
      (A:form->bool) SUBSET (B:form->bool) /\
      (!(v:form->bool).
           (!(q:form).
                (q:form) IN (A:form->bool)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               ((p:form) --> (q:form))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,24,23,22,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A:form->bool")),2,24,23,22,28;
    !(A:form->bool).
        (!(v:form->bool).
             (!(q:form).
                  (q:form) IN (A:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      (q:form))
             ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                 (q:form))
        ==> (A:form->bool) SUBSET (B:form->bool)
        ==> (FINITE:(form->bool)->bool) (A:form->bool)
        ==> (?(A:form->bool).
                 (FINITE:(form->bool)->bool) (A:form->bool) /\
                 (A:form->bool) SUBSET (B:form->bool) /\
                 (!(v:form->bool).
                      (!(q:form).
                           (q:form) IN (A:form->bool)
                           ==> (pholds:(form->bool)->form->bool)
                               (v:form->bool)
                               (q:form))
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          ((p:form) --> (q:form)))) [29]
    proof
      let A be form->bool;
      assume !(v:form->bool).
                 (!(q:form).
                      (q:form) IN (A:form->bool)
                      ==> (pholds:(form->bool)->form->bool)
                          (v:form->bool)
                          (q:form))
                 ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                     (q:form) [30];
      assume (A:form->bool) SUBSET (B:form->bool) [31];
      assume (FINITE:(form->bool)->bool) (A:form->bool) [32];
      (!(v:form->bool).
           (!(q:form).
                (q:form) IN (A:form->bool)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               (q:form))
      ==> (!(v:form->bool).
               (!(q:form).
                    (q:form) IN (A:form->bool)
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (q:form))
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (p:form)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (q:form)) [33]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),2,32,31;
      (!(v:form->bool).
           (!(q:form).
                (q:form) IN (A:form->bool)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               (q:form))
      ==> (!(v:form->bool).
               (!(q:form).
                    (q:form) IN (A:form->bool)
                    ==> (pholds:(form->bool)->form->bool)
                        (v:form->bool)
                        (q:form))
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   ((p:form) --> (q:form))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PHOLDS]),2,32,31,33;
      !(v:form->bool).
          (!(q:form).
               (q:form) IN (A:form->bool)
               ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                   (q:form))
          ==> (pholds:(form->bool)->form->bool) (v:form->bool)
              ((p:form) --> (q:form)) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),2,32,31,30,34;
      (FINITE:(form->bool)->bool) (A:form->bool) /\
      (A:form->bool) SUBSET (B:form->bool) /\
      (!(v:form->bool).
           (!(q:form).
                (q:form) IN (A:form->bool)
                ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                    (q:form))
           ==> (pholds:(form->bool)->form->bool) (v:form->bool)
               ((p:form) --> (q:form))) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,32,31,30,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A:form->bool")),2,32,31,30,36;
    (?(A:form->bool).
         (FINITE:(form->bool)->bool) (A:form->bool) /\
         (A:form->bool) SUBSET (B:form->bool) /\
         (!(v:form->bool).
              (!(q:form).
                   (q:form) IN (A:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (q:form))
              ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                  ((Not:form->form) (p:form)))) \/
    (?(A:form->bool).
         (FINITE:(form->bool)->bool) (A:form->bool) /\
         (A:form->bool) SUBSET (B:form->bool) /\
         (!(v:form->bool).
              (!(q:form).
                   (q:form) IN (A:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (q:form))
              ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                  (q:form)))
    ==> (?(A:form->bool).
             (FINITE:(form->bool)->bool) (A:form->bool) /\
             (A:form->bool) SUBSET (B:form->bool) /\
             (!(v:form->bool).
                  (!(q:form).
                       (q:form) IN (A:form->bool)
                       ==> (pholds:(form->bool)->form->bool)
                           (v:form->bool)
                           (q:form))
                  ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                      ((p:form) --> (q:form)))) [37]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),2,21,29;
    (Not:form->form) (p:form) IN (B:form->bool) \/
    (q:form) IN (B:form->bool)
    ==> (p:form) --> (q:form) IN (B:form->bool) [38]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FINSAT_DEDUCTION th])),2,37;
    ~((p:form) IN (B:form->bool)) \/ (q:form) IN (B:form->bool)
    ==> (p:form) --> (q:form) IN (B:form->bool) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  (fun th -> REWRITE_TAC [GSYM (MATCH_MP FINSAT_MAX_COMPLETE_STRONG th)])),2,38;
    ((p:form) IN (B:form->bool) ==> (q:form) IN (B:form->bool))
    ==> (p:form) --> (q:form) IN (B:form->bool) [40]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [TAUT (parse_term "p ==> q <=> ~p \\/ q")]),2,39;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,20,40;
qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),2,3;
|miz}));;

let COMPACT_PROP = Miz3_inline.prove
 (`(!B. FINITE(B) /\ B SUBSET A
        ==> ?d. !r. r IN B ==> pholds(d) r)
   ==> ?d. !r. r IN A ==> pholds(d) r`,
  ("@binding:Logic/fol_prop.ml:243:4:COMPACT_PROP:0", {miz|parameter A be form->bool;
(!(B:form->bool).
     (FINITE:(form->bool)->bool) (B:form->bool) /\
     (B:form->bool) SUBSET (A:form->bool)
     ==> (?(d:form->bool).
              !(r:form).
                  (r:form) IN (B:form->bool)
                  ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                      (r:form)))
==> (?(d:form->bool).
         !(r:form).
             (r:form) IN (A:form->bool)
             ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                 (r:form)) [1]
proof
  assume !(B:form->bool).
             (FINITE:(form->bool)->bool) (B:form->bool) /\
             (B:form->bool) SUBSET (A:form->bool)
             ==> (?(d:form->bool).
                      !(r:form).
                          (r:form) IN (B:form->bool)
                          ==> (pholds:(form->bool)->form->bool)
                              (d:form->bool)
                              (r:form)) [2];
  !(B:form->bool).
      (B:form->bool) SUBSET (A:form->bool) /\
      (FINITE:(form->bool)->bool) (B:form->bool)
      ==> (?(v:form->bool).
               !(p:form).
                   (p:form) IN (B:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                       (p:form)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),2;
  (finsat:(form->bool)->bool) (A:form->bool) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [finsat; psatisfiable]),2,3;
  !(B:form->bool).
      (A:form->bool) SUBSET (B:form->bool) /\
      (finsat:(form->bool)->bool) (B:form->bool) /\
      (!(C:form->bool).
           (B:form->bool) SUBSET (C:form->bool) /\
           (finsat:(form->bool)->bool) (C:form->bool)
           ==> (C:form->bool) = (B:form->bool))
      ==> (?(d:form->bool).
               !(r:form).
                   (r:form) IN (A:form->bool)
                   ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                       (r:form)) [5]
  proof
    let B be form->bool;
    (finsat:(form->bool)->bool) (B:form->bool) /\
    (!(C:form->bool).
         (B:form->bool) SUBSET (C:form->bool) /\
         (finsat:(form->bool)->bool) (C:form->bool)
         ==> (C:form->bool) = (B:form->bool))
    ==> (A:form->bool) SUBSET (B:form->bool)
    ==> (?(d:form->bool).
             !(r:form).
                 (r:form) IN (A:form->bool)
                 ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                     (r:form)) [6]
    proof
      assume (finsat:(form->bool)->bool) (B:form->bool) /\
             (!(C:form->bool).
                  (B:form->bool) SUBSET (C:form->bool) /\
                  (finsat:(form->bool)->bool) (C:form->bool)
                  ==> (C:form->bool) = (B:form->bool)) [7];
      assume (A:form->bool) SUBSET (B:form->bool) [8];
      !(a0:form) (a1:form).
          (pholds:(form->bool)->form->bool)
          (\(p:form). (p:form) IN (B:form->bool))
          (a0:form) =
          ((a0:form) IN (B:form->bool)) /\
          (pholds:(form->bool)->form->bool)
          (\(p:form). (p:form) IN (B:form->bool))
          (a1:form) =
          ((a1:form) IN (B:form->bool))
          ==> ((pholds:(form->bool)->form->bool)
               (\(p:form). (p:form) IN (B:form->bool))
               (a0:form)
               ==> (pholds:(form->bool)->form->bool)
                   (\(p:form). (p:form) IN (B:form->bool))
                   (a1:form)) =
              ((a0:form) IN (B:form->bool)
               ==> (a1:form) IN (B:form->bool)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC []),2,8,7;
      !(a0:form) (a1:form).
          (pholds:(form->bool)->form->bool)
          (\(p:form). (p:form) IN (B:form->bool))
          (a0:form) =
          ((a0:form) IN (B:form->bool)) /\
          (pholds:(form->bool)->form->bool)
          (\(p:form). (p:form) IN (B:form->bool))
          (a1:form) =
          ((a1:form) IN (B:form->bool))
          ==> ((pholds:(form->bool)->form->bool)
               (\(p:form). (p:form) IN (B:form->bool))
               (a0:form)
               ==> (pholds:(form->bool)->form->bool)
                   (\(p:form). (p:form) IN (B:form->bool))
                   (a1:form)) =
              ((a0:form) --> (a1:form) IN (B:form->bool)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FINSAT_MAX_HOMO th])),2,8,7,9;
      ~((False:form) IN (B:form->bool)) /\
      (!(a0:form) (a1:form).
           (pholds:(form->bool)->form->bool)
           (\(p:form). (p:form) IN (B:form->bool))
           (a0:form) =
           ((a0:form) IN (B:form->bool)) /\
           (pholds:(form->bool)->form->bool)
           (\(p:form). (p:form) IN (B:form->bool))
           (a1:form) =
           ((a1:form) IN (B:form->bool))
           ==> ((pholds:(form->bool)->form->bool)
                (\(p:form). (p:form) IN (B:form->bool))
                (a0:form)
                ==> (pholds:(form->bool)->form->bool)
                    (\(p:form). (p:form) IN (B:form->bool))
                    (a1:form)) =
               ((a0:form) --> (a1:form) IN (B:form->bool))) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FINSAT_MAX_CONSISTENT th])),2,8,7,10;
      (pholds:(form->bool)->form->bool)
      (\(p:form). (p:form) IN (B:form->bool))
      (False:form) =
      ((False:form) IN (B:form->bool)) /\
      (!(a0:num) (a1:(term)list).
           (pholds:(form->bool)->form->bool)
           (\(p:form). (p:form) IN (B:form->bool))
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list) IN
            (B:form->bool))) /\
      (!(a0:form) (a1:form).
           (pholds:(form->bool)->form->bool)
           (\(p:form). (p:form) IN (B:form->bool))
           (a0:form) =
           ((a0:form) IN (B:form->bool)) /\
           (pholds:(form->bool)->form->bool)
           (\(p:form). (p:form) IN (B:form->bool))
           (a1:form) =
           ((a1:form) IN (B:form->bool))
           ==> (pholds:(form->bool)->form->bool)
               (\(p:form). (p:form) IN (B:form->bool))
               ((a0:form) --> (a1:form)) =
               ((a0:form) --> (a1:form) IN (B:form->bool))) /\
      (!(a0:num) (a1:form).
           (pholds:(form->bool)->form->bool)
           (\(p:form). (p:form) IN (B:form->bool))
           (a1:form) =
           ((a1:form) IN (B:form->bool))
           ==> (pholds:(form->bool)->form->bool)
               (\(p:form). (p:form) IN (B:form->bool))
               ((!! :num->form->form) (a0:num) (a1:form)) =
               ((!! :num->form->form) (a0:num) (a1:form) IN
                (B:form->bool))) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [pholds]),2,8,7,11;
      !(r:form).
          (pholds:(form->bool)->form->bool)
          (\(p:form). (p:form) IN (B:form->bool))
          (r:form) =
          ((r:form) IN (B:form->bool)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC form_INDUCTION),2,8,7,12;
      !(r:form).
          (r:form) IN (A:form->bool)
          ==> (pholds:(form->bool)->form->bool)
              (\(p:form). (p:form) IN (B:form->bool))
              (r:form) [14] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!r. pholds (\\p. p IN B) r <=> r IN B")
  (fun th -> ASM_MESON_TAC [th; SUBSET])),2,8,7,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. p IN B")),2,8,7,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)),2,6;
  (?(B:form->bool).
       (A:form->bool) SUBSET (B:form->bool) /\
       (finsat:(form->bool)->bool) (B:form->bool) /\
       (!(C:form->bool).
            (B:form->bool) SUBSET (C:form->bool) /\
            (finsat:(form->bool)->bool) (C:form->bool)
            ==> (C:form->bool) = (B:form->bool)))
  ==> (?(d:form->bool).
           !(r:form).
               (r:form) IN (A:form->bool)
               ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                   (r:form)) [15]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:form->bool") MP_TAC)),2,5;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "finsat(A)") ((o) MP_TAC (MATCH_MP FINSAT_MAX))),2,4,15;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Important variant used in proving Uniformity for FOL.                     *)
(* ------------------------------------------------------------------------- *)

let COMPACT_PROP_ALT = Miz3_inline.prove
 (`!A. (!d. ?p. p IN A /\ pholds d p)
       ==> ?B. FINITE(B) /\ B SUBSET A /\ (!d. ?p. p IN B /\ pholds d p)`,
  ("@binding:Logic/fol_prop.ml:264:4:COMPACT_PROP_ALT:0", {miz|!(A:form->bool).
    (!(d:form->bool).
         ?(p:form).
             (p:form) IN (A:form->bool) /\
             (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
    ==> (?(B:form->bool).
             (FINITE:(form->bool)->bool) (B:form->bool) /\
             (B:form->bool) SUBSET (A:form->bool) /\
             (!(d:form->bool).
                  ?(p:form).
                      (p:form) IN (B:form->bool) /\
                      (pholds:(form->bool)->form->bool) (d:form->bool)
                      (p:form))) [1]
proof
  let A be form->bool;
  (!(d:form->bool).
       ?(p:form).
           (p:form) IN (A:form->bool) /\
           (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
  ==> (?(B:form->bool).
           (FINITE:(form->bool)->bool) (B:form->bool) /\
           (B:form->bool) SUBSET (A:form->bool) /\
           (!(d:form->bool).
                ?(p:form).
                    (p:form) IN (B:form->bool) /\
                    (pholds:(form->bool)->form->bool) (d:form->bool)
                    (p:form))) [2]
  proof
    assume !(d:form->bool).
               ?(p:form).
                   (p:form) IN (A:form->bool) /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p:form) [3];
    !(d:form->bool).
        ?(r:form).
            (?(q:form).
                 (q:form) IN (A:form->bool) /\
                 (r:form) = (q:form) --> (False:form)) /\
            ~(pholds:(form->bool)->form->bool) (d:form->bool) (r:form) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [pholds]),3;
    !(d:form->bool).
        ?(r:form).
            (r:form) IN
            {(Not:form->form) (q:form) | (q:form) IN (A:form->bool)} /\
            ~(pholds:(form->bool)->form->bool) (d:form->bool) (r:form) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; Not_DEF]),3,4;
    ~(?(d:form->bool).
          !(r:form).
              (r:form) IN
              {(Not:form->form) (q:form) | (q:form) IN (A:form->bool)}
              ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                  (r:form)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_EXISTS_THM; NOT_IMP]),3,5;
    !(B:form->bool).
        (!(d:form->bool).
             ?(r:form).
                 (r:form) IN (B:form->bool) /\
                 ~(pholds:(form->bool)->form->bool) (d:form->bool)
                  (r:form))
        ==> (B:form->bool) SUBSET
            {(Not:form->form) (q:form) | (q:form) IN (A:form->bool)}
        ==> (FINITE:(form->bool)->bool) (B:form->bool)
        ==> (?(B:form->bool).
                 (FINITE:(form->bool)->bool) (B:form->bool) /\
                 (B:form->bool) SUBSET (A:form->bool) /\
                 (!(d:form->bool).
                      ?(p:form).
                          (p:form) IN (B:form->bool) /\
                          (pholds:(form->bool)->form->bool)
                          (d:form->bool)
                          (p:form))) [7]
    proof
      let B be form->bool;
      assume !(d:form->bool).
                 ?(r:form).
                     (r:form) IN (B:form->bool) /\
                     ~(pholds:(form->bool)->form->bool) (d:form->bool)
                      (r:form) [8];
      assume (B:form->bool) SUBSET
             {(Not:form->form) (q:form) | (q:form) IN (A:form->bool)} [9];
      assume (FINITE:(form->bool)->bool) (B:form->bool) [10];
      !(r:form) (y:form).
          (Not:form->form) (r:form) = (Not:form->form) (y:form)
          ==> (r:form) = (y:form) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [Not_DEF; form_INJ]),3,10,9,8;
      (!(r:form) (y:form).
           (Not:form->form) (r:form) = (Not:form->form) (y:form)
           ==> (r:form) = (y:form)) /\
      (FINITE:(form->bool)->bool) (B:form->bool) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),3,10,9,8,11;
      (FINITE:(form->bool)->bool)
      {(r:form) | (Not:form->form) (r:form) IN (B:form->bool)} [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE_INJ),3,10,9,8,12;
      (!(x:form).
           (x:form) IN (B:form->bool)
           ==> (?(q:form).
                    (q:form) IN (A:form->bool) /\
                    (x:form) = (Not:form->form) (q:form)))
      ==> (!(x:form).
               (Not:form->form) (x:form) IN (B:form->bool)
               ==> (x:form) IN (A:form->bool)) /\
          (!(d:form->bool).
               ?(p:form).
                   (Not:form->form) (p:form) IN (B:form->bool) /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p:form)) [14]
      proof
        assume !(x:form).
                   (x:form) IN (B:form->bool)
                   ==> (?(q:form).
                            (q:form) IN (A:form->bool) /\
                            (x:form) = (Not:form->form) (q:form)) [15];
        !(x:form).
            (Not:form->form) (x:form) IN (B:form->bool)
            ==> (x:form) IN (A:form->bool) [16]
        proof
          let x be form;
          (?(q:form).
               (q:form) IN (A:form->bool) /\ (x:form) = (q:form))
          ==> (x:form) IN (A:form->bool) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),3,10,8,15;
          (?(q:form).
               (q:form) IN (A:form->bool) /\
               (Not:form->form) (x:form) = (Not:form->form) (q:form))
          ==> (x:form) IN (A:form->bool) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Not_DEF; form_INJ]),3,10,8,15,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),3,10,8,15,18;
        !(d:form->bool).
            ?(p:form).
                (Not:form->form) (p:form) IN (B:form->bool) /\
                (pholds:(form->bool)->form->bool) (d:form->bool)
                (p:form) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [el 3 (CONJUNCTS PHOLDS)]),3,10,8,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,10,8,15,16,19;
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(form->bool)->(form->bool)->bool) (B :form->bool))
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :(form->bool)->bool)
            (\(q :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((IN) :form->(form->bool)->bool) (q :form))
                (A :form->bool))) ((Not :form->form) (q :form)))))))))
       ((((/\) :bool->bool->bool)
         ((((SUBSET) :(form->bool)->(form->bool)->bool)
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(r :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool)
                   ((Not :form->form) (r :form))) (B :form->bool)))
                (r :form))))))) (A :form->bool)))
        (((!) :((form->bool)->bool)->bool)
         (\(d :form->bool).
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((/\) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (p :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(r :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool)
                       ((Not :form->form) (r :form))) (B :form->bool)))
                    (r :form))))))))
             (((pholds :(form->bool)->form->bool) (d :form->bool))
              (p :form))))))))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),3,10,8,14;
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(form->bool)->(form->bool)->bool)
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(r :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool)
                  ((Not :form->form) (r :form))) (B :form->bool)))
               (r :form))))))) (A :form->bool)))
       (((!) :((form->bool)->bool)->bool)
        (\(d :form->bool).
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((/\) :bool->bool->bool)
             ((((IN) :form->(form->bool)->bool) (p :form))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(r :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool)
                      ((Not :form->form) (r :form))) (B :form->bool)))
                   (r :form))))))))
            (((pholds :(form->bool)->form->bool) (d :form->bool))
             (p :form)))))))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "B SUBSET {Not q | q IN A}")),3,10,9,8,20;
      ((((/\) :bool->bool->bool)
        ((FINITE :(form->bool)->bool)
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :(form->bool)->bool)
            (\(r :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((IN) :form->(form->bool)->bool)
                 ((Not :form->form) (r :form))) (B :form->bool)))
              (r :form))))))))
       ((((/\) :bool->bool->bool)
         ((((SUBSET) :(form->bool)->(form->bool)->bool)
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(r :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool)
                   ((Not :form->form) (r :form))) (B :form->bool)))
                (r :form))))))) (A :form->bool)))
        (((!) :((form->bool)->bool)->bool)
         (\(d :form->bool).
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((/\) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (p :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(r :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool)
                       ((Not :form->form) (r :form))) (B :form->bool)))
                    (r :form))))))))
             (((pholds :(form->bool)->form->bool) (d :form->bool))
              (p :form))))))))) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,10,9,8,13,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{ r | Not r IN B }")),3,10,9,8,22;
    (?(B:form->bool).
         ((FINITE:(form->bool)->bool) (B:form->bool) /\
          (B:form->bool) SUBSET
          {(Not:form->form) (q:form) | (q:form) IN (A:form->bool)}) /\
         (!(d:form->bool).
              ?(r:form).
                  (r:form) IN (B:form->bool) /\
                  ~(pholds:(form->bool)->form->bool) (d:form->bool)
                   (r:form)))
    ==> (?(B:form->bool).
             (FINITE:(form->bool)->bool) (B:form->bool) /\
             (B:form->bool) SUBSET (A:form->bool) /\
             (!(d:form->bool).
                  ?(p:form).
                      (p:form) IN (B:form->bool) /\
                      (pholds:(form->bool)->form->bool) (d:form->bool)
                      (p:form))) [23]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:form->bool") STRIP_ASSUME_TAC)),3,7;
    ~(!(B:form->bool).
          (FINITE:(form->bool)->bool) (B:form->bool) /\
          (B:form->bool) SUBSET
          {(Not:form->form) (q:form) | (q:form) IN (A:form->bool)}
          ==> (?(d:form->bool).
                   !(r:form).
                       (r:form) IN (B:form->bool)
                       ==> (pholds:(form->bool)->form->bool)
                           (d:form->bool)
                           (r:form)))
    ==> (?(B:form->bool).
             (FINITE:(form->bool)->bool) (B:form->bool) /\
             (B:form->bool) SUBSET (A:form->bool) /\
             (!(d:form->bool).
                  ?(p:form).
                      (p:form) IN (B:form->bool) /\
                      (pholds:(form->bool)->form->bool) (d:form->bool)
                      (p:form))) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_EXISTS_THM; NOT_IMP]),3,23;
    ~(?(d:form->bool).
          !(r:form).
              (r:form) IN
              {(Not:form->form) (q:form) | (q:form) IN (A:form->bool)}
              ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                  (r:form))
    ==> (?(B:form->bool).
             (FINITE:(form->bool)->bool) (B:form->bool) /\
             (B:form->bool) SUBSET (A:form->bool) /\
             (!(d:form->bool).
                  ?(p:form).
                      (p:form) IN (B:form->bool) /\
                      (pholds:(form->bool)->form->bool) (d:form->bool)
                      (p:form))) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM] COMPACT_PROP)))),3,24;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "~(?d. !r. r IN { Not q | q IN A } ==> pholds(d) r)") MP_TAC),3,6,25;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let FINITE_DISJ_LEMMA = Miz3_inline.prove
 (`!A. FINITE(A) ==> ?ps. ALL (\p. p IN A) ps /\
                          !d. pholds(d) (ITLIST (||) ps False) <=>
                              ?p. p IN A /\ pholds d p`,
  ("@binding:Logic/fol_prop.ml:288:4:FINITE_DISJ_LEMMA:0", {miz|!(A:form->bool).
    (FINITE:(form->bool)->bool) (A:form->bool)
    ==> (?(ps:(form)list).
             (ALL:(form->bool)->(form)list->bool)
             (\(p:form). (p:form) IN (A:form->bool))
             (ps:(form)list) /\
             (!(d:form->bool).
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  ((ITLIST:(form->form->form)->(form)list->form->form)
                   ((||):form->form->form)
                   (ps:(form)list)
                  (False:form)) =
                  (?(p:form).
                       (p:form) IN (A:form->bool) /\
                       (pholds:(form->bool)->form->bool) (d:form->bool)
                       (p:form)))) [1]
proof
  !(d:form->bool).
      (pholds:(form->bool)->form->bool) (d:form->bool) (False:form) =
      (?(p:form).
           (p:form) IN {} /\
           (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [2]
    by REWRITE_TAC [pholds; NOT_IN_EMPTY];
  (ALL:(form->bool)->(form)list->bool) (\(p:form). (p:form) IN {}) [] /\
  (!(d:form->bool).
       (pholds:(form->bool)->form->bool) (d:form->bool)
       ((ITLIST:(form->form->form)->(form)list->form->form)
        ((||):form->form->form)
        []
       (False:form)) =
       (?(p:form).
            (p:form) IN {} /\
            (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL; ITLIST]),2;
  ?(ps:(form)list).
      (ALL:(form->bool)->(form)list->bool) (\(p:form). (p:form) IN {})
      (ps:(form)list) /\
      (!(d:form->bool).
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((||):form->form->form)
            (ps:(form)list)
           (False:form)) =
           (?(p:form).
                (p:form) IN {} /\
                (pholds:(form->bool)->form->bool) (d:form->bool)
                (p:form))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[] :form list")),3;
  !(q:form) (s:form->bool).
      (?(ps:(form)list).
           (ALL:(form->bool)->(form)list->bool)
           (\(p:form). (p:form) IN (s:form->bool))
           (ps:(form)list) /\
           (!(d:form->bool).
                (pholds:(form->bool)->form->bool) (d:form->bool)
                ((ITLIST:(form->form->form)->(form)list->form->form)
                 ((||):form->form->form)
                 (ps:(form)list)
                (False:form)) =
                (?(p:form).
                     (p:form) IN (s:form->bool) /\
                     (pholds:(form->bool)->form->bool) (d:form->bool)
                     (p:form))))
      ==> (?(ps:(form)list).
               (ALL:(form->bool)->(form)list->bool)
               (\(p:form). (p:form) IN (q:form) INSERT (s:form->bool))
               (ps:(form)list) /\
               (!(d:form->bool).
                    (pholds:(form->bool)->form->bool) (d:form->bool)
                    ((ITLIST:(form->form->form)->(form)list->form->form)
                     ((||):form->form->form)
                     (ps:(form)list)
                    (False:form)) =
                    (?(p:form).
                         (p:form) IN (q:form) INSERT (s:form->bool) /\
                         (pholds:(form->bool)->form->bool)
                         (d:form->bool)
                         (p:form)))) [5]
  proof
    let q be form;
    !(s:form->bool).
        (?(ps:(form)list).
             (ALL:(form->bool)->(form)list->bool)
             (\(p:form). (p:form) IN (s:form->bool))
             (ps:(form)list) /\
             (!(d:form->bool).
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  ((ITLIST:(form->form->form)->(form)list->form->form)
                   ((||):form->form->form)
                   (ps:(form)list)
                  (False:form)) =
                  (?(p:form).
                       (p:form) IN (s:form->bool) /\
                       (pholds:(form->bool)->form->bool) (d:form->bool)
                       (p:form))))
        ==> (?(ps:(form)list).
                 (ALL:(form->bool)->(form)list->bool)
                 (\(p:form).
                      (p:form) IN (q:form) INSERT (s:form->bool))
                 (ps:(form)list) /\
                 (!(d:form->bool).
                      (pholds:(form->bool)->form->bool) (d:form->bool)
                      ((ITLIST:(form->form->form)->(form)list->form->form)
                       ((||):form->form->form)
                       (ps:(form)list)
                      (False:form)) =
                      (?(p:form).
                           (p:form) IN (q:form) INSERT (s:form->bool) /\
                           (pholds:(form->bool)->form->bool)
                           (d:form->bool)
                           (p:form)))) [6]
    proof
      let s be form->bool;
      !(ps:(form)list).
          (!(d:form->bool).
               (pholds:(form->bool)->form->bool) (d:form->bool)
               ((ITLIST:(form->form->form)->(form)list->form->form)
                ((||):form->form->form)
                (ps:(form)list)
               (False:form)) =
               (?(p:form).
                    (p:form) IN (s:form->bool) /\
                    (pholds:(form->bool)->form->bool) (d:form->bool)
                    (p:form)))
          ==> (ALL:(form->bool)->(form)list->bool)
              (\(p:form). (p:form) IN (s:form->bool))
              (ps:(form)list)
          ==> (?(ps:(form)list).
                   (ALL:(form->bool)->(form)list->bool)
                   (\(p:form).
                        (p:form) IN (q:form) INSERT (s:form->bool))
                   (ps:(form)list) /\
                   (!(d:form->bool).
                        (pholds:(form->bool)->form->bool)
                        (d:form->bool)
                        ((ITLIST:(form->form->form)->(form)list->form->form)
                         ((||):form->form->form)
                         (ps:(form)list)
                        (False:form)) =
                        (?(p:form).
                             (p:form) IN (q:form) INSERT (s:form->bool) /\
                             (pholds:(form->bool)->form->bool)
                             (d:form->bool)
                             (p:form)))) [7]
      proof
        let ps be (form)list;
        assume !(d:form->bool).
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   ((ITLIST:(form->form->form)->(form)list->form->form)
                    ((||):form->form->form)
                    (ps:(form)list)
                   (False:form)) =
                   (?(p:form).
                        (p:form) IN (s:form->bool) /\
                        (pholds:(form->bool)->form->bool)
                        (d:form->bool)
                        (p:form)) [8];
        assume (ALL:(form->bool)->(form)list->bool)
               (\(p:form). (p:form) IN (s:form->bool))
               (ps:(form)list) [9];
        !(x:form).
            (MEM:form->(form)list->bool) (x:form) (ps:(form)list) /\
            (x:form) IN (s:form->bool)
            ==> (x:form) = (q:form) \/ (x:form) IN (s:form->bool) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),9,8;
        (!(x:form).
             (MEM:form->(form)list->bool) (x:form) (ps:(form)list) /\
             (\(p:form). (p:form) IN (s:form->bool)) (x:form)
             ==> (\(p:form).
                      (p:form) = (q:form) \/ (p:form) IN (s:form->bool))
                 (x:form)) /\
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form). (p:form) IN (s:form->bool))
        (ps:(form)list) [11]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),9,8,10;
        ?(P:form->bool).
            (!(x:form).
                 (MEM:form->(form)list->bool) (x:form) (ps:(form)list) /\
                 (P:form->bool) (x:form)
                 ==> (\(p:form).
                          (p:form) = (q:form) \/
                          (p:form) IN (s:form->bool))
                     (x:form)) /\
            (ALL:(form->bool)->(form)list->bool) (P:form->bool)
            (ps:(form)list) [12]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. p IN s"))),9,8,11;
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form). (p:form) = (q:form) \/ (p:form) IN (s:form->bool))
        (ps:(form)list) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ALL_IMP),9,8,12;
        !(d:form->bool).
            ((pholds:(form->bool)->form->bool) (d:form->bool) (q:form) \/
             (?(p:form).
                  (p:form) IN (s:form->bool) /\
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  (p:form))) =
            (?(p:form).
                 ((p:form) = (q:form) \/ (p:form) IN (s:form->bool)) /\
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 (p:form)) [14]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),9,8;
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form). (p:form) = (q:form) \/ (p:form) IN (s:form->bool))
        (ps:(form)list) /\
        (!(d:form->bool).
             ((pholds:(form->bool)->form->bool) (d:form->bool) (q:form) \/
              (?(p:form).
                   (p:form) IN (s:form->bool) /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p:form))) =
             (?(p:form).
                  ((p:form) = (q:form) \/ (p:form) IN (s:form->bool)) /\
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  (p:form))) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),9,8,13,14;
        ((q:form) IN (q:form) INSERT (s:form->bool) /\
         (ALL:(form->bool)->(form)list->bool)
         (\(p:form). (p:form) IN (q:form) INSERT (s:form->bool))
         (ps:(form)list)) /\
        (!(d:form->bool).
             (pholds:(form->bool)->form->bool) (d:form->bool)
             ((q:form) ||
              (ITLIST:(form->form->form)->(form)list->form->form)
              ((||):form->form->form)
              (ps:(form)list)
              (False:form)) =
             (?(p:form).
                  (p:form) IN (q:form) INSERT (s:form->bool) /\
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  (p:form))) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PHOLDS; IN_INSERT]),9,8,15;
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form). (p:form) IN (q:form) INSERT (s:form->bool))
        ((CONS:form->(form)list->(form)list) (q:form) (ps:(form)list)) /\
        (!(d:form->bool).
             (pholds:(form->bool)->form->bool) (d:form->bool)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((||):form->form->form)
              ((CONS:form->(form)list->(form)list) (q:form)
              (ps:(form)list))
             (False:form)) =
             (?(p:form).
                  (p:form) IN (q:form) INSERT (s:form->bool) /\
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  (p:form))) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; ITLIST]),9,8,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "CONS (q:form) ps")),9,8,17;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ps:form list") STRIP_ASSUME_TAC)),7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "s:form->bool")),6;
  !(x:form) (s:form->bool).
      (?(ps:(form)list).
           (ALL:(form->bool)->(form)list->bool)
           (\(p:form). (p:form) IN (s:form->bool))
           (ps:(form)list) /\
           (!(d:form->bool).
                (pholds:(form->bool)->form->bool) (d:form->bool)
                ((ITLIST:(form->form->form)->(form)list->form->form)
                 ((||):form->form->form)
                 (ps:(form)list)
                (False:form)) =
                (?(p:form).
                     (p:form) IN (s:form->bool) /\
                     (pholds:(form->bool)->form->bool) (d:form->bool)
                     (p:form))))
      ==> (?(ps:(form)list).
               (ALL:(form->bool)->(form)list->bool)
               (\(p:form). (p:form) IN (x:form) INSERT (s:form->bool))
               (ps:(form)list) /\
               (!(d:form->bool).
                    (pholds:(form->bool)->form->bool) (d:form->bool)
                    ((ITLIST:(form->form->form)->(form)list->form->form)
                     ((||):form->form->form)
                     (ps:(form)list)
                    (False:form)) =
                    (?(p:form).
                         (p:form) IN (x:form) INSERT (s:form->bool) /\
                         (pholds:(form->bool)->form->bool)
                         (d:form->bool)
                         (p:form)))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "q:form")),5;
  (?(ps:(form)list).
       (ALL:(form->bool)->(form)list->bool) (\(p:form). (p:form) IN {})
       (ps:(form)list) /\
       (!(d:form->bool).
            (pholds:(form->bool)->form->bool) (d:form->bool)
            ((ITLIST:(form->form->form)->(form)list->form->form)
             ((||):form->form->form)
             (ps:(form)list)
            (False:form)) =
            (?(p:form).
                 (p:form) IN {} /\
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 (p:form)))) /\
  (!(x:form) (s:form->bool).
       (?(ps:(form)list).
            (ALL:(form->bool)->(form)list->bool)
            (\(p:form). (p:form) IN (s:form->bool))
            (ps:(form)list) /\
            (!(d:form->bool).
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((||):form->form->form)
                  (ps:(form)list)
                 (False:form)) =
                 (?(p:form).
                      (p:form) IN (s:form->bool) /\
                      (pholds:(form->bool)->form->bool) (d:form->bool)
                      (p:form))))
       ==> (?(ps:(form)list).
                (ALL:(form->bool)->(form)list->bool)
                (\(p:form). (p:form) IN (x:form) INSERT (s:form->bool))
                (ps:(form)list) /\
                (!(d:form->bool).
                     (pholds:(form->bool)->form->bool) (d:form->bool)
                     ((ITLIST:(form->form->form)->(form)list->form->form)
                      ((||):form->form->form)
                      (ps:(form)list)
                     (False:form)) =
                     (?(p:form).
                          (p:form) IN (x:form) INSERT (s:form->bool) /\
                          (pholds:(form->bool)->form->bool)
                          (d:form->bool)
                          (p:form))))) [19]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,18;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT),19;
|miz}));;

let COMPACT_DISJ = Miz3_inline.prove
 (`!A. (!d. ?p. p IN A /\ pholds d p)
       ==> ?ps. ALL (\p. p IN A) ps /\
                !d. pholds(d) (ITLIST (||) ps False)`,
  ("@binding:Logic/fol_prop.ml:303:4:COMPACT_DISJ:0", {miz|!(A:form->bool).
    (!(d:form->bool).
         ?(p:form).
             (p:form) IN (A:form->bool) /\
             (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
    ==> (?(ps:(form)list).
             (ALL:(form->bool)->(form)list->bool)
             (\(p:form). (p:form) IN (A:form->bool))
             (ps:(form)list) /\
             (!(d:form->bool).
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  ((ITLIST:(form->form->form)->(form)list->form->form)
                   ((||):form->form->form)
                   (ps:(form)list)
                  (False:form)))) [1]
proof
  let A be form->bool;
  !(B:form->bool).
      (FINITE:(form->bool)->bool) (B:form->bool) /\
      (B:form->bool) SUBSET (A:form->bool) /\
      (!(d:form->bool).
           ?(p:form).
               (p:form) IN (B:form->bool) /\
               (pholds:(form->bool)->form->bool) (d:form->bool)
               (p:form))
      ==> (?(ps:(form)list).
               (ALL:(form->bool)->(form)list->bool)
               (\(p:form). (p:form) IN (A:form->bool))
               (ps:(form)list) /\
               (!(d:form->bool).
                    (pholds:(form->bool)->form->bool) (d:form->bool)
                    ((ITLIST:(form->form->form)->(form)list->form->form)
                     ((||):form->form->form)
                     (ps:(form)list)
                    (False:form)))) [2]
  proof
    let B be form->bool;
    (!(d:form->bool).
         ?(p:form).
             (p:form) IN (B:form->bool) /\
             (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
    ==> (B:form->bool) SUBSET (A:form->bool)
    ==> (FINITE:(form->bool)->bool) (B:form->bool)
    ==> (?(ps:(form)list).
             (ALL:(form->bool)->(form)list->bool)
             (\(p:form). (p:form) IN (A:form->bool))
             (ps:(form)list) /\
             (!(d:form->bool).
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  ((ITLIST:(form->form->form)->(form)list->form->form)
                   ((||):form->form->form)
                   (ps:(form)list)
                  (False:form)))) [3]
    proof
      assume !(d:form->bool).
                 ?(p:form).
                     (p:form) IN (B:form->bool) /\
                     (pholds:(form->bool)->form->bool) (d:form->bool)
                     (p:form) [4];
      assume (B:form->bool) SUBSET (A:form->bool) [5];
      !(ps:(form)list).
          (!(d:form->bool).
               (pholds:(form->bool)->form->bool) (d:form->bool)
               ((ITLIST:(form->form->form)->(form)list->form->form)
                ((||):form->form->form)
                (ps:(form)list)
               (False:form)) =
               (?(p:form).
                    (p:form) IN (B:form->bool) /\
                    (pholds:(form->bool)->form->bool) (d:form->bool)
                    (p:form)))
          ==> (ALL:(form->bool)->(form)list->bool)
              (\(p:form). (p:form) IN (B:form->bool))
              (ps:(form)list)
          ==> (?(ps:(form)list).
                   (ALL:(form->bool)->(form)list->bool)
                   (\(p:form). (p:form) IN (A:form->bool))
                   (ps:(form)list) /\
                   (!(d:form->bool).
                        (pholds:(form->bool)->form->bool)
                        (d:form->bool)
                        ((ITLIST:(form->form->form)->(form)list->form->form)
                         ((||):form->form->form)
                         (ps:(form)list)
                        (False:form)))) [6]
      proof
        let ps be (form)list;
        assume !(d:form->bool).
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   ((ITLIST:(form->form->form)->(form)list->form->form)
                    ((||):form->form->form)
                    (ps:(form)list)
                   (False:form)) =
                   (?(p:form).
                        (p:form) IN (B:form->bool) /\
                        (pholds:(form->bool)->form->bool)
                        (d:form->bool)
                        (p:form)) [7];
        assume (ALL:(form->bool)->(form)list->bool)
               (\(p:form). (p:form) IN (B:form->bool))
               (ps:(form)list) [8];
        !(x:form).
            (MEM:form->(form)list->bool) (x:form) (ps:(form)list) /\
            (x:form) IN (B:form->bool)
            ==> (x:form) IN (A:form->bool) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),5,4,8,7;
        (!(x:form).
             (MEM:form->(form)list->bool) (x:form) (ps:(form)list) /\
             (\(p:form). (p:form) IN (B:form->bool)) (x:form)
             ==> (\(p:form). (p:form) IN (A:form->bool)) (x:form)) /\
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form). (p:form) IN (B:form->bool))
        (ps:(form)list) [10]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,8,7,9;
        ?(P:form->bool).
            (!(x:form).
                 (MEM:form->(form)list->bool) (x:form) (ps:(form)list) /\
                 (P:form->bool) (x:form)
                 ==> (\(p:form). (p:form) IN (A:form->bool)) (x:form)) /\
            (ALL:(form->bool)->(form)list->bool) (P:form->bool)
            (ps:(form)list) [11]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\p:form. p IN B"))),5,4,8,7,10;
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form). (p:form) IN (A:form->bool))
        (ps:(form)list) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),5,4,8,7,11;
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form). (p:form) IN (A:form->bool))
        (ps:(form)list) /\
        (!(d:form->bool).
             (pholds:(form->bool)->form->bool) (d:form->bool)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((||):form->form->form)
              (ps:(form)list)
             (False:form))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ps:form list")),5,4,8,7,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "ps:form list") STRIP_ASSUME_TAC)
     (MATCH_MP FINITE_DISJ_LEMMA))),5,4,6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),3;
  (?(B:form->bool).
       (FINITE:(form->bool)->bool) (B:form->bool) /\
       (B:form->bool) SUBSET (A:form->bool) /\
       (!(d:form->bool).
            ?(p:form).
                (p:form) IN (B:form->bool) /\
                (pholds:(form->bool)->form->bool) (d:form->bool)
                (p:form)))
  ==> (?(ps:(form)list).
           (ALL:(form->bool)->(form)list->bool)
           (\(p:form). (p:form) IN (A:form->bool))
           (ps:(form)list) /\
           (!(d:form->bool).
                (pholds:(form->bool)->form->bool) (d:form->bool)
                ((ITLIST:(form->form->form)->(form)list->form->form)
                 ((||):form->form->form)
                 (ps:(form)list)
                (False:form)))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "B:form->bool") MP_TAC)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_PROP_ALT))),14;
|miz}));;

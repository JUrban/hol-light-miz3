(*---------------------------------------------------------------------------*)
(*
   File:         mk_leadsto.ml

   Description:  This file defines LEADSTO and the theorems and corrollaries
                 described in [CM88].

   Author:       (c) Copyright 1990-2008 by Flemming Andersen
   Date:         July 24. 1990
   Updated:      November 11, 1991 (including LUB)
   Updated:      October 3, 1992 (including state space restriction)
   Last Update:  December 30, 2007
*)
(*---------------------------------------------------------------------------*)

(*
 We want to define a function LeadstoRel, which satisfies the three
 properties of the given axiomatic definition of LEADSTO:

                  p ensures q in Pr
                 ------------------- (1)
                  p leadsto q in Pr

         p leadsto q in Pr,  q leadsto r in Pr
        -------------------------------------- (2)
                  p leadsto r in Pr

                 !i. (p i) leadsto q in Pr
               ------------------------- (3)
                (?i. p i) leadsto q in Pr
*)
let LUB = new_definition
  `LUB (P:('a->bool)->bool) = \s:'a. ?p. (P p) /\ p s`;;

let IN = new_infix_definition
  ("In", "<=>",
   `In (p:'a->bool) (P:('a->bool)->bool) = P p`, TL_FIX);;

let LeadstoRel = new_definition
   (`LeadstoRel R Pr =
      !(p:'a->bool) q.
        ((p ENSURES q)Pr                                 ==> R p q Pr) /\
        (!r. (R p r Pr /\ R r q Pr)                      ==> R p q Pr) /\
        (!P.  (p = LUB P) /\ (!p. (p In P) ==> R p q Pr) ==> R p q Pr)`);;

(*
   Now we may define LEADSTO:
*)
let LEADSTO = new_infix_definition
  ("LEADSTO", "<=>",
   (`LEADSTO (p:'a->bool) q Pr = (!R. (LeadstoRel R Pr) ==> (R p q Pr))`),
     TL_FIX);;

(*
        Prove that the given axioms 1, 2, 3 are really theorems for the family
*)

(* Prove:
   !P Q Pr. (P ENSURES Q)Pr ==> (P LEADSTO Q)Pr
*)
let LEADSTO_thm0 = prove_thm
  ("LEADSTO_thm0",
   (`!(p:'a->bool) q Pr. (p ENSURES q) Pr ==> (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:61:4:LEADSTO_thm0:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr ==> (p LEADSTO q) Pr)
proof
  forall (p :'a->bool) q Pr.
      ((p :'a->bool) ENSURES q) Pr
      ==> (forall R.
               (forall (p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (forall r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (forall P.
                         ((p :'a->bool) = LUB P) /\
                         (forall (p :'a->bool).
                              (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R (p :'a->bool) q Pr) [sufficient]
  proof
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume (p ENSURES q) Pr [hyp];
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P.
             (p = LUB P) /\ (forall p. p In P ==> R p q Pr) ==> R p q Pr) [hyp2];
  qed by RES_TAC, hyp, hyp2;
qed by REWRITE_TAC [LEADSTO; LeadstoRel], sufficient;
|miz})));;

(* Prove:
   !P Q R Pr.
    (P LEADSTO Q)Pr /\ (Q LEADSTO R)Pr ==> (P LEADSTO R)Pr
*)
let LEADSTO_thm1 = prove_thm
  ("LEADSTO_thm1",
   (`!(p:'a->bool) r q Pr.
        (p LEADSTO r)Pr /\ (r LEADSTO q)Pr ==> (p LEADSTO q) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:72:4:LEADSTO_thm1:0", {miz|!(p :'a->bool) r q Pr.
    ((p :'a->bool) LEADSTO r) Pr /\ (r LEADSTO q) Pr
    ==> ((p :'a->bool) LEADSTO q) Pr [1]
proof
  !r (p :'a->bool) q R Pr.
      (!(p :'a->bool) q.
           (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
           (!r.
                R (p :'a->bool) r Pr /\ R r q Pr
                ==> R (p :'a->bool) q Pr) /\
           (!P.
                ((p :'a->bool) = LUB P) /\
                (!(p :'a->bool).
                     (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                ==> R (p :'a->bool) q Pr))
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R r q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R (p :'a->bool) r Pr)
      ==> R (p :'a->bool) q Pr [2]
  proof
    let r p q be 'a->bool;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume !p q.
               ((p ENSURES q) Pr ==> R p q Pr) /\
               (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
               (!P.
                    (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                    ==> R p q Pr) [3];
    assume !R.
               (!p q.
                    ((p ENSURES q) Pr ==> R p q Pr) /\
                    (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                    (!P.
                         (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                         ==> R p q Pr))
               ==> R r q Pr [4];
    assume !R.
               (!p q.
                    ((p ENSURES q) Pr ==> R p q Pr) /\
                    (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                    (!P.
                         (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                         ==> R p q Pr))
               ==> R p r Pr [5];
    R p r Pr ==> R r q Pr ==> R p q Pr [6]
    proof
      assume R p r Pr [7];
      assume R r q Pr [8];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (RES_TAC),5,4,3,8,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),5,4,3,6;
  !(p :'a->bool) r q Pr.
      (!R.
           (!(p :'a->bool) q.
                (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
                (!r.
                     R (p :'a->bool) r Pr /\ R r q Pr
                     ==> R (p :'a->bool) q Pr) /\
                (!P.
                     ((p :'a->bool) = LUB P) /\
                     (!(p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                     ==> R (p :'a->bool) q Pr))
           ==> R (p :'a->bool) r Pr) /\
      (!R.
           (!(p :'a->bool) q.
                (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
                (!r.
                     R (p :'a->bool) r Pr /\ R r q Pr
                     ==> R (p :'a->bool) q Pr) /\
                (!P.
                     ((p :'a->bool) = LUB P) /\
                     (!(p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                     ==> R (p :'a->bool) q Pr))
           ==> R r q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R (p :'a->bool) q Pr) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEADSTO; LeadstoRel]),9;
|miz})));;

(* Prove:
   !P Q R Pr.
    (P ENSURES Q)Pr /\ (Q LEADSTO R)Pr ==> (P LEADSTO R)Pr
*)
let LEADSTO_thm2 = prove_thm
  ("LEADSTO_thm2",
   (`!(p:'a->bool) r q Pr.
        (p ENSURES r)Pr /\ (r LEADSTO q)Pr ==> (p LEADSTO q) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:85:4:LEADSTO_thm2:0", {miz|!(p :'a->bool) r q Pr.
    ((p :'a->bool) ENSURES r) Pr /\ (r LEADSTO q) Pr
    ==> ((p :'a->bool) LEADSTO q) Pr [1]
proof
  !r (p :'a->bool) q R Pr.
      (!(p :'a->bool) q.
           (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
           (!r.
                R (p :'a->bool) r Pr /\ R r q Pr
                ==> R (p :'a->bool) q Pr) /\
           (!P.
                ((p :'a->bool) = LUB P) /\
                (!(p :'a->bool).
                     (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                ==> R (p :'a->bool) q Pr))
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R r q Pr)
      ==> ((p :'a->bool) ENSURES r) Pr
      ==> R (p :'a->bool) q Pr [2]
  proof
    let r p q be 'a->bool;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume !p q.
               ((p ENSURES q) Pr ==> R p q Pr) /\
               (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
               (!P.
                    (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                    ==> R p q Pr) [3];
    assume !R.
               (!p q.
                    ((p ENSURES q) Pr ==> R p q Pr) /\
                    (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                    (!P.
                         (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                         ==> R p q Pr))
               ==> R r q Pr [4];
    assume (p ENSURES r) Pr [5];
    R r q Pr ==> R p r Pr ==> R p q Pr [6]
    proof
      assume R r q Pr [7];
      assume R p r Pr [8];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (RES_TAC),5,4,3,8,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),5,4,3,6;
  !(p :'a->bool) r q Pr.
      ((p :'a->bool) ENSURES r) Pr /\
      (!R.
           (!(p :'a->bool) q.
                (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
                (!r.
                     R (p :'a->bool) r Pr /\ R r q Pr
                     ==> R (p :'a->bool) q Pr) /\
                (!P.
                     ((p :'a->bool) = LUB P) /\
                     (!(p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                     ==> R (p :'a->bool) q Pr))
           ==> R r q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R (p :'a->bool) q Pr) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEADSTO; LeadstoRel]),9;
|miz})));;

(* Prove:
   !P Q R Pr.
    (P ENSURES Q)Pr /\ (Q ENSURES R)Pr ==> (P LEADSTO R)Pr
*)
let LEADSTO_thm2a = prove_thm
  ("LEADSTO_thm2a",
   (`!(p:'a->bool) r q Pr.
        (p ENSURES r)Pr /\ (r ENSURES q)Pr ==> (p LEADSTO q) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:98:4:LEADSTO_thm2a:0", {miz|!(p:'a->bool) r q Pr. ((p ENSURES r) Pr /\ (r ENSURES q) Pr ==> (p LEADSTO q) Pr)
proof
  forall (p :'a->bool) r q Pr.
      ((p :'a->bool) ENSURES r) Pr /\ (r ENSURES q) Pr
      ==> (forall R.
               (forall (p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (forall r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (forall P.
                         ((p :'a->bool) = LUB P) /\
                         (forall (p :'a->bool).
                              (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R (p :'a->bool) q Pr) [sufficient]
  proof
    let p r q be 'a->bool;
    let Pr be ('a->'a)list;
    assume (p ENSURES r) Pr /\ (r ENSURES q) Pr [hyp];
    (p ENSURES r) Pr [part] by MESON_TAC, hyp;
    (r ENSURES q) Pr [part2] by MESON_TAC, hyp;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P.
             (p = LUB P) /\ (forall p. p In P ==> R p q Pr) ==> R p q Pr) [hyp2];
    R r q Pr [fact] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), part, part2, hyp2;
    R p r Pr [fact2] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), part, part2, hyp2;
  qed by RES_TAC, part, part2, hyp2, fact, fact2;
qed by REWRITE_TAC [LEADSTO; LeadstoRel], sufficient;
|miz})));;

(* Prove:
   !P q Pr. (!i. (P i) LEADSTO q)Pr ==> ((( ?* )  P) LEADSTO q)Pr
*)
let LEADSTO_thm3_lemma01 = TAC_PROOF
  (([],
   (`(!p:'a->bool.
        p In P ==>
        (!R.
          (!p q.
            ((p ENSURES q)Pr ==> R p q Pr) /\
            (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
            (!P.
              (p = LUB P) /\ (!p'. p' In P ==> R p' q Pr) ==> R p q Pr)) ==>
          R p q Pr))
        ==>
       (!p:'a->bool.
        p In P ==>
        ((!p q.
            ((p ENSURES q)Pr ==> R p q Pr) /\
            (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
            (!P.
              (p = LUB P) /\ (!p'. p' In P ==> R p' q Pr) ==> R p q Pr)) ==>
          R p q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:110:4:LEADSTO_thm3_lemma01:0", {miz|parameter P be ('a->bool)->bool;
parameter R be ('a->bool)->('a->bool)->('a->'a)list->bool;
parameter q be 'a->bool;
parameter Pr be ('a->'a)list;
(forall p.
     p In P
     ==> (forall R.
              (forall p q.
                   ((p ENSURES q) Pr ==> R p q Pr) /\
                   (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                   (forall P.
                        (p = LUB P) /\
                        (forall p'. p' In P ==> R p' q Pr)
                        ==> R p q Pr))
              ==> R p q Pr))
==> (forall p.
         p In P
         ==> (forall p q.
                  ((p ENSURES q) Pr ==> R p q Pr) /\
                  (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                  (forall P.
                       (p = LUB P) /\
                       (forall p'. p' In P ==> R p' q Pr)
                       ==> R p q Pr))
         ==> R p q Pr)
proof
  assume forall p.
      p In P
      ==> (forall R.
               (forall p q.
                    ((p ENSURES q) Pr ==> R p q Pr) /\
                    (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                    (forall P.
                         (p = LUB P) /\
                         (forall p'. p' In P ==> R p' q Pr)
                         ==> R p q Pr))
               ==> R p q Pr) [hyp];
  let p be 'a->bool;
  assume p In P [hyp2];
  assume forall p q.
      ((p ENSURES q) Pr ==> R p q Pr) /\
      (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
      (forall P.
           (p = LUB P) /\ (forall p'. p' In P ==> R p' q Pr) ==> R p q Pr) [hyp3];
qed by RES_TAC, hyp, hyp2, hyp3;
|miz})));;

let LEADSTO_thm3 = prove_thm
  ("LEADSTO_thm3",
   (`!p (P:('a->bool)->bool) q Pr.
      ((p = LUB P) /\ (!p. (p In P) ==> (p LEADSTO q)Pr)) ==> (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:133:4:LEADSTO_thm3:0", {miz|!(p :'a->bool) P q Pr.
    ((p :'a->bool) = LUB P) /\
    (!(p :'a->bool).
         (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr)
    ==> ((p :'a->bool) LEADSTO q) Pr [1]
proof
  !P (p :'a->bool) q Pr.
      ((p :'a->bool) = LUB P) /\
      (!(p :'a->bool).
           (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr)
      ==> ((p :'a->bool) LEADSTO q) Pr [2]
  proof
    let P be ('a->bool)->bool;
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    !R.
    (!p q.
    ((p ENSURES q) Pr ==> R p q Pr) /\
    (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
    (!P. (p = LUB P) /\ (!p. p In P ==> R p q Pr) ==> R p q Pr))
    ==> (!p.
       p In P
       ==> (!R.
                (!p q.
                     ((p ENSURES q) Pr ==> R p q Pr) /\
                     (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                     (!P.
                          (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                          ==> R p q Pr))
                ==> R p q Pr))
    ==> (p = LUB P)
    ==> R p q Pr [3]
    proof
      let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
      assume !p q.
                 ((p ENSURES q) Pr ==> R p q Pr) /\
                 (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                 (!P.
                      (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                      ==> R p q Pr) [4];
      assume !p.
                 p In P
                 ==> (!R.
                          (!p q.
                               ((p ENSURES q) Pr ==> R p q Pr) /\
                               (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                               (!P.
                                    (p = LUB P) /\
                                    (!p. p In P ==> R p q Pr)
                                    ==> R p q Pr))
                          ==> R p q Pr) [5];
      assume p = LUB P [6];
      (!p. p In P ==> R p q Pr) ==> R p q Pr [7]
      proof
        assume !p. p In P ==> R p q Pr [8];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (RES_TAC),6,5,4,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (GEN_ALL
     (REWRITE_RULE
        [ASSUME
           (parse_term
              "!(p:'a->bool) q.\n        ((p ENSURES q)Pr ==> R p q Pr) /\\\n        (!r. R p r Pr /\\ R r q Pr ==> R p q Pr) /\\\n        (!P. (p = LUB P) /\\ (!p'. p' In P ==> R p' q Pr) ==> R p q Pr)")]
        (SPEC_ALL (UNDISCH (SPEC_ALL LEADSTO_thm3_lemma01)))))),6,5,4,7;
    (p = LUB P) /\
    (!p.
    p In P
    ==> (!R.
        (!p q.
             ((p ENSURES q) Pr ==> R p q Pr) /\
             (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
             (!P.
                  (p = LUB P) /\ (!p. p In P ==> R p q Pr) ==> R p q Pr))
        ==> R p q Pr))
    ==> (!R.
    (!p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (!P. (p = LUB P) /\ (!p. p In P ==> R p q Pr) ==> R p q Pr))
    ==> R p q Pr) [9] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEADSTO; LeadstoRel]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let LEADSTO_thm3a = prove_thm
  ("LEADSTO_thm3a",
   (`!(P:('a->bool)->bool) q Pr.
       (!p. (p In P) ==> (p LEADSTO q)Pr) ==> ((LUB P) LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:148:4:LEADSTO_thm3a:0", {miz|!(P:('a->bool)->bool) q Pr. ((forall p. p In P ==> (p LEADSTO q) Pr) ==> (LUB P LEADSTO q) Pr)
proof
  let P be ('a->bool)->bool;
  let q be 'a->bool;
  let Pr be ('a->'a)list;
qed by ACCEPT_TAC
  (SPEC_ALL
     (REWRITE_RULE []
        (SPECL
           [`LUB (P:('a->bool)->bool)`;
           `P:('a->bool)->bool`] LEADSTO_thm3)));
|miz})));;

let LEADSTO_thm3c_lemma01 = TAC_PROOF
  (([],
   (`!p:'a->bool. p In (\p. ?i. p = P (i:num)) = (?i. p = P i)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:157:4:LEADSTO_thm3c_lemma01:0", {miz|parameter P be num->'a->bool;
forall p. p In (\p. exists i. p = P i) <=> (exists i. p = P i) by REWRITE_TAC [IN];
|miz})));;

let LEADSTO_thm3c_lemma02 = TAC_PROOF
  (([],
   (`!(P:num->'a->bool) q i.
       ((?i'. P i = P i') ==> q) = (!i'. (P i = P i') ==> q)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:164:4:LEADSTO_thm3c_lemma02:0", {miz|!(P:num->'a->bool) q i. ((exists i'. P i = P i') ==> q <=> (forall i'. (P i = P i') ==> q))
proof
  let P be num->'a->bool;
  let q be bool;
  let i be num;
  now [forward]
    assume (exists i'. P i = P i') ==> q [hyp];
    let i' be num;
    assume P i = P i' [hyp2];
    thus q
    proof
      cases;
      suppose exists i'. P i = P i' [case_hyp];
      qed by RES_TAC, hyp, hyp2, case_hyp;
      suppose ~(exists i'. P i = P i') [case_hyp2];
      qed by RES_TAC, hyp, hyp2, case_hyp2;
    end;
  end;
  (forall i'. (P i = P i') ==> q) ==> (exists i'. P i = P i') ==> q [backward]
  proof
    now [sufficient]
      let i' be num;
      assume forall i'. (P i = P i') ==> q [hyp3];
      assume P i = P i' [hyp4];
      thus q by ACCEPT_TAC
        (REWRITE_RULE [SYM (ASSUME `(P:num->'a->bool) i = P i'`)]
           (SPEC_ALL
              (ASSUME `!i'. ((P:num->'a->bool) i = P i') ==> q`))), hyp3, hyp4;
    end;
  qed by REPEAT STRIP_TAC, sufficient;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm3c_lemma03 = TAC_PROOF
  (([],
   (`(!p:'a->bool. (?i. p = P i) ==> (p LEADSTO q)Pr) =
    (!i:num. ((P i) LEADSTO q)Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:179:4:LEADSTO_thm3c_lemma03:0", {miz|parameter P be num->'a->bool;
parameter q be 'a->bool;
parameter Pr be ('a->'a)list;
(forall p. (exists i. p = P i) ==> (p LEADSTO q) Pr) <=>
(forall i. (P i LEADSTO q) Pr)
proof
  now [forward]
    assume forall p. (exists i. p = P i) ==> (p LEADSTO q) Pr [hyp];
    let i be num;
    thus (P i LEADSTO q) Pr by ACCEPT_TAC
      (REWRITE_RULE []
         (SPEC `i:num`
            (REWRITE_RULE [LEADSTO_thm3c_lemma02]
               (SPEC `(P:num->'a->bool)i`
                  (ASSUME
                     `!p:'a->bool. (?i:num. p = P i) ==> (p LEADSTO q)Pr`))))), hyp;
  end;
  (forall i. (P i LEADSTO q) Pr)
  ==> (forall p. (exists i. p = P i) ==> (p LEADSTO q) Pr) [backward]
  proof
    now [sufficient]
      let i be num;
      let p be 'a->bool;
      assume forall i. (P i LEADSTO q) Pr [hyp2];
      assume p = P i [hyp3];
      thus (p LEADSTO q) Pr by ASM_REWRITE_TAC [], hyp2, hyp3;
    end;
  qed by REPEAT STRIP_TAC, sufficient;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm3c_lemma04 = TAC_PROOF
  (([],
   (`!s. ((?*) (P:num->'a->bool))s <=> (LUB(\p. ?i. p = P i))s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:193:4:LEADSTO_thm3c_lemma04:0", {miz|parameter P be num->'a->bool;
forall s. (?*) P s <=> LUB (\p. exists i. p = P i) s
proof
  let s be 'a;
  (exists x. P x s) ==> (exists p. (exists i. p = P i) /\ p s) [forward]
  proof
    assume exists x. P x s [given];
    consider x such that P x s [given_fact] by MESON_TAC, given;
    take P x;
    exists i. P x = P i [sufficient2]
    proof
      take x;
    qed by REFL_TAC, given_fact;
  qed by ASM_REWRITE_TAC [], given_fact, sufficient2;
  (exists p. (exists i. p = P i) /\ p s) ==> (exists x. P x s) [backward]
  proof
    now [sufficient3]
      let p be 'a->bool;
      let i be num;
      assume p = P i [hyp];
      assume p s [hyp2];
      thus exists x. P x s
      proof
        take i;
      qed by ACCEPT_TAC
        (ONCE_REWRITE_RULE [ASSUME `p = (P:num->'a->bool)i`]
           (ASSUME `(p:'a->bool) s`)), hyp, hyp2;
    end;
  qed by REPEAT STRIP_TAC, sufficient3;
  (exists x. P x s) <=> (exists p. (exists i. p = P i) /\ p s) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [EXISTS_def; LUB], sufficient;
|miz})));;

let LEADSTO_thm3c = prove_thm
  ("LEADSTO_thm3c",
   (`!(P:num->'a->bool) q Pr.
        (!i. ((P i) LEADSTO q)Pr) ==> (((?*)  P) LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:212:4:LEADSTO_thm3c:0", {miz|!(P:num->'a->bool) q Pr. ((forall i. (P i LEADSTO q) Pr) ==> ((?*) P LEADSTO q) Pr)
proof
  let P be num->'a->bool;
  let q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall i. (P i LEADSTO q) Pr [hyp];
  forall q Pr.
      (forall i. (P i LEADSTO q) Pr)
      ==> (LUB (\p. exists i. p = P i) LEADSTO q) Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm3c_lemma03]
       (REWRITE_RULE [LEADSTO_thm3c_lemma01]
          (ISPEC `\p. ?i. (p = (P:num->'a->bool)i)` LEADSTO_thm3a)));
  (LUB (\p. exists i. p = P i) LEADSTO q) Pr [fact2] by MATCH_MP_TAC, fact, hyp;
qed by ASM_REWRITE_TAC [REWRITE_RULE [ETA_AX] (MK_ABS LEADSTO_thm3c_lemma04)], fact2;
|miz})));;

(* Prove:
   !p1 p2 q Pr.
     (p1 LEADSTO q)Pr /\ (p2 LEADSTO q)Pr ==> ((p1 \/* p2) LEADSTO q)Pr
*)

(*
  To prove this we need some general lemmas about expressing two known
  relations as one relation:
*)

(*
  |- !p1 p2 s. (p1 \/* p2)s = LUB(\p. (p = p1) \/ (p = p2))s
*)
let LEADSTO_thm4_lemma1a = TAC_PROOF
  (([],
   (`!(p1:'a->bool) p2 s.
        (p1 \/* p2) s = (LUB (\p. (p = p1) \/ (p = p2))) s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:236:4:LEADSTO_thm4_lemma1a:0", {miz|!(p1 :'a->bool) p2 s.
    ((p1 :'a->bool) \/* p2) s =
    LUB (\p. (p = (p1 :'a->bool)) \/ (p = p2)) s [1]
proof
  let p1 p2 be 'a->bool;
  let s be 'a;
  p1 s ==> (?p. ((p = p1) \/ (p = p2)) /\ p s) [2]
  proof
    assume p1 s [3];
    ((p1 = p1) \/ (p1 = p2)) /\ p1 s [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p1:'a->bool")),3,4;
  p2 s ==> (?p. ((p = p1) \/ (p = p2)) /\ p s) [5]
  proof
    assume p2 s [6];
    ((p2 = p1) \/ (p2 = p2)) /\ p2 s [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p2:'a->bool")),6,7;
  p1 s \/ p2 s ==> (?p. ((p = p1) \/ (p = p2)) /\ p s) [8]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),2,5;
  !p. p s ==> (p = p1) ==> p1 s \/ p2 s [9]
  proof
    let p be 'a->bool;
    assume p s [10];
    assume p = p1 [11];
  qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [REWRITE_RULE [ASSUME (parse_term "(p:'a->bool) = p1")]
     (ASSUME (parse_term "(p:'a->bool) s"))]),11,10;
  !p. p s ==> (p = p2) ==> p1 s \/ p2 s [12]
  proof
    let p be 'a->bool;
    assume p s [13];
    assume p = p2 [14];
  qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [REWRITE_RULE [ASSUME (parse_term "(p:'a->bool) = p2")]
     (ASSUME (parse_term "(p:'a->bool) s"))]),14,13;
  (?p. ((p = p1) \/ (p = p2)) /\ p s) ==> p1 s \/ p2 s [15]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),9,12;
  p1 s \/ p2 s = (?p. ((p = p1) \/ (p = p2)) /\ p s) [16]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),8,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LUB; OR_def]),16;
|miz})));;

(*
  |- !p1 p2. p1 \/* p2 = LUB(\p. (p = p1) \/ (p = p2))
*)
let LEADSTO_thm4_lemma1 =
    (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:267:4:LEADSTO_thm4_lemma1:0" {miz|!(p1:'a->bool) p2. (p1 \/* p2 = LUB (\p. (p = p1) \/ (p = p2))) by GEN_ALL
  (REWRITE_RULE [ETA_AX]
     (MK_ABS (GEN `s:'a` (SPEC_ALL LEADSTO_thm4_lemma1a))));
|miz});;

(*
  |- !R p1 p2 q Pr.
    R p1 q Pr ==> R p2 q Pr ==> (!p. (\p. (p = p1) \/ (p = p2))p ==> R p q Pr)
*)
let LEADSTO_thm4_lemma2 = TAC_PROOF
  (([],
   (`!R (p1:'a->bool) p2 (q:'a->bool) (Pr:('a->'a)list).
      R p1 q Pr ==> R p2 q Pr ==>
       (!p. (\p. (p = p1) \/ (p = p2))p ==> R p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:276:4:LEADSTO_thm4_lemma2:0", {miz|!(R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 p2 q Pr.
    (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q Pr
    ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q Pr
    ==> (!p.
             (\p. (p = p1) \/ (p = p2)) p
             ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr) [1]
proof
  !p2 p1 p q (R :('a->bool)->('a->bool)->('a->'a)list->bool) Pr.
      (p = p1)
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr [2]
  proof
    let p2 p1 p q be 'a->bool;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume p = p1 [3];
    assume R p2 q Pr [4];
    assume R p1 q Pr [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
  !p2 p1 p q (R :('a->bool)->('a->bool)->('a->'a)list->bool) Pr.
      (p = p2)
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr [6]
  proof
    let p2 p1 p q be 'a->bool;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume p = p2 [7];
    assume R p2 q Pr [8];
    assume R p1 q Pr [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,7;
  !(R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 p2 q Pr.
      (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q Pr
      ==> (!p.
               (p = p1) \/ (p = p2)
               ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q
                   Pr) [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (BETA_TAC)),10;
|miz})));;

(*
  |- !R p1 p2 q Pr. R p1 q Pr ==> R p2 q Pr ==>
      (!p q P. (p = LUB P) /\ (!p. P p ==> R p q Pr) ==> R p q Pr)
           ==> R(p1 \/* p2) q Pr
*)
let LEADSTO_thm4_lemma3 = TAC_PROOF
  (([],
   (`!R (p1:'a->bool) p2 (q:'a->bool) (Pr:('a->'a)list).
     R p1 q Pr ==> R p2 q Pr ==>
       (!p q P. (p = LUB P) /\ (!p. P p ==> R p q Pr) ==> R p q Pr) ==>
          R (p1 \/* p2) q Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:290:4:LEADSTO_thm4_lemma3:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool) p1 p2 q Pr. (R p1 q Pr
==> R p2 q Pr
==> (forall p q P.
         (p = LUB P) /\ (forall p. P p ==> R p q Pr) ==> R p q Pr)
==> R (p1 \/* p2) q Pr)
proof
  let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let p1 p2 q be 'a->bool;
  let Pr be ('a->'a)list;
  assume R p1 q Pr [hyp];
  assume R p2 q Pr [hyp2];
  assume forall p q P. (p = LUB P) /\ (forall p. P p ==> R p q Pr) ==> R p q Pr [hyp3];
qed by ACCEPT_TAC
  (REWRITE_RULE
     [SYM (SPEC_ALL LEADSTO_thm4_lemma1);
     UNDISCH_ALL (SPEC_ALL LEADSTO_thm4_lemma2)]
     (SPECL
        [`(p1:'a->bool) \/* p2`;
        `q:'a->bool`;
        `\p:'a->bool. (p = p1) \/ (p = p2)`]
        (ASSUME
           `!p (q:'a->bool) (P:('a->bool)->bool). (p = LUB P) /\
                    (!p. P p ==> R p q Pr) ==> R p q (Pr:('a->'a)list)`))), hyp, hyp2, hyp3;
|miz})));;
(*
  Now Prove that the finite disjunction is satisfied
*)

(*
|- !p1 p2 q Pr.
      (p1 LEADSTO q)Pr /\ (p2 LEADSTO q)Pr ==> ((p1 \/* p2) LEADSTO q)Pr
*)
let LEADSTO_thm4 = prove_thm
  ("LEADSTO_thm4",
   (`!(p1:'a->bool) p2 q Pr.
        (p1 LEADSTO q)Pr /\ (p2 LEADSTO q)Pr ==>
            ((p1 \/* p2) LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:313:4:LEADSTO_thm4:0", {miz|!(p1 :'a->bool) p2 q Pr.
    ((p1 :'a->bool) LEADSTO q) Pr /\ (p2 LEADSTO q) Pr
    ==> ((p1 :'a->bool) \/* p2 LEADSTO q) Pr [1]
proof
  !R p1 p2 q Pr.
      (!(p :'a->bool) q.
           (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
           (!r.
                R (p :'a->bool) r Pr /\ R r q Pr
                ==> R (p :'a->bool) q Pr) /\
           (!P.
                ((p :'a->bool) = LUB P) /\
                (!(p :'a->bool).
                     (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                ==> R (p :'a->bool) q Pr))
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R p2 q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R p1 q Pr)
      ==> R (p1 \/* p2) q Pr [2]
  proof
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let p1 p2 q be 'a->bool;
    let Pr be ('a->'a)list;
    assume !p q.
               ((p ENSURES q) Pr ==> R p q Pr) /\
               (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
               (!P.
                    (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                    ==> R p q Pr) [3];
    assume !R.
               (!p q.
                    ((p ENSURES q) Pr ==> R p q Pr) /\
                    (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                    (!P.
                         (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                         ==> R p q Pr))
               ==> R p2 q Pr [4];
    assume !R.
               (!p q.
                    ((p ENSURES q) Pr ==> R p q Pr) /\
                    (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
                    (!P.
                         (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                         ==> R p q Pr))
               ==> R p1 q Pr [5];
    R p1 q Pr ==> R p2 q Pr ==> R (p1 \/* p2) q Pr [6]
    proof
      assume R p1 q Pr [7];
      assume R p2 q Pr [8];
      (!p q P. (p = LUB P) /\ (!p'. P p' ==> R p' q Pr) ==> R p q Pr)
      ==> R (p1 \/* p2) q Pr [9]
      proof
        assume !p q P.
                   (p = LUB P) /\ (!p'. P p' ==> R p' q Pr)
                   ==> R p q Pr [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ACCEPT_TAC (UNDISCH_ALL (SPEC_ALL LEADSTO_thm4_lemma3))),5,4,3,8,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (GEN (parse_term "p:'a->bool")
     (GEN (parse_term "q:'a->bool")
        (REWRITE_RULE [IN]
           (CONJUNCT2
              (CONJUNCT2
                 (SPEC_ALL
                    (ASSUME
                       (parse_term
                          "!(p:'a->bool) q.\n        ((p ENSURES q)Pr ==> R p q Pr) /\\\n        (!r. R p r Pr /\\ R r q Pr ==> R p q Pr) /\\\n        (!P. (p = LUB P) /\\ (!p'. p' In P ==> R p' q Pr) ==>\n            R p q Pr)"))))))))),5,4,3,8,7,9;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),5,4,3,6;
  !p1 p2 q Pr.
      (!R.
           (!(p :'a->bool) q.
                (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
                (!r.
                     R (p :'a->bool) r Pr /\ R r q Pr
                     ==> R (p :'a->bool) q Pr) /\
                (!P.
                     ((p :'a->bool) = LUB P) /\
                     (!(p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                     ==> R (p :'a->bool) q Pr))
           ==> R p1 q Pr) /\
      (!R.
           (!(p :'a->bool) q.
                (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
                (!r.
                     R (p :'a->bool) r Pr /\ R r q Pr
                     ==> R (p :'a->bool) q Pr) /\
                (!P.
                     ((p :'a->bool) = LUB P) /\
                     (!(p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                     ==> R (p :'a->bool) q Pr))
           ==> R p2 q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R (p1 \/* p2) q Pr) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEADSTO; LeadstoRel]),11;
|miz})));;

(*
   Prove:
      ((p ENSURES q)Pr \/
       (?r. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr) \/
       (?P. (p = (( ?* )  P)) /\ (!i. ((P i) LEADSTO q)Pr))) =
          (p LEADSTO q)Pr
*)
let LEADSTO_thm5_lemma1 = TAC_PROOF
  (([],
   `!(p:'a->bool) s. (p s = (\s. ?p'. (if (p = p') then T else F) /\ p' s)s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:339:4:LEADSTO_thm5_lemma1:0", {miz|!(p:'a->bool) s. (p s <=> (\s. exists p'. (if p = p' then true else false) /\ p' s) s)
proof
  let p be 'a->bool;
  let s be 'a;
  now [forward]
    assume p s [hyp];
    thus exists p'. (if p = p' then true else false) /\ p' s
    proof
      take p;
    qed by ASM_REWRITE_TAC [], hyp;
  end;
  (exists p'. (if p = p' then true else false) /\ p' s) ==> p s [backward]
  proof
    now [sufficient2]
      let p' be 'a->bool;
      assume if p = p' then true else false [hyp2];
      assume p' s [hyp3];
      thus p s
      proof
        (if p = p' then true else false) ==> p s [sufficient3]
        proof
          cases;
          suppose p = p' [case_hyp];
          qed by ASM_REWRITE_TAC [], hyp3, case_hyp;
          suppose ~(p = p') [case_hyp2];
          qed by REWRITE_TAC, case_hyp2;
        end;
      qed by MATCH_MP_TAC, sufficient3, hyp2;
    end;
  qed by REPEAT STRIP_TAC, sufficient2;
  p s <=> (exists p'. (if p = p' then true else false) /\ p' s) [sufficient] by EQ_TAC, forward, backward;
qed by BETA_TAC, sufficient;
|miz})));;

(*
   |- !p. p = (\s. ?p'. ((p = p') => T | F) /\ p' s)
*)
let LEADSTO_thm5_lemma2 = (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:357:4:LEADSTO_thm5_lemma2:0" {miz|!(p:'a->bool). (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) by GEN_ALL
  (REWRITE_RULE [ETA_AX]
     (MK_ABS (SPEC `p:'a->bool` LEADSTO_thm5_lemma1)));
|miz});;

let LEADSTO_thm5_lemma3 = TAC_PROOF
  (([],
   (`!(p:'a->bool) p'. (if (p = p') then T else F) = (p = p')`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:361:4:LEADSTO_thm5_lemma3:0", {miz|!(p:'a->bool) p'. ((if p = p' then true else false) <=> (p = p'))
proof
  let p p' be 'a->bool;
  cases;
  suppose p = p' [case_hyp];
  qed by REWRITE_TAC, case_hyp;
  suppose ~(p = p') [case_hyp2];
  qed by REWRITE_TAC, case_hyp2;
end;
|miz})));;


(*
  |- !p q Pr.
       (p ENSURES q)Pr \/
       (?r. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr) \/
       (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr))
      =
       (p LEADSTO q)Pr
*)
let LEADSTO_thm5 = prove_thm
  ("LEADSTO_thm5",
   (`!(p:'a->bool) q Pr.
      ((p ENSURES q) Pr \/
      (?r. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr) \/
      (?P:('a->bool)->bool. (p = LUB P) /\ (!p. (p In P) ==> (p LEADSTO q)Pr)))
     =
      (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:375:4:LEADSTO_thm5:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr \/
(exists r. (p LEADSTO r) Pr /\ (r LEADSTO q) Pr) \/
(exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) <=>
(p LEADSTO q) Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (p ENSURES q) Pr \/
  (exists r. (p LEADSTO r) Pr /\ (r LEADSTO q) Pr) \/
  (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
  ==> (p LEADSTO q) Pr [forward]
  proof
    now [branch]
      assume (p ENSURES q) Pr [hyp];
      thus (p LEADSTO q) Pr by ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO_thm0)), hyp;
    end;
    now [branch2]
      let r be 'a->bool;
      assume (p LEADSTO r) Pr [hyp2];
      assume (r LEADSTO q) Pr [hyp3];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm1, hyp2, hyp3;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp4];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp5];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp4, hyp5;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  now [backward]
    assume (p LEADSTO q) Pr [hyp6];
    thus (p ENSURES q) Pr \/
    (exists r. (p LEADSTO r) Pr /\ (r LEADSTO q) Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
    proof
      exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr) [sufficient2]
      proof
        take \p'. if p = p' then true else false;
        (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
        (forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr) [sufficient3]
        proof
          thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp6;
          thus forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr
          proof
            let p' be 'a->bool;
            (p = p') ==> (p' LEADSTO q) Pr [sufficient4]
            proof
              assume p = p' [hyp7];
            qed by ACCEPT_TAC
              (REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
                 (ASSUME `((p:'a->bool) LEADSTO q)Pr`)), hyp6, hyp7;
          qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient4;
        end;
      qed by REWRITE_TAC [LUB; IN], sufficient3;
      (exists r. (p LEADSTO r) Pr /\ (r LEADSTO q) Pr) \/
      (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) [sufficient] by DISJ2_TAC, hyp6, sufficient2;
    qed by DISJ2_TAC, hyp6, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
   Prove:
      ((p ENSURES q)Pr \/
       (?r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr) \/
       (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr))
      =
       (p LEADSTO q)Pr
*)
let LEADSTO_thm6 = prove_thm
  ("LEADSTO_thm6",
   (`!(p:'a->bool) q Pr.
       ((p ENSURES q) Pr \/
        (?r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr) \/
        (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr)))
      =
        (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:421:4:LEADSTO_thm6:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr \/
(exists r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
(exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) <=>
(p LEADSTO q) Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (p ENSURES q) Pr \/
  (exists r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
  (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
  ==> (p LEADSTO q) Pr [forward]
  proof
    now [branch]
      assume (p ENSURES q) Pr [hyp];
      thus (p LEADSTO q) Pr by ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO_thm0)), hyp;
    end;
    now [branch2]
      let r be 'a->bool;
      assume (p ENSURES r) Pr [hyp2];
      assume (r LEADSTO q) Pr [hyp3];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm2, hyp2, hyp3;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp4];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp5];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp4, hyp5;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  now [backward]
    assume (p LEADSTO q) Pr [hyp6];
    thus (p ENSURES q) Pr \/
    (exists r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
    proof
      exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr) [sufficient2]
      proof
        take \p'. if p = p' then true else false;
        (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
        (forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr) [sufficient3]
        proof
          thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp6;
          thus forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr
          proof
            let p' be 'a->bool;
            (p = p') ==> (p' LEADSTO q) Pr [sufficient4]
            proof
              assume p = p' [hyp7];
            qed by ACCEPT_TAC
              (REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
                 (ASSUME `((p:'a->bool) LEADSTO q)Pr`)), hyp6, hyp7;
          qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient4;
        end;
      qed by REWRITE_TAC [LUB; IN], sufficient3;
      (exists r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
      (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) [sufficient] by DISJ2_TAC, hyp6, sufficient2;
    qed by DISJ2_TAC, hyp6, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
   Prove:
      ((p ENSURES q)Pr \/
       (?r. (p ENSURES r)Pr /\ (r ENSURES q)Pr) \/
       (?P. (p = (( ?* )  P)) /\ (!i. ((P i) LEADSTO q)Pr))) =
          (p LEADSTO q)Pr
*)
let LEADSTO_thm7 = prove_thm
  ("LEADSTO_thm7",
   (`!(p:'a->bool) q Pr.
       ((p ENSURES q) Pr \/
        (?r. (p ENSURES r)Pr /\ (r ENSURES q)Pr) \/
        (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr))) =
           (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:466:4:LEADSTO_thm7:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr \/
(exists r. (p ENSURES r) Pr /\ (r ENSURES q) Pr) \/
(exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) <=>
(p LEADSTO q) Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (p ENSURES q) Pr \/
  (exists r. (p ENSURES r) Pr /\ (r ENSURES q) Pr) \/
  (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
  ==> (p LEADSTO q) Pr [forward]
  proof
    now [branch]
      assume (p ENSURES q) Pr [hyp];
      thus (p LEADSTO q) Pr by ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO_thm0)), hyp;
    end;
    now [branch2]
      let r be 'a->bool;
      assume (p ENSURES r) Pr [hyp2];
      assume (r ENSURES q) Pr [hyp3];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm2a, hyp2, hyp3;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp4];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp5];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp4, hyp5;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  now [backward]
    assume (p LEADSTO q) Pr [hyp6];
    thus (p ENSURES q) Pr \/
    (exists r. (p ENSURES r) Pr /\ (r ENSURES q) Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
    proof
      exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr) [sufficient2]
      proof
        take \p'. if p = p' then true else false;
        (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
        (forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr) [sufficient3]
        proof
          thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp6;
          thus forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr
          proof
            let p' be 'a->bool;
            (p = p') ==> (p' LEADSTO q) Pr [sufficient4]
            proof
              assume p = p' [hyp7];
            qed by ACCEPT_TAC
              (REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
                 (ASSUME `((p:'a->bool) LEADSTO q)Pr`)), hyp6, hyp7;
          qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient4;
        end;
      qed by REWRITE_TAC [LUB; IN], sufficient3;
      (exists r. (p ENSURES r) Pr /\ (r ENSURES q) Pr) \/
      (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) [sufficient] by DISJ2_TAC, hyp6, sufficient2;
    qed by DISJ2_TAC, hyp6, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
   Prove:
      ((p ENSURES q)Pr \/
      (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr)) =
          (p LEADSTO q)Pr
*)
let LEADSTO_thm8 = prove_thm
  ("LEADSTO_thm8",
   (`!(p:'a->bool) q Pr.
       ((p ENSURES q) Pr \/
        (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr)))
      =
        (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:509:4:LEADSTO_thm8:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr \/
(exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) <=>
(p LEADSTO q) Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (p ENSURES q) Pr \/
  (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
  ==> (p LEADSTO q) Pr [forward]
  proof
    now [first]
      assume (p ENSURES q) Pr [hyp];
      thus (p LEADSTO q) Pr by ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO_thm0)), hyp;
    end;
    now [second]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp2];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp3];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp2, hyp3;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  now [backward]
    assume (p LEADSTO q) Pr [hyp4];
    thus (p ENSURES q) Pr \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
    proof
      exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr) [sufficient]
      proof
        take \p'. if p = p' then true else false;
        (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
        (forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr) [sufficient2]
        proof
          thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp4;
          thus forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr
          proof
            let p' be 'a->bool;
            (p = p') ==> (p' LEADSTO q) Pr [sufficient3]
            proof
              assume p = p' [hyp5];
            qed by ACCEPT_TAC
              (REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
                 (ASSUME `((p:'a->bool) LEADSTO q)Pr`)), hyp4, hyp5;
          qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient3;
        end;
      qed by REWRITE_TAC [LUB; IN], sufficient2;
    qed by DISJ2_TAC, hyp4, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
   Prove:
     (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr)) = (p LEADSTO q)Pr
*)
let LEADSTO_thm9 = prove_thm
  ("LEADSTO_thm9",
   (`!(p:'a->bool) q Pr.
      (?P. (p = LUB P) /\
       (!p. p In P ==> (p LEADSTO q)Pr)) = (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:548:4:LEADSTO_thm9:0", {miz|!(p:'a->bool) q Pr. ((exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) <=>
(p LEADSTO q) Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
  ==> (p LEADSTO q) Pr [forward]
  proof
    now [sufficient]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp2];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp, hyp2;
    end;
  qed by REPEAT STRIP_TAC, sufficient;
  now [backward]
    assume (p LEADSTO q) Pr [hyp3];
    thus exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)
    proof
      take \p'. if p = p' then true else false;
      (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
      (forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr) [sufficient2]
      proof
        thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp3;
        thus forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr
        proof
          let p' be 'a->bool;
          (p = p') ==> (p' LEADSTO q) Pr [sufficient3]
          proof
            assume p = p' [hyp4];
          qed by ACCEPT_TAC
            (REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
               (ASSUME `((p:'a->bool) LEADSTO q)Pr`)), hyp3, hyp4;
        qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient3;
      end;
    qed by REWRITE_TAC [LUB; IN], sufficient2;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(* Prove:

  !P Q Pr. (P LEADSTO Q) [] = false

*)

(*
   Theorem LEADSTO_thm10 does Not hold for the generalised disjunctive
   rule, since:

     (!P. (p = LUB P) /\ (!p'. p' In P ==> F) ==> F))

   is only satisfied when P is non-empty

let LEADSTO_thm10 = prove_thm
  ("LEADSTO_thm10",
   (`!(p:'a->bool) q. (p LEADSTO q) [] = F`),
   REPEAT GEN_TAC THEN
   REWRITE_TAC [LEADSTO;LeadstoRel] THEN
   CONV_TAC NOT_FORALL_CONV THEN
   EXISTS_TAC (`\(p:'a->bool) (q:'a->bool) (Pr:('a->'a)list). F`) THEN
   BETA_TAC THEN
   REWRITE_TAC [ENSURES_thm0] THEN
   REPEAT GEN_TAC THEN
   REWRITE_TAC [DE_MORGAN_THM] THEN
   REWRITE_TAC [GEN_ALL (SYM (SPEC_ALL IMP_DISJ_THM))] THEN
   REWRITE_TAC [In,LUB] THEN
   STRIP_TAC THEN
   CONV_TAC NOT_FORALL_CONV THEN
   REWRITE_TAC [] THEN

   ...

*)

(*
   Prove:
       (?r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr) = (p LEADSTO q)Pr
*)
let LEADSTO_thm11 = prove_thm
  ("LEADSTO_thm11",
   (`!(p:'a->bool) q st Pr.
        (?r. (p ENSURES r)(CONS st Pr) /\ (r LEADSTO q)(CONS st Pr)) =
            (p LEADSTO q)(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:615:4:LEADSTO_thm11:0", {miz|!(p:'a->bool) q st Pr. ((exists r. (p ENSURES r) (CONS st Pr) /\ (r LEADSTO q) (CONS st Pr)) <=>
(p LEADSTO q) (CONS st Pr))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  (exists r. (p ENSURES r) (CONS st Pr) /\ (r LEADSTO q) (CONS st Pr))
  ==> (p LEADSTO q) (CONS st Pr) [forward]
  proof
    now [sufficient]
      let r be 'a->bool;
      assume (p ENSURES r) (CONS st Pr) [hyp];
      assume (r LEADSTO q) (CONS st Pr) [hyp2];
      thus (p LEADSTO q) (CONS st Pr) by IMP_RES_TAC LEADSTO_thm2, hyp, hyp2;
    end;
  qed by REPEAT STRIP_TAC, sufficient;
  now [backward]
    assume (p LEADSTO q) (CONS st Pr) [hyp3];
    thus exists r. (p ENSURES r) (CONS st Pr) /\ (r LEADSTO q) (CONS st Pr)
    proof
      take p;
    qed by ASM_REWRITE_TAC [ENSURES_thm1], hyp3;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;


(* Prove:
  !P Pr. (P LEADSTO P) (CONS st Pr)
*)
let LEADSTO_thm12 = prove_thm
  ("LEADSTO_thm12",
   (`!(p:'a->bool) st Pr. (p LEADSTO p) (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:634:4:LEADSTO_thm12:0", {miz|!(p:'a->bool) st Pr. ((p LEADSTO p) (CONS st Pr))
proof
  let p be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  (p ENSURES p) (CONS st Pr) \/
  (exists r. (p LEADSTO r) (CONS st Pr) /\ (r LEADSTO p) (CONS st Pr)) \/
  (exists P.
       (p = LUB P) /\
       (forall p'. p' In P ==> (p' LEADSTO p) (CONS st Pr))) [sufficient] by (DISJ1_TAC THEN REWRITE_TAC [ENSURES_thm1]);
qed by ONCE_REWRITE_TAC [SYM (SPEC_ALL LEADSTO_thm5)], sufficient;
|miz})));;

(*
   Prove:
       (?r. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr) = (p LEADSTO q)Pr
*)
let LEADSTO_thm13 = prove_thm
  ("LEADSTO_thm13",
   (`!(p:'a->bool) q st Pr.
        (?r. (p LEADSTO r)(CONS st Pr) /\ (r LEADSTO q)(CONS st Pr))
      = (p LEADSTO q)(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:646:4:LEADSTO_thm13:0", {miz|!(p:'a->bool) q st Pr. ((exists r. (p LEADSTO r) (CONS st Pr) /\ (r LEADSTO q) (CONS st Pr)) <=>
(p LEADSTO q) (CONS st Pr))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  (exists r. (p LEADSTO r) (CONS st Pr) /\ (r LEADSTO q) (CONS st Pr))
  ==> (p LEADSTO q) (CONS st Pr) [forward]
  proof
    now [sufficient]
      let r be 'a->bool;
      assume (p LEADSTO r) (CONS st Pr) [hyp];
      assume (r LEADSTO q) (CONS st Pr) [hyp2];
      thus (p LEADSTO q) (CONS st Pr) by IMP_RES_TAC LEADSTO_thm1, hyp, hyp2;
    end;
  qed by REPEAT STRIP_TAC, sufficient;
  now [backward]
    assume (p LEADSTO q) (CONS st Pr) [hyp3];
    thus exists r. (p LEADSTO r) (CONS st Pr) /\ (r LEADSTO q) (CONS st Pr)
    proof
      take p;
    qed by ASM_REWRITE_TAC [LEADSTO_thm12], hyp3;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
   Prove:
       (?r. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr) =
       (?r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr)
*)
let LEADSTO_thm14 = prove_thm
  ("LEADSTO_thm14",
   (`!(p:'a->bool) q st Pr.
        (?r. (p LEADSTO r)(CONS st Pr) /\ (r LEADSTO q)(CONS st Pr))
      =
        (?r. (p ENSURES r)(CONS st Pr) /\ (r LEADSTO q)(CONS st Pr))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:666:4:LEADSTO_thm14:0", {miz|!(p:'a->bool) q st Pr. ((exists r. (p LEADSTO r) (CONS st Pr) /\ (r LEADSTO q) (CONS st Pr)) <=>
(exists r. (p ENSURES r) (CONS st Pr) /\ (r LEADSTO q) (CONS st Pr)))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
qed by REWRITE_TAC [LEADSTO_thm11; LEADSTO_thm13];
|miz})));;

(*
   Prove:
    |- !p q Pr.
        (p ENSURES q)Pr \/
        (!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr) \/
        (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr))
      =
        (p LEADSTO q)Pr
*)
let LEADSTO_thm15 = prove_thm
  ("LEADSTO_thm15",
   (`!(p:'a->bool) q Pr.
       ((p ENSURES q) Pr \/
        (!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr) \/
        (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr))) =
           (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:684:4:LEADSTO_thm15:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr \/
(forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
(exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) <=>
(p LEADSTO q) Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (p ENSURES q) Pr \/
  (forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
  (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
  ==> (p LEADSTO q) Pr [forward]
  proof
    now [branch]
      assume (p ENSURES q) Pr [hyp];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm0, hyp;
    end;
    now [branch2]
      assume forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr [hyp2];
      thus (p LEADSTO q) Pr by ACCEPT_TAC
        (MP (SPEC_ALL LEADSTO_thm2)
           (SPEC_ALL
              (ASSUME
                 `!r:'a->bool. (p ENSURES r)Pr /\ (r LEADSTO q)Pr`))), hyp2;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp3];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp4];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp3, hyp4;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  now [backward]
    assume (p LEADSTO q) Pr [hyp5];
    thus (p ENSURES q) Pr \/
    (forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
    proof
      exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr) [sufficient2]
      proof
        take \p'. if p = p' then true else false;
        (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
        (forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr) [sufficient3]
        proof
          thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp5;
          thus forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr
          proof
            let p' be 'a->bool;
            (p = p') ==> (p' LEADSTO q) Pr [sufficient4]
            proof
              assume p = p' [hyp6];
            qed by ACCEPT_TAC
              (REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
                 (ASSUME `((p:'a->bool) LEADSTO q)Pr`)), hyp5, hyp6;
          qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient4;
        end;
      qed by REWRITE_TAC [LUB; IN], sufficient3;
      (forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
      (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) [sufficient] by DISJ2_TAC, hyp5, sufficient2;
    qed by DISJ2_TAC, hyp5, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
   Prove:
    |- !p q Pr.
        (!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr) \/
        (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr))
       =
        (p LEADSTO q)Pr
*)
let LEADSTO_thm16 = prove_thm
  ("LEADSTO_thm16",
   (`!(p:'a->bool) q Pr.
       ((!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr) \/
       (?P. (p = LUB P) /\ (!p. p In P ==> (p LEADSTO q)Pr))) =
           (p LEADSTO q)Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:727:4:LEADSTO_thm16:0", {miz|!(p:'a->bool) q Pr. ((forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
(exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr)) <=>
(p LEADSTO q) Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
  (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
  ==> (p LEADSTO q) Pr [forward]
  proof
    now [first]
      assume forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr [hyp];
      thus (p LEADSTO q) Pr by ACCEPT_TAC
        (MP (SPEC_ALL LEADSTO_thm2)
           (SPEC_ALL
              (ASSUME
                 `!r:'a->bool. (p ENSURES r)Pr /\ (r LEADSTO q)Pr`))), hyp;
    end;
    now [second]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp2];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp3];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp2, hyp3;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  now [backward]
    assume (p LEADSTO q) Pr [hyp4];
    thus (forall r. (p ENSURES r) Pr /\ (r LEADSTO q) Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr))
    proof
      exists P. (p = LUB P) /\ (forall p. p In P ==> (p LEADSTO q) Pr) [sufficient]
      proof
        take \p'. if p = p' then true else false;
        (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
        (forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr) [sufficient2]
        proof
          thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp4;
          thus forall p'. (if p = p' then true else false) ==> (p' LEADSTO q) Pr
          proof
            let p' be 'a->bool;
            (p = p') ==> (p' LEADSTO q) Pr [sufficient3]
            proof
              assume p = p' [hyp5];
            qed by ACCEPT_TAC
              (REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
                 (ASSUME `((p:'a->bool) LEADSTO q)Pr`)), hyp4, hyp5;
          qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient3;
        end;
      qed by REWRITE_TAC [LUB; IN], sufficient2;
    qed by DISJ2_TAC, hyp4, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;


(*
  Finally prove one of the used LEADSTO induction principles in CM88:

|- !X p q Pr.

    (!p q.

      ((p ENSURES q)Pr ==> X p q Pr)

     /\

      (!r.
        (p LEADSTO r)Pr /\ ((p LEADSTO r)Pr ==> X p r Pr) /\
        (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)

           ==> (p LEADSTO q)Pr ==> X p q Pr)

     /\

      (!P.
        (!p. p In P ==> (p LEADSTO q)Pr) /\
        (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)

           ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))

    ==> (p LEADSTO q)Pr ==> X p q Pr

*)

let STRUCT_lemma0 = TAC_PROOF
  (([],
   (` (!p:'a->bool. p In P ==>
          (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr))
       =
        ((!p. p In P ==> (p LEADSTO q)Pr) /\
         (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:788:4:STRUCT_lemma0:0", {miz|parameter P be ('a->bool)->bool;
parameter X be ('a->bool)->('a->bool)->('a->'a)list->bool;
parameter q be 'a->bool;
parameter Pr be ('a->'a)list;
(forall p.
     p In P ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) <=>
(forall p. p In P ==> (p LEADSTO q) Pr) /\
(forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
proof
  (forall p.
       p In P ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr))
  ==> (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr) [forward]
  proof
    now [first]
      let p be 'a->bool;
      assume forall p.
          p In P ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr) [hyp];
      assume p In P [hyp2];
      thus (p LEADSTO q) Pr by RES_TAC, hyp, hyp2;
    end;
    now [second]
      let p be 'a->bool;
      assume forall p.
          p In P ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr) [hyp3];
      assume p In P [hyp4];
      assume (p LEADSTO q) Pr [hyp5];
      thus X p q Pr by RES_TAC, hyp3, hyp4, hyp5;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (forall p. p In P ==> (p LEADSTO q) Pr) /\
  (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
  ==> (forall p.
           p In P ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) [backward]
  proof
    now [first2]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp6];
      assume forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr [hyp7];
      assume p In P [hyp8];
      thus (p LEADSTO q) Pr by RES_TAC, hyp6, hyp7, hyp8;
    end;
    now [second2]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp9];
      assume forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr [hyp10];
      assume p In P [hyp11];
      assume (p LEADSTO q) Pr [hyp12];
      thus X p q Pr by RES_TAC, hyp9, hyp10, hyp11, hyp12;
    end;
  qed by REPEAT STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz})));;


let STRUCT_lemma00 = TAC_PROOF
  (([],
   (`!X Pr.
      (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r.
          (p LEADSTO r)Pr /\ ((p LEADSTO r)Pr ==> X p r Pr) /\
          (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)
             ==> (p LEADSTO q)Pr ==> X p q Pr) /\
        (!P.
          (!p. p In P ==> (p LEADSTO q)Pr) /\
          (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)
             ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))
     =
      (!p q.
         ((p ENSURES q)Pr ==>
          (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr)) /\
         (!r.
           ((p LEADSTO r)Pr /\ ((p LEADSTO r)Pr ==> X p r Pr)) /\
           (r LEADSTO q)Pr /\
           ((r LEADSTO q)Pr ==> X r q Pr) ==>
           (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr)) /\
         (!P.
           (p = LUB P) /\
           (!p'.
             p' In P ==> (p' LEADSTO q)Pr /\ ((p' LEADSTO q)Pr ==> X p' q Pr))
                ==> (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr)))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:800:4:STRUCT_lemma00:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\
          ((p LEADSTO r) Pr ==> X p r Pr) /\
          (r LEADSTO q) Pr /\
          ((r LEADSTO q) Pr ==> X r q Pr)
          ==> (p LEADSTO q) Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
          ==> (LUB P LEADSTO q) Pr
          ==> X (LUB P) q Pr)) <=>
(forall p q.
     ((p ENSURES q) Pr
      ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
     (forall r.
          ((p LEADSTO r) Pr /\ ((p LEADSTO r) Pr ==> X p r Pr)) /\
          (r LEADSTO q) Pr /\
          ((r LEADSTO q) Pr ==> X r q Pr)
          ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
     (forall P.
          (p = LUB P) /\
          (forall p'.
               p' In P
               ==> (p' LEADSTO q) Pr /\
                   ((p' LEADSTO q) Pr ==> X p' q Pr))
          ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr))))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\
            ((p LEADSTO r) Pr ==> X p r Pr) /\
            (r LEADSTO q) Pr /\
            ((r LEADSTO q) Pr ==> X r q Pr)
            ==> (p LEADSTO q) Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
            ==> (LUB P LEADSTO q) Pr
            ==> X (LUB P) q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr
            ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
           (forall r.
                ((p LEADSTO r) Pr /\ ((p LEADSTO r) Pr ==> X p r Pr)) /\
                (r LEADSTO q) Pr /\
                ((r LEADSTO q) Pr ==> X r q Pr)
                ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
           (forall P.
                (p = LUB P) /\
                (forall p'.
                     p' In P
                     ==> (p' LEADSTO q) Pr /\
                         ((p' LEADSTO q) Pr ==> X p' q Pr))
                ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr))) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\
               ((p LEADSTO r) Pr ==> X p r Pr) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm0, hyp, hyp2;
    end;
    now [branch2]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\
               ((p LEADSTO r) Pr ==> X p r Pr) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp3];
      assume (p ENSURES q) Pr [hyp4];
      assume (p LEADSTO q) Pr [hyp5];
      thus X p q Pr by RES_TAC, hyp3, hyp4, hyp5;
    end;
    now [branch3]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\
               ((p LEADSTO r) Pr ==> X p r Pr) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp6];
      assume (p LEADSTO r) Pr [hyp7];
      assume (p LEADSTO r) Pr ==> X p r Pr [hyp8];
      assume (r LEADSTO q) Pr [hyp9];
      assume (r LEADSTO q) Pr ==> X r q Pr [hyp10];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm1, hyp6, hyp7, hyp8, hyp9, hyp10;
    end;
    now [branch4]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\
               ((p LEADSTO r) Pr ==> X p r Pr) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp11];
      assume (p LEADSTO r) Pr [hyp12];
      assume (p LEADSTO r) Pr ==> X p r Pr [hyp13];
      assume (r LEADSTO q) Pr [hyp14];
      assume (r LEADSTO q) Pr ==> X r q Pr [hyp15];
      assume (p LEADSTO q) Pr [hyp16];
      thus X p q Pr by RES_TAC, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16;
    end;
    now [branch5]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\
               ((p LEADSTO r) Pr ==> X p r Pr) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp17];
      assume p = LUB P [hyp18];
      assume forall p'.
          p' In P ==> (p' LEADSTO q) Pr /\ ((p' LEADSTO q) Pr ==> X p' q Pr) [hyp19];
      thus (p LEADSTO q) Pr
      proof
        now [sufficient]
          assume forall p. p In P ==> (p LEADSTO q) Pr [hyp20];
          assume forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr [hyp21];
          thus (p LEADSTO q) Pr
          proof
            (LUB P LEADSTO q) Pr [fact] by (IMP_RES_TAC LEADSTO_thm3a THEN FIRST_ASSUM ACCEPT_TAC), hyp17, hyp18, hyp19, hyp20, hyp21;
            ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
            ==> (forall q'.
                     (q LEADSTO q') Pr
                     ==> ((q LEADSTO q') Pr ==> X q q' Pr)
                     ==> (LUB P LEADSTO q') Pr
                     ==> X (LUB P) q' Pr) [fact2] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp17, hyp18, hyp19, hyp20, hyp21, fact;
            ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
            ==> (forall q'.
                     ((q LEADSTO q') Pr ==> X q q' Pr)
                     ==> (q LEADSTO q') Pr
                     ==> (LUB P LEADSTO q') Pr
                     ==> X (LUB P) q' Pr) [fact3] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp17, hyp18, hyp19, hyp20, hyp21, fact;
            forall q'.
                (q LEADSTO q') Pr
                ==> ((q LEADSTO q') Pr ==> X q q' Pr)
                ==> ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
                ==> (LUB P LEADSTO q') Pr
                ==> X (LUB P) q' Pr [fact4] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp17, hyp18, hyp19, hyp20, hyp21, fact;
            forall q'.
                ((q LEADSTO q') Pr ==> X q q' Pr)
                ==> (q LEADSTO q') Pr
                ==> ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
                ==> (LUB P LEADSTO q') Pr
                ==> X (LUB P) q' Pr [fact5] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp17, hyp18, hyp19, hyp20, hyp21, fact;
            ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
            ==> (forall p.
                     ((p LEADSTO LUB P) Pr ==> X p (LUB P) Pr)
                     ==> (p LEADSTO LUB P) Pr
                     ==> (p LEADSTO q) Pr
                     ==> X p q Pr) [fact6] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp17, hyp18, hyp19, hyp20, hyp21, fact;
            X (LUB P) q Pr [fact7] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp17, hyp18, hyp19, hyp20, hyp21, fact;
          qed by ASM_REWRITE_TAC [], hyp17, hyp18, hyp19, hyp20, hyp21, fact, fact2, fact3, fact4, fact5, fact6, fact7;
        end;
      qed by IMP_RES_TAC STRUCT_lemma0, hyp17, hyp18, hyp19, sufficient;
    end;
    now [branch6]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\
               ((p LEADSTO r) Pr ==> X p r Pr) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp22];
      assume p = LUB P [hyp23];
      assume forall p'.
          p' In P ==> (p' LEADSTO q) Pr /\ ((p' LEADSTO q) Pr ==> X p' q Pr) [hyp24];
      assume (p LEADSTO q) Pr [hyp25];
      thus X p q Pr
      proof
        now [sufficient2]
          assume forall p. p In P ==> (p LEADSTO q) Pr [hyp26];
          assume forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr [hyp27];
          thus X p q Pr
          proof
            (LUB P LEADSTO q) Pr [fact8] by (IMP_RES_TAC LEADSTO_thm3a THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27;
            ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
            ==> (forall q'.
                     (q LEADSTO q') Pr
                     ==> ((q LEADSTO q') Pr ==> X q q' Pr)
                     ==> (LUB P LEADSTO q') Pr
                     ==> X (LUB P) q' Pr) [fact9] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            ((p LEADSTO q) Pr ==> X p q Pr)
            ==> (forall q'.
                     (q LEADSTO q') Pr
                     ==> ((q LEADSTO q') Pr ==> X q q' Pr)
                     ==> (p LEADSTO q') Pr
                     ==> X p q' Pr) [fact10] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
            ==> (forall q'.
                     ((q LEADSTO q') Pr ==> X q q' Pr)
                     ==> (q LEADSTO q') Pr
                     ==> (LUB P LEADSTO q') Pr
                     ==> X (LUB P) q' Pr) [fact11] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            ((p LEADSTO q) Pr ==> X p q Pr)
            ==> (forall q'.
                     ((q LEADSTO q') Pr ==> X q q' Pr)
                     ==> (q LEADSTO q') Pr
                     ==> (p LEADSTO q') Pr
                     ==> X p q' Pr) [fact12] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            forall q'.
                (q LEADSTO q') Pr
                ==> ((q LEADSTO q') Pr ==> X q q' Pr)
                ==> ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
                ==> (LUB P LEADSTO q') Pr
                ==> X (LUB P) q' Pr [fact13] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            forall q'.
                (q LEADSTO q') Pr
                ==> ((q LEADSTO q') Pr ==> X q q' Pr)
                ==> ((p LEADSTO q) Pr ==> X p q Pr)
                ==> (p LEADSTO q') Pr
                ==> X p q' Pr [fact14] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            forall q'.
                ((q LEADSTO q') Pr ==> X q q' Pr)
                ==> (q LEADSTO q') Pr
                ==> ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
                ==> (LUB P LEADSTO q') Pr
                ==> X (LUB P) q' Pr [fact15] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            forall q'.
                ((q LEADSTO q') Pr ==> X q q' Pr)
                ==> (q LEADSTO q') Pr
                ==> ((p LEADSTO q) Pr ==> X p q Pr)
                ==> (p LEADSTO q') Pr
                ==> X p q' Pr [fact16] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            ((LUB P LEADSTO q) Pr ==> X (LUB P) q Pr)
            ==> (forall p.
                     ((p LEADSTO LUB P) Pr ==> X p (LUB P) Pr)
                     ==> (p LEADSTO LUB P) Pr
                     ==> (p LEADSTO q) Pr
                     ==> X p q Pr) [fact17] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            ((p LEADSTO q) Pr ==> X p q Pr)
            ==> (forall p'.
                     ((p' LEADSTO p) Pr ==> X p' p Pr)
                     ==> (p' LEADSTO p) Pr
                     ==> (p' LEADSTO q) Pr
                     ==> X p' q Pr) [fact18] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
            X (LUB P) q Pr [fact19] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8;
          qed by ASM_REWRITE_TAC [], hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, fact8, fact9, fact10, fact11, fact12, fact13, fact14, fact15, fact16, fact17, fact18, fact19;
        end;
      qed by IMP_RES_TAC STRUCT_lemma0, hyp22, hyp23, hyp24, hyp25, sufficient2;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
  (forall p q.
       ((p ENSURES q) Pr
        ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
       (forall r.
            ((p LEADSTO r) Pr /\ ((p LEADSTO r) Pr ==> X p r Pr)) /\
            (r LEADSTO q) Pr /\
            ((r LEADSTO q) Pr ==> X r q Pr)
            ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
       (forall P.
            (p = LUB P) /\
            (forall p'.
                 p' In P
                 ==> (p' LEADSTO q) Pr /\
                     ((p' LEADSTO q) Pr ==> X p' q Pr))
            ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p LEADSTO r) Pr /\
                ((p LEADSTO r) Pr ==> X p r Pr) /\
                (r LEADSTO q) Pr /\
                ((r LEADSTO q) Pr ==> X r q Pr)
                ==> (p LEADSTO q) Pr
                ==> X p q Pr) /\
           (forall P.
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
                ==> (LUB P LEADSTO q) Pr
                ==> X (LUB P) q Pr)) [backward]
  proof
    now [branch7]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
          (forall r.
               ((p LEADSTO r) Pr /\ ((p LEADSTO r) Pr ==> X p r Pr)) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
          (forall P.
               (p = LUB P) /\
               (forall p'.
                    p' In P
                    ==> (p' LEADSTO q) Pr /\
                        ((p' LEADSTO q) Pr ==> X p' q Pr))
               ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) [hyp28];
      assume (p ENSURES q) Pr [hyp29];
      thus X p q Pr by RES_TAC, hyp28, hyp29;
    end;
    now [branch8]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
          (forall r.
               ((p LEADSTO r) Pr /\ ((p LEADSTO r) Pr ==> X p r Pr)) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
          (forall P.
               (p = LUB P) /\
               (forall p'.
                    p' In P
                    ==> (p' LEADSTO q) Pr /\
                        ((p' LEADSTO q) Pr ==> X p' q Pr))
               ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) [hyp30];
      assume (p LEADSTO r) Pr [hyp31];
      assume (p LEADSTO r) Pr ==> X p r Pr [hyp32];
      assume (r LEADSTO q) Pr [hyp33];
      assume (r LEADSTO q) Pr ==> X r q Pr [hyp34];
      assume (p LEADSTO q) Pr [hyp35];
      thus X p q Pr by RES_TAC, hyp30, hyp31, hyp32, hyp33, hyp34, hyp35;
    end;
    now [branch9]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
          (forall r.
               ((p LEADSTO r) Pr /\ ((p LEADSTO r) Pr ==> X p r Pr)) /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) /\
          (forall P.
               (p = LUB P) /\
               (forall p'.
                    p' In P
                    ==> (p' LEADSTO q) Pr /\
                        ((p' LEADSTO q) Pr ==> X p' q Pr))
               ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr)) [hyp36];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp37];
      assume forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr [hyp38];
      assume (LUB P LEADSTO q) Pr [hyp39];
      thus X (LUB P) q Pr
      proof
        forall p.
            p In P ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr) [fact20] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL STRUCT_lemma0)]
             (CONJ (ASSUME `!p:'a->bool. p In P ==> (p LEADSTO q)Pr`)
                (ASSUME
                   `!p:'a->bool. p In P ==> (p LEADSTO q)Pr ==> X p q Pr`))), hyp38, hyp37;
      qed by ACCEPT_TAC
        (REWRITE_RULE [ASSUME `((LUB P) LEADSTO (q:'a->bool))Pr`]
           (SPEC `LUB (P:('a->bool)->bool)`
              (GEN_ALL
                 (REWRITE_RULE
                    [ASSUME
                       `!p:'a->bool. p In P ==> (p LEADSTO q)Pr /\
                                           ((p LEADSTO q)Pr ==> X p q Pr)`]
                    (SPEC_ALL
                       (CONJUNCT2
                          (CONJUNCT2
                             (SPEC_ALL
                                (ASSUME
                                   `!(p:'a->bool) q.
                     ((p ENSURES q)Pr ==>
                     (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr)) /\
                     (!r.
                       ((p LEADSTO r)Pr /\ ((p LEADSTO r)Pr ==> X p r Pr)) /\
                        (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr) ==>
                           (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr)) /\
                     (!P. (p = LUB P) /\
                        (!p'. p' In P ==>
                           (p' LEADSTO q)Pr /\ ((p' LEADSTO q)Pr ==> X p' q Pr)) ==>
                    (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr))`))))))))), hyp36, hyp37, hyp38, hyp39, fact20;
    end;
  qed by REPEAT STRIP_TAC, branch7, branch8, branch9;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  The induction theorem:
*)
let LEADSTO_thm17 = prove_thm
  ("LEADSTO_thm17",
   (`!X (p:'a->bool) q Pr.
      (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r. (p LEADSTO r)Pr /\ ((p LEADSTO r)Pr ==> X p r Pr) /\
             (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)
            ==> ((p LEADSTO q)Pr ==> X p q Pr)) /\
        (!P. (!p. p In P ==> (p LEADSTO q)Pr) /\
             (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)
            ==> (((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr)))
     ==> ((p LEADSTO q)Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:877:4:LEADSTO_thm17:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\
          ((p LEADSTO r) Pr ==> X p r Pr) /\
          (r LEADSTO q) Pr /\
          ((r LEADSTO q) Pr ==> X r q Pr)
          ==> (p LEADSTO q) Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
          ==> (LUB P LEADSTO q) Pr
          ==> X (LUB P) q Pr))
==> (p LEADSTO q) Pr
==> X p q Pr)
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall p q.
      ((p ENSURES q) Pr ==> X p q Pr) /\
      (forall r.
           (p LEADSTO r) Pr /\
           ((p LEADSTO r) Pr ==> X p r Pr) /\
           (r LEADSTO q) Pr /\
           ((r LEADSTO q) Pr ==> X r q Pr)
           ==> (p LEADSTO q) Pr
           ==> X p q Pr) /\
      (forall P.
           (forall p. p In P ==> (p LEADSTO q) Pr) /\
           (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
           ==> (LUB P LEADSTO q) Pr
           ==> X (LUB P) q Pr) [hyp];
  assume (p LEADSTO q) Pr [hyp2];
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\
            ((p LEADSTO r) Pr ==> X p r Pr) /\
            (r LEADSTO q) Pr /\
            ((r LEADSTO q) Pr ==> X r q Pr)
            ==> (p LEADSTO q) Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
            ==> (LUB P LEADSTO q) Pr
            ==> X (LUB P) q Pr))
  ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL STRUCT_lemma00)]
       (BETA_RULE
          (SPEC
             `\(p:'a->bool) q Pr.
             (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr)`
             (REWRITE_RULE [LEADSTO; LeadstoRel]
                (ASSUME `((p:'a->bool) LEADSTO q)Pr`))))), hyp2;
qed by RES_TAC, hyp, hyp2, fact;
|miz})));;

(*
  A derived theorem for an induction tactic
*)
let LEADSTO_thm18 = prove_thm
  ("LEADSTO_thm18",
   (`!X.
      ((!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr) /\
       (!p r q Pr. (p LEADSTO r)Pr /\ ((p LEADSTO r)Pr ==> X p r Pr) /\
                 (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)
            ==> ((p LEADSTO q)Pr ==> X p q Pr)) /\
       (!(p:'a->bool) P q Pr. (!p. p In P ==> (p LEADSTO q)Pr) /\
                  (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)
            ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))
     ==> (!p q Pr. (p LEADSTO q)Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:901:4:LEADSTO_thm18:0", {miz|!X. ((forall (p :'a->bool) q Pr.
     ((p :'a->bool) ENSURES q) Pr ==> X (p :'a->bool) q Pr) /\
(forall (p :'a->bool) r q Pr.
     ((p :'a->bool) LEADSTO r) Pr /\
     (((p :'a->bool) LEADSTO r) Pr ==> X (p :'a->bool) r Pr) /\
     (r LEADSTO q) Pr /\
     ((r LEADSTO q) Pr ==> X r q Pr)
     ==> ((p :'a->bool) LEADSTO q) Pr
     ==> X (p :'a->bool) q Pr) /\
(forall (p :'a->bool) P q Pr.
     (forall (p :'a->bool).
          (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr) /\
     (forall (p :'a->bool).
          (p :'a->bool) In P
          ==> ((p :'a->bool) LEADSTO q) Pr
          ==> X (p :'a->bool) q Pr)
     ==> (LUB P LEADSTO q) Pr
     ==> X (LUB P) q Pr)
==> (forall (p :'a->bool) q Pr.
         ((p :'a->bool) LEADSTO q) Pr ==> X (p :'a->bool) q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall (p :'a->bool) q Pr.
       ((p :'a->bool) ENSURES q) Pr ==> X (p :'a->bool) q Pr) /\
  (forall (p :'a->bool) r q Pr.
       ((p :'a->bool) LEADSTO r) Pr /\
       (((p :'a->bool) LEADSTO r) Pr ==> X (p :'a->bool) r Pr) /\
       (r LEADSTO q) Pr /\
       ((r LEADSTO q) Pr ==> X r q Pr)
       ==> ((p :'a->bool) LEADSTO q) Pr
       ==> X (p :'a->bool) q Pr) /\
  (forall (p :'a->bool) P q Pr.
       (forall (p :'a->bool).
            (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr) /\
       (forall (p :'a->bool).
            (p :'a->bool) In P
            ==> ((p :'a->bool) LEADSTO q) Pr
            ==> X (p :'a->bool) q Pr)
       ==> (LUB P LEADSTO q) Pr
       ==> X (LUB P) q Pr) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q Pr.
      (p LEADSTO r) Pr /\
      ((p LEADSTO r) Pr ==> X p r Pr) /\
      (r LEADSTO q) Pr /\
      ((r LEADSTO q) Pr ==> X r q Pr)
      ==> (p LEADSTO q) Pr
      ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall (p :'a->bool) P q Pr.
      (forall (p :'a->bool).
           (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr) /\
      (forall (p :'a->bool).
           (p :'a->bool) In P
           ==> ((p :'a->bool) LEADSTO q) Pr
           ==> X (p :'a->bool) q Pr)
      ==> (LUB P LEADSTO q) Pr
      ==> X (LUB P) q Pr [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\
            ((p LEADSTO r) Pr ==> X p r Pr) /\
            (r LEADSTO q) Pr /\
            ((r LEADSTO q) Pr ==> X r q Pr)
            ==> (p LEADSTO q) Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
            ==> (LUB P LEADSTO q) Pr
            ==> X (LUB P) q Pr))
  ==> (p LEADSTO q) Pr /\ ((p LEADSTO q) Pr ==> X p q Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL STRUCT_lemma00)]
       (BETA_RULE
          (SPEC
             `\ (p:'a->bool) q Pr. (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr)`
             (REWRITE_RULE [LEADSTO; LeadstoRel]
                (ASSUME `((p:'a->bool) LEADSTO q)Pr`))))), hyp2;
qed by ACCEPT_TAC
  (REWRITE_RULE
     [ASSUME `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr`;
     ASSUME
       `!(p:'a->bool) r q Pr.
        (p LEADSTO r)Pr /\ ((p LEADSTO r)Pr ==> X p r Pr) /\
        (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)
            ==> (p LEADSTO q)Pr ==> X p q Pr`;
     ASSUME
       `!(p:'a->bool) P (q:'a->bool) Pr.
        (!p. p In P ==> (p LEADSTO q)Pr) /\
        (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)
            ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr`;
     ASSUME `((p:'a->bool) LEADSTO q)Pr`]
     (ASSUME
        `(!(p:'a->bool) q.
         ((p ENSURES q)Pr ==> X p q Pr) /\
         (!r.
           (p LEADSTO r)Pr /\ ((p LEADSTO r)Pr ==> X p r Pr) /\
           (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)
             ==> (p LEADSTO q)Pr ==> X p q Pr) /\
         (!P.
           (!p'. p' In P ==> (p' LEADSTO q)Pr) /\
           (!p'. p' In P ==> (p' LEADSTO q)Pr ==> X p' q Pr)
             ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))
         ==> (p LEADSTO q)Pr /\ ((p LEADSTO q)Pr ==> X p q Pr)`)), part, part2, part3, hyp2, fact;
|miz})));;


(*
  Now prove another LEADSTO induction principle:
*)
let STRUCT_lemma1 = TAC_PROOF
  (([],
   (`(!p:'a->bool. p In P ==> (p LEADSTO q)Pr /\ X p q Pr)
    =
    ((!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:945:4:STRUCT_lemma1:0", {miz|parameter P be ('a->bool)->bool;
parameter X be ('a->bool)->('a->bool)->('a->'a)list->bool;
parameter q be 'a->bool;
parameter Pr be ('a->'a)list;
(forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr) <=>
(forall p. p In P ==> (p LEADSTO q) Pr) /\
(forall p. p In P ==> X p q Pr)
proof
  (forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr)
  ==> (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q Pr) [forward]
  proof
    now [first]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr [hyp];
      assume p In P [hyp2];
      thus (p LEADSTO q) Pr by RES_TAC, hyp, hyp2;
    end;
    now [second]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr [hyp3];
      assume p In P [hyp4];
      thus X p q Pr by RES_TAC, hyp3, hyp4;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (forall p. p In P ==> (p LEADSTO q) Pr) /\
  (forall p. p In P ==> X p q Pr)
  ==> (forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr) [backward]
  proof
    now [first2]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp5];
      assume forall p. p In P ==> X p q Pr [hyp6];
      assume p In P [hyp7];
      thus (p LEADSTO q) Pr by RES_TAC, hyp5, hyp6, hyp7;
    end;
    now [second2]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp8];
      assume forall p. p In P ==> X p q Pr [hyp9];
      assume p In P [hyp10];
      thus X p q Pr by RES_TAC, hyp8, hyp9, hyp10;
    end;
  qed by REPEAT STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz})));;


let STRUCT_lemma01 = TAC_PROOF
  (([],
   (`!X Pr.
      (!(p:'a->bool) q.
         ((p ENSURES q)Pr ==> (p LEADSTO q)Pr /\ X p q Pr) /\
         (!r. ((p LEADSTO r)Pr /\ X p r Pr) /\ (r LEADSTO q)Pr /\ X r q Pr
              ==> (p LEADSTO q)Pr /\ X p q Pr) /\
         (!P. (p = LUB P) /\ (!p'. p' In P ==> (p' LEADSTO q)Pr /\ X p' q Pr)
              ==> (p LEADSTO q)Pr /\ X p q Pr))
     =
      (!p q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r. (p LEADSTO r)Pr /\ X p r Pr /\ (r LEADSTO q)Pr /\ X r q Pr
              ==> (p LEADSTO q)Pr ==> X p q Pr) /\
        (!P. (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
               ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:955:4:STRUCT_lemma01:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
     (forall r.
          ((p LEADSTO r) Pr /\ X p r Pr) /\
          (r LEADSTO q) Pr /\
          X r q Pr
          ==> (p LEADSTO q) Pr /\ X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
          ==> (p LEADSTO q) Pr /\ X p q Pr)) <=>
(forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
          ==> (p LEADSTO q) Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> (LUB P LEADSTO q) Pr
          ==> X (LUB P) q Pr)))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
       (forall r.
            ((p LEADSTO r) Pr /\ X p r Pr) /\
            (r LEADSTO q) Pr /\
            X r q Pr
            ==> (p LEADSTO q) Pr /\ X p q Pr) /\
       (forall P.
            (p = LUB P) /\
            (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
            ==> (p LEADSTO q) Pr /\ X p q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p LEADSTO r) Pr /\
                X p r Pr /\
                (r LEADSTO q) Pr /\
                X r q Pr
                ==> (p LEADSTO q) Pr
                ==> X p q Pr) /\
           (forall P.
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> X p q Pr)
                ==> (LUB P LEADSTO q) Pr
                ==> X (LUB P) q Pr)) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall r.
               ((p LEADSTO r) Pr /\ X p r Pr) /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
               ==> (p LEADSTO q) Pr /\ X p q Pr) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus X p q Pr by RES_TAC, hyp, hyp2;
    end;
    now [branch2]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall r.
               ((p LEADSTO r) Pr /\ X p r Pr) /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
               ==> (p LEADSTO q) Pr /\ X p q Pr) [hyp3];
      assume (p LEADSTO r) Pr [hyp4];
      assume X p r Pr [hyp5];
      assume (r LEADSTO q) Pr [hyp6];
      assume X r q Pr [hyp7];
      assume (p LEADSTO q) Pr [hyp8];
      thus X p q Pr by RES_TAC, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall r.
               ((p LEADSTO r) Pr /\ X p r Pr) /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
               ==> (p LEADSTO q) Pr /\ X p q Pr) [hyp9];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp10];
      assume forall p. p In P ==> X p q Pr [hyp11];
      assume (LUB P LEADSTO q) Pr [hyp12];
      thus X (LUB P) q Pr
      proof
        forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL STRUCT_lemma1)]
             (CONJ (ASSUME `!p:'a->bool. p In P ==> (p LEADSTO q)Pr`)
                (ASSUME
                   `!p. p In P
                 ==> (X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr`))), hyp10, hyp11;
        X (LUB P) q Pr
        ==> (forall q'.
                 (q LEADSTO q') Pr ==> X q q' Pr ==> (LUB P LEADSTO q') Pr) [fact2] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        X (LUB P) q Pr
        ==> (forall q'. (q LEADSTO q') Pr ==> X q q' Pr ==> X (LUB P) q' Pr) [fact3] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        X (LUB P) q Pr
        ==> (forall q'.
                 X q q' Pr ==> (q LEADSTO q') Pr ==> (LUB P LEADSTO q') Pr) [fact4] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        X (LUB P) q Pr
        ==> (forall q'. X q q' Pr ==> (q LEADSTO q') Pr ==> X (LUB P) q' Pr) [fact5] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        X (LUB P) q Pr
        ==> (forall p.
                 (p LEADSTO LUB P) Pr ==> X p (LUB P) Pr ==> (p LEADSTO q) Pr) [fact6] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        X (LUB P) q Pr
        ==> (forall p. (p LEADSTO LUB P) Pr ==> X p (LUB P) Pr ==> X p q Pr) [fact7] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        X (LUB P) q Pr
        ==> (forall p.
                 X p (LUB P) Pr ==> (p LEADSTO LUB P) Pr ==> (p LEADSTO q) Pr) [fact8] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        X (LUB P) q Pr
        ==> (forall p. X p (LUB P) Pr ==> (p LEADSTO LUB P) Pr ==> X p q Pr) [fact9] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        forall p. (p = LUB P) ==> (p LEADSTO q) Pr [fact10] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
        forall p. (p = LUB P) ==> X p q Pr [fact11] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp9, hyp10, hyp11, hyp12, fact;
      qed by ACCEPT_TAC
        (REWRITE_RULE []
           (SPEC `LUB (P:('a->bool)->bool)`
              (ASSUME
                 `!p. (p = LUB P) ==> (X:('a->bool)->('a->bool)->('a->'a)list->bool)p q Pr`))), hyp9, hyp10, hyp11, hyp12, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8, fact9, fact10, fact11;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
            ==> (p LEADSTO q) Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> (LUB P LEADSTO q) Pr
            ==> X (LUB P) q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
           (forall r.
                ((p LEADSTO r) Pr /\ X p r Pr) /\
                (r LEADSTO q) Pr /\
                X r q Pr
                ==> (p LEADSTO q) Pr /\ X p q Pr) /\
           (forall P.
                (p = LUB P) /\
                (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
                ==> (p LEADSTO q) Pr /\ X p q Pr)) [backward]
  proof
    now [branch4]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp13];
      assume (p ENSURES q) Pr [hyp14];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm0, hyp13, hyp14;
    end;
    now [branch5]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp15];
      assume (p ENSURES q) Pr [hyp16];
      thus X p q Pr by RES_TAC, hyp15, hyp16;
    end;
    now [branch6]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp17];
      assume (p LEADSTO r) Pr [hyp18];
      assume X p r Pr [hyp19];
      assume (r LEADSTO q) Pr [hyp20];
      assume X r q Pr [hyp21];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm1, hyp17, hyp18, hyp19, hyp20, hyp21;
    end;
    now [branch7]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp22];
      assume (p LEADSTO r) Pr [hyp23];
      assume X p r Pr [hyp24];
      assume (r LEADSTO q) Pr [hyp25];
      assume X r q Pr [hyp26];
      thus X p q Pr
      proof
        now [sufficient]
          assume forall q'. (q LEADSTO q') Pr ==> (r LEADSTO q') Pr [hyp27];
          assume (p LEADSTO q) Pr [hyp28];
          assume forall p'. (p' LEADSTO p) Pr ==> (p' LEADSTO r) Pr [hyp29];
          thus X p q Pr by RES_TAC, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27, hyp28, hyp29;
        end;
      qed by IMP_RES_TAC LEADSTO_thm1, hyp22, hyp23, hyp24, hyp25, hyp26, sufficient;
    end;
    now [branch8]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp30];
      assume p = LUB P [hyp31];
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr [hyp32];
      thus (p LEADSTO q) Pr
      proof
        now [sufficient2]
          assume forall p. p In P ==> (p LEADSTO q) Pr [hyp33];
          assume forall p. p In P ==> X p q Pr [hyp34];
          thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp30, hyp31, hyp32, hyp33, hyp34;
        end;
      qed by IMP_RES_TAC STRUCT_lemma1, hyp30, hyp31, hyp32, sufficient2;
    end;
    now [branch9]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp35];
      assume p = LUB P [hyp36];
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr [hyp37];
      thus X p q Pr
      proof
        now [sufficient3]
          assume forall p. p In P ==> (p LEADSTO q) Pr [hyp38];
          assume forall p. p In P ==> X p q Pr [hyp39];
          thus X p q Pr
          proof
            (LUB P LEADSTO q) Pr [fact12] by (IMP_RES_TAC LEADSTO_thm3a THEN FIRST_ASSUM ACCEPT_TAC), hyp35, hyp36, hyp37, hyp38, hyp39;
            X (LUB P) q Pr
            ==> (forall q'.
                     (q LEADSTO q') Pr
                     ==> X q q' Pr
                     ==> (LUB P LEADSTO q') Pr
                     ==> X (LUB P) q' Pr) [fact13] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp35, hyp36, hyp37, hyp38, hyp39, fact12;
            X (LUB P) q Pr
            ==> (forall q'.
                     X q q' Pr
                     ==> (q LEADSTO q') Pr
                     ==> (LUB P LEADSTO q') Pr
                     ==> X (LUB P) q' Pr) [fact14] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp35, hyp36, hyp37, hyp38, hyp39, fact12;
            forall q'.
                (q LEADSTO q') Pr
                ==> X q q' Pr
                ==> X (LUB P) q Pr
                ==> (LUB P LEADSTO q') Pr
                ==> X (LUB P) q' Pr [fact15] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp35, hyp36, hyp37, hyp38, hyp39, fact12;
            forall q'.
                X q q' Pr
                ==> (q LEADSTO q') Pr
                ==> X (LUB P) q Pr
                ==> (LUB P LEADSTO q') Pr
                ==> X (LUB P) q' Pr [fact16] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp35, hyp36, hyp37, hyp38, hyp39, fact12;
            X (LUB P) q Pr
            ==> (forall p.
                     X p (LUB P) Pr
                     ==> (p LEADSTO LUB P) Pr
                     ==> (p LEADSTO q) Pr
                     ==> X p q Pr) [fact17] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp35, hyp36, hyp37, hyp38, hyp39, fact12;
            X (LUB P) q Pr [fact18] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp35, hyp36, hyp37, hyp38, hyp39, fact12;
          qed by ASM_REWRITE_TAC [], hyp35, hyp36, hyp37, hyp38, hyp39, fact12, fact13, fact14, fact15, fact16, fact17, fact18;
        end;
      qed by IMP_RES_TAC STRUCT_lemma1, hyp35, hyp36, hyp37, sufficient3;
    end;
  qed by REPEAT STRIP_TAC, branch4, branch5, branch6, branch7, branch8, branch9;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  The induction theorem:
*)
let LEADSTO_thm19 = prove_thm
  ("LEADSTO_thm19",
   (`!X (p:'a->bool) q Pr.
      (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r. (p LEADSTO r)Pr /\ (X p r Pr) /\ (r LEADSTO q)Pr /\ (X r q Pr)
            ==> ((p LEADSTO q)Pr ==> X p q Pr)) /\
        (!P. (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
            ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))
     ==> ((p LEADSTO q)Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1006:4:LEADSTO_thm19:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
          ==> (p LEADSTO q) Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> (LUB P LEADSTO q) Pr
          ==> X (LUB P) q Pr))
==> (p LEADSTO q) Pr
==> X p q Pr)
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall p q.
      ((p ENSURES q) Pr ==> X p q Pr) /\
      (forall r.
           (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
           ==> (p LEADSTO q) Pr
           ==> X p q Pr) /\
      (forall P.
           (forall p. p In P ==> (p LEADSTO q) Pr) /\
           (forall p. p In P ==> X p q Pr)
           ==> (LUB P LEADSTO q) Pr
           ==> X (LUB P) q Pr) [hyp];
  assume (p LEADSTO q) Pr [hyp2];
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
            ==> (p LEADSTO q) Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> (LUB P LEADSTO q) Pr
            ==> X (LUB P) q Pr))
  ==> (p LEADSTO q) Pr /\ X p q Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [STRUCT_lemma01]
       (BETA_RULE
          (SPEC
             `\(p:'a->bool) q Pr. (p LEADSTO q)Pr /\ (X p q Pr)`
             (REWRITE_RULE [LEADSTO; LeadstoRel]
                (ASSUME `((p:'a->bool) LEADSTO q)Pr`))))), hyp2;
qed by RES_TAC, hyp, hyp2, fact;
|miz})));;

(*
  The derived theorem for the induction tactic
*)
let LEADSTO_thm20 = prove_thm
  ("LEADSTO_thm20",
   (`!X.
     ((!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr) /\
      (!p r q Pr. (p LEADSTO r)Pr /\ X p r Pr /\ (r LEADSTO q)Pr /\ X r q Pr
            ==> ((p LEADSTO q)Pr ==> X p q Pr)) /\
      (!(p:'a->bool) P q Pr.
         (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
            ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))
     ==> (!p q Pr. (p LEADSTO q)Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1026:4:LEADSTO_thm20:0", {miz|!X. ((forall (p :'a->bool) q Pr.
     ((p :'a->bool) ENSURES q) Pr ==> X (p :'a->bool) q Pr) /\
(forall (p :'a->bool) r q Pr.
     ((p :'a->bool) LEADSTO r) Pr /\
     X (p :'a->bool) r Pr /\
     (r LEADSTO q) Pr /\
     X r q Pr
     ==> ((p :'a->bool) LEADSTO q) Pr
     ==> X (p :'a->bool) q Pr) /\
(forall (p :'a->bool) P q Pr.
     (forall (p :'a->bool).
          (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr) /\
     (forall (p :'a->bool).
          (p :'a->bool) In P ==> X (p :'a->bool) q Pr)
     ==> (LUB P LEADSTO q) Pr
     ==> X (LUB P) q Pr)
==> (forall (p :'a->bool) q Pr.
         ((p :'a->bool) LEADSTO q) Pr ==> X (p :'a->bool) q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall (p :'a->bool) q Pr.
       ((p :'a->bool) ENSURES q) Pr ==> X (p :'a->bool) q Pr) /\
  (forall (p :'a->bool) r q Pr.
       ((p :'a->bool) LEADSTO r) Pr /\
       X (p :'a->bool) r Pr /\
       (r LEADSTO q) Pr /\
       X r q Pr
       ==> ((p :'a->bool) LEADSTO q) Pr
       ==> X (p :'a->bool) q Pr) /\
  (forall (p :'a->bool) P q Pr.
       (forall (p :'a->bool).
            (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr) /\
       (forall (p :'a->bool).
            (p :'a->bool) In P ==> X (p :'a->bool) q Pr)
       ==> (LUB P LEADSTO q) Pr
       ==> X (LUB P) q Pr) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q Pr.
      (p LEADSTO r) Pr /\ X p r Pr /\ (r LEADSTO q) Pr /\ X r q Pr
      ==> (p LEADSTO q) Pr
      ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall (p :'a->bool) P q Pr.
      (forall (p :'a->bool).
           (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr) /\
      (forall (p :'a->bool). (p :'a->bool) In P ==> X (p :'a->bool) q Pr)
      ==> (LUB P LEADSTO q) Pr
      ==> X (LUB P) q Pr [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
qed by ACCEPT_TAC
  (REWRITE_RULE
     [ASSUME `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr`;
     ASSUME
       `!(p:'a->bool) r q Pr.
                (p LEADSTO r)Pr /\ X p r Pr /\ (r LEADSTO q)Pr /\ X r q Pr ==>
                   (p LEADSTO q)Pr ==> X p q Pr`;
     ASSUME
       `!(p:'a->bool) P q Pr.
        (!p:'a->bool.
           p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr) ==>
                   ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr`;
     ASSUME `((p:'a->bool) LEADSTO q)Pr`]
     (REWRITE_RULE [STRUCT_lemma01]
        (BETA_RULE
           (SPEC
              `\(p:'a->bool) q Pr. (p LEADSTO q)Pr /\ (X p q Pr)`
              (REWRITE_RULE [LEADSTO; LeadstoRel]
                 (ASSUME `((p:'a->bool) LEADSTO q)Pr`)))))), part, part2, part3, hyp2;
|miz})));;

(*
  Now prove a third LEADSTO induction principle:
|- !X p q Pr.
    (!p q.
       ((p ENSURES q)Pr ==> X p q Pr)
     /\
       (!r. (X p r Pr) /\ (X r q Pr) ==> X p q Pr)
     /\
       (!P. (!i. X(P i)q Pr) ==> X(( ?* )  P)q Pr))
     ==> (p LEADSTO q)Pr ==> X p q Pr
*)
let LEADSTO_thm21 = prove_thm
  ("LEADSTO_thm21",
   (`!X (p:'a->bool) q Pr.
      (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r. (X p r Pr) /\ (X r q Pr) ==> X p q Pr) /\
        (!P. (p = LUB P) /\ (!p. p In P ==> X p q Pr) ==> X p q Pr))
     ==> ((p LEADSTO q)Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1063:4:LEADSTO_thm21:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r. X p r Pr /\ X r q Pr ==> X p q Pr) /\
     (forall P.
          (p = LUB P) /\ (forall p. p In P ==> X p q Pr) ==> X p q Pr))
==> (p LEADSTO q) Pr
==> X p q Pr)
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall p q.
      ((p ENSURES q) Pr ==> X p q Pr) /\
      (forall r. X p r Pr /\ X r q Pr ==> X p q Pr) /\
      (forall P.
           (p = LUB P) /\ (forall p. p In P ==> X p q Pr) ==> X p q Pr) [hyp];
  assume (p LEADSTO q) Pr [hyp2];
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r. X p r Pr /\ X r q Pr ==> X p q Pr) /\
       (forall P.
            (p = LUB P) /\ (forall p. p In P ==> X p q Pr) ==> X p q Pr))
  ==> X p q Pr [fact] by MATCH_ACCEPT_TAC (BETA_RULE
       (SPEC
          `\(p:'a->bool) (q:'a->bool) (Pr:('a->'a)list). X p q Pr:bool`
          (REWRITE_RULE [LEADSTO; LeadstoRel]
             (ASSUME `((p:'a->bool) LEADSTO q)Pr`)))), hyp2;
qed by RES_TAC, hyp, hyp2, fact;
|miz})));;

(*
  The theorem derived for an induction tactic
*)
let LEADSTO_thm22 = prove_thm
  ("LEADSTO_thm22",
   (`!X.
      ((!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr) /\
       (!p r q Pr. (X p r Pr) /\ (X r q Pr) ==> (X p q Pr)) /\
       (!p P q Pr. (p = LUB P) /\ (!p. p In P ==> X p q Pr) ==> X p q Pr))
     ==> (!p q Pr. (p LEADSTO q)Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1081:4:LEADSTO_thm22:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool). ((forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
(forall p r q Pr. X p r Pr /\ X r q Pr ==> X p q Pr) /\
(forall p P q Pr.
     (p = LUB P) /\ (forall p. p In P ==> X p q Pr) ==> X p q Pr)
==> (forall p q Pr. (p LEADSTO q) Pr ==> X p q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
  (forall p r q Pr. X p r Pr /\ X r q Pr ==> X p q Pr) /\
  (forall p P q Pr.
       (p = LUB P) /\ (forall p. p In P ==> X p q Pr) ==> X p q Pr) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q Pr. X p r Pr /\ X r q Pr ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall p P q Pr.
      (p = LUB P) /\ (forall p. p In P ==> X p q Pr) ==> X p q Pr [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
qed by ACCEPT_TAC
  (REWRITE_RULE
     [ASSUME `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr`;
     ASSUME
       `!(p:'a->bool) (r:'a->bool) q (Pr:('a->'a)list).
                X p r Pr /\ X r q Pr ==> X p q Pr`;
     ASSUME
       `!(p:'a->bool) P (q:'a->bool) (Pr:('a->'a)list).
               (p = LUB P) /\ (!p. p In P ==> X p q Pr) ==> X p q Pr`;
     ASSUME `((p:'a->bool) LEADSTO q)Pr`]
     (REWRITE_RULE [SYM (SPEC_ALL CONJ_ASSOC)]
        (BETA_RULE
           (SPEC
              `\(p:'a->bool) (q:'a->bool) (Pr:('a->'a)list). X p q Pr:bool`
              (REWRITE_RULE [LEADSTO; LeadstoRel]
                 (ASSUME `((p:'a->bool) LEADSTO q)Pr`)))))), part, part2, part3, hyp2;
|miz})));;

(*
  yet another LEADSTO induction principle:
*)
let LEADSTO_thm23_lemma00 = TAC_PROOF
  (([],
   (`!X Pr.
      ((!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)) =
       (!p:'a->bool. p In P ==> (p LEADSTO q)Pr /\ X p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1104:4:LEADSTO_thm23_lemma00:0", {miz|parameter P be ('a->bool)->bool;
parameter q be 'a->bool;
forall X Pr.
    (forall p. p In P ==> (p LEADSTO q) Pr) /\
    (forall p. p In P ==> X p q Pr) <=>
    (forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr)
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p. p In P ==> (p LEADSTO q) Pr) /\
  (forall p. p In P ==> X p q Pr)
  ==> (forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr) [forward]
  proof
    now [first]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp];
      assume forall p. p In P ==> X p q Pr [hyp2];
      assume p In P [hyp3];
      thus (p LEADSTO q) Pr by RES_TAC, hyp, hyp2, hyp3;
    end;
    now [second]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp4];
      assume forall p. p In P ==> X p q Pr [hyp5];
      assume p In P [hyp6];
      thus X p q Pr by RES_TAC, hyp4, hyp5, hyp6;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr)
  ==> (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q Pr) [backward]
  proof
    now [first2]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr [hyp7];
      assume p In P [hyp8];
      thus (p LEADSTO q) Pr by RES_TAC, hyp7, hyp8;
    end;
    now [second2]
      let p be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr [hyp9];
      assume p In P [hyp10];
      thus X p q Pr by RES_TAC, hyp9, hyp10;
    end;
  qed by REPEAT STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm23_lemma01 = TAC_PROOF
  (([],
   (`!X Pr.
      (!(p:'a->bool) q.
         ((p ENSURES q)Pr ==> (p LEADSTO q)Pr /\ X p q Pr) /\
         (!r.
           ((p LEADSTO r)Pr /\ X p r Pr) /\ (r LEADSTO q)Pr /\ X r q Pr
                          ==> (p LEADSTO q)Pr /\ X p q Pr) /\
         (!P. (p = LUB P) /\
              (!p'. p' In P ==> (p' LEADSTO q)Pr /\ X p' q Pr)
                          ==> (p LEADSTO q)Pr /\ X p q Pr))
      =
       (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r.
          (p LEADSTO r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr
                         ==> X p q Pr) /\
        (!P. (p = LUB P) /\
             (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
                         ==> X p q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1114:4:LEADSTO_thm23_lemma01:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
     (forall r.
          ((p LEADSTO r) Pr /\ X p r Pr) /\
          (r LEADSTO q) Pr /\
          X r q Pr
          ==> (p LEADSTO q) Pr /\ X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
          ==> (p LEADSTO q) Pr /\ X p q Pr)) <=>
(forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
          ==> X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X p q Pr)))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
       (forall r.
            ((p LEADSTO r) Pr /\ X p r Pr) /\
            (r LEADSTO q) Pr /\
            X r q Pr
            ==> (p LEADSTO q) Pr /\ X p q Pr) /\
       (forall P.
            (p = LUB P) /\
            (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
            ==> (p LEADSTO q) Pr /\ X p q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p LEADSTO r) Pr /\
                (r LEADSTO q) Pr /\
                X p r Pr /\
                X r q Pr
                ==> X p q Pr) /\
           (forall P.
                (p = LUB P) /\
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> X p q Pr)
                ==> X p q Pr)) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall r.
               ((p LEADSTO r) Pr /\ X p r Pr) /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
               ==> (p LEADSTO q) Pr /\ X p q Pr) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus X p q Pr by RES_TAC, hyp, hyp2;
    end;
    now [branch2]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall r.
               ((p LEADSTO r) Pr /\ X p r Pr) /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
               ==> (p LEADSTO q) Pr /\ X p q Pr) [hyp3];
      assume (p LEADSTO r) Pr [hyp4];
      assume (r LEADSTO q) Pr [hyp5];
      assume X p r Pr [hyp6];
      assume X r q Pr [hyp7];
      thus X p q Pr by RES_TAC, hyp3, hyp4, hyp5, hyp6, hyp7;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall r.
               ((p LEADSTO r) Pr /\ X p r Pr) /\ (r LEADSTO q) Pr /\ X r q Pr
               ==> (p LEADSTO q) Pr /\ X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
               ==> (p LEADSTO q) Pr /\ X p q Pr) [hyp8];
      assume p = LUB P [hyp9];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp10];
      assume forall p. p In P ==> X p q Pr [hyp11];
      thus X p q Pr
      proof
        forall p. p In P ==> (p LEADSTO q) Pr /\ X p q Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm23_lemma00]
             (CONJ (ASSUME `!p:'a->bool. p In P ==> (p LEADSTO q)Pr`)
                (ASSUME
                   `!p. p In P
                         ==> (X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr`))), hyp10, hyp11;
      qed by RES_TAC, hyp8, hyp9, hyp10, hyp11, fact;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
            ==> X p q Pr) /\
       (forall P.
            (p = LUB P) /\
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> X p q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q Pr) /\
           (forall r.
                ((p LEADSTO r) Pr /\ X p r Pr) /\
                (r LEADSTO q) Pr /\
                X r q Pr
                ==> (p LEADSTO q) Pr /\ X p q Pr) /\
           (forall P.
                (p = LUB P) /\
                (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr)
                ==> (p LEADSTO q) Pr /\ X p q Pr)) [backward]
  proof
    now [branch4]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp12];
      assume (p ENSURES q) Pr [hyp13];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm0, hyp12, hyp13;
    end;
    now [branch5]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp14];
      assume (p ENSURES q) Pr [hyp15];
      thus X p q Pr by RES_TAC, hyp14, hyp15;
    end;
    now [branch6]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp16];
      assume (p LEADSTO r) Pr [hyp17];
      assume X p r Pr [hyp18];
      assume (r LEADSTO q) Pr [hyp19];
      assume X r q Pr [hyp20];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm1, hyp16, hyp17, hyp18, hyp19, hyp20;
    end;
    now [branch7]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp21];
      assume (p LEADSTO r) Pr [hyp22];
      assume X p r Pr [hyp23];
      assume (r LEADSTO q) Pr [hyp24];
      assume X r q Pr [hyp25];
      thus X p q Pr by RES_TAC, hyp21, hyp22, hyp23, hyp24, hyp25;
    end;
    now [branch8]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp26];
      assume p = LUB P [hyp27];
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr [hyp28];
      thus (p LEADSTO q) Pr
      proof
        now [sufficient]
          assume forall p'. p' In P ==> (p' LEADSTO q) Pr [hyp29];
          assume forall p'. p' In P ==> X p' q Pr [hyp30];
          thus (p LEADSTO q) Pr
          proof
            (LUB P LEADSTO q) Pr [fact2] by (IMP_RES_TAC LEADSTO_thm3a THEN FIRST_ASSUM ACCEPT_TAC), hyp26, hyp27, hyp28, hyp29, hyp30;
          qed by ASM_REWRITE_TAC [], hyp26, hyp27, hyp28, hyp29, hyp30, fact2;
        end;
      qed by STRIP_ASSUME_TAC
        (REWRITE_RULE [SYM (SPEC_ALL LEADSTO_thm23_lemma00)]
           (ASSUME
              `!p':'a->bool. p' In P ==> (p' LEADSTO q)Pr /\ X p' q Pr`)), hyp26, hyp27, hyp28, sufficient;
    end;
    now [branch9]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp31];
      assume p = LUB P [hyp32];
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q Pr [hyp33];
      thus X p q Pr
      proof
        now [sufficient2]
          assume forall p'. p' In P ==> (p' LEADSTO q) Pr [hyp34];
          assume forall p'. p' In P ==> X p' q Pr [hyp35];
          thus X p q Pr by RES_TAC, hyp31, hyp32, hyp33, hyp34, hyp35;
        end;
      qed by STRIP_ASSUME_TAC
        (REWRITE_RULE [SYM (SPEC_ALL LEADSTO_thm23_lemma00)]
           (ASSUME
              `!p':'a->bool. p' In P ==> (p' LEADSTO q)Pr /\ X p' q Pr`)), hyp31, hyp32, hyp33, sufficient2;
    end;
  qed by REPEAT STRIP_TAC, branch4, branch5, branch6, branch7, branch8, branch9;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm23 = prove_thm
  ("LEADSTO_thm23",
   (`!X Pr.
      (!(p:'a->bool) q.
       ((p ENSURES q)Pr ==> X p q Pr) /\
       (!r. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr
                        ==> X p q Pr) /\
       (!P. (p = LUB P) /\
            (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
                        ==> X p q Pr))
     ==> (!p q. (p LEADSTO q) Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1164:4:LEADSTO_thm23:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
          ==> X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X p q Pr))
==> (forall p q. (p LEADSTO q) Pr ==> X p q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  assume forall p q.
      ((p ENSURES q) Pr ==> X p q Pr) /\
      (forall r.
           (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
           ==> X p q Pr) /\
      (forall P.
           (p = LUB P) /\
           (forall p. p In P ==> (p LEADSTO q) Pr) /\
           (forall p. p In P ==> X p q Pr)
           ==> X p q Pr) [hyp];
  let p q be 'a->bool;
  assume (p LEADSTO q) Pr [hyp2];
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
            ==> X p q Pr) /\
       (forall P.
            (p = LUB P) /\
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> X p q Pr))
  ==> (p LEADSTO q) Pr /\ X p q Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm23_lemma01]
       (BETA_RULE
          (SPEC
             `\(p:'a->bool) q Pr. (p LEADSTO q)Pr /\ (X p q Pr)`
             (REWRITE_RULE [LEADSTO; LeadstoRel]
                (ASSUME `((p:'a->bool) LEADSTO q) Pr`))))), hyp2;
qed by RES_TAC, hyp, hyp2, fact;
|miz})));;

let LEADSTO_thm24_lemma01 = TAC_PROOF
  (([],
   (`!X Pr.
     (!(p:'a->bool) q.
       ((p ENSURES q)Pr ==> X p q Pr) /\
       (!r. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr
                        ==> X p q Pr) /\
       (!P. (p = LUB P) /\
            (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
                        ==> X p q Pr))
     =
     (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r.
          (p LEADSTO r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr ==>
          X p q Pr) /\
        (!P.
          (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr) ==>
          X(LUB P)q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1182:4:LEADSTO_thm24_lemma01:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
          ==> X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X p q Pr)) <=>
(forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X (LUB P) q Pr)))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
            ==> X p q Pr) /\
       (forall P.
            (p = LUB P) /\
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> X p q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p LEADSTO r) Pr /\
                (r LEADSTO q) Pr /\
                X p r Pr /\
                X r q Pr
                ==> X p q Pr) /\
           (forall P.
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> X p q Pr)
                ==> X (LUB P) q Pr)) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus X p q Pr by RES_TAC, hyp, hyp2;
    end;
    now [branch2]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp3];
      assume (p LEADSTO r) Pr [hyp4];
      assume (r LEADSTO q) Pr [hyp5];
      assume X p r Pr [hyp6];
      assume X r q Pr [hyp7];
      thus X p q Pr by RES_TAC, hyp3, hyp4, hyp5, hyp6, hyp7;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp8];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp9];
      assume forall p. p In P ==> X p q Pr [hyp10];
      thus X (LUB P) q Pr
      proof
        forall p. (p = LUB P) ==> X p q Pr [fact] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp8, hyp9, hyp10;
      qed by ACCEPT_TAC
        (REWRITE_RULE []
           (SPEC `LUB (P:('a->bool)->bool)`
              (ASSUME
                 `!p. (p = LUB P) ==> (X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr`))), hyp8, hyp9, hyp10, fact;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> X (LUB P) q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p LEADSTO r) Pr /\
                (r LEADSTO q) Pr /\
                X p r Pr /\
                X r q Pr
                ==> X p q Pr) /\
           (forall P.
                (p = LUB P) /\
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> X p q Pr)
                ==> X p q Pr)) [backward]
  proof
    now [branch4]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X (LUB P) q Pr) [hyp11];
      assume (p ENSURES q) Pr [hyp12];
      thus X p q Pr by RES_TAC, hyp11, hyp12;
    end;
    now [branch5]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X (LUB P) q Pr) [hyp13];
      assume (p LEADSTO r) Pr [hyp14];
      assume (r LEADSTO q) Pr [hyp15];
      assume X p r Pr [hyp16];
      assume X r q Pr [hyp17];
      thus X p q Pr by RES_TAC, hyp13, hyp14, hyp15, hyp16, hyp17;
    end;
    now [branch6]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X (LUB P) q Pr) [hyp18];
      assume p = LUB P [hyp19];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp20];
      assume forall p. p In P ==> X p q Pr [hyp21];
      thus X p q Pr
      proof
        X (LUB P) q Pr [fact2] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp18, hyp19, hyp20, hyp21;
      qed by ASM_REWRITE_TAC [], hyp19, fact2;
    end;
  qed by REPEAT STRIP_TAC, branch4, branch5, branch6;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm24 = prove_thm
  ("LEADSTO_thm24",
   (`!X Pr.
      (!(p:'a->bool) q.
       ((p ENSURES q)Pr ==> X p q Pr) /\
       (!r. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr
                        ==> X p q Pr) /\
       (!P. (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
                        ==> X (LUB P) q Pr))
     ==> (!p q. (p LEADSTO q) Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1212:4:LEADSTO_thm24:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X (LUB P) q Pr))
==> (forall p q. (p LEADSTO q) Pr ==> X p q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  assume forall p q.
      ((p ENSURES q) Pr ==> X p q Pr) /\
      (forall r.
           (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
           ==> X p q Pr) /\
      (forall P.
           (forall p. p In P ==> (p LEADSTO q) Pr) /\
           (forall p. p In P ==> X p q Pr)
           ==> X (LUB P) q Pr) [hyp];
  let p q be 'a->bool;
  assume (p LEADSTO q) Pr [hyp2];
qed by ACCEPT_TAC
  (UNDISCH
     (SPEC_ALL
        (UNDISCH
           (REWRITE_RULE [LEADSTO_thm24_lemma01] (SPEC_ALL LEADSTO_thm23))))), hyp, hyp2;
|miz})));;

(* Prove:
  !P Q st Pr. (!s. P s ==> Q s) ==> (P LEADSTO Q) (CONS st Pr)
*)
let LEADSTO_thm25 = prove_thm
  ("LEADSTO_thm25",
   (`!(p:'a->bool) q st Pr. (!s. p s ==> q s) ==> (p LEADSTO q) (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1229:4:LEADSTO_thm25:0", {miz|!(p:'a->bool) q st Pr. ((forall s. p s ==> q s) ==> (p LEADSTO q) (CONS st Pr))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume forall s. p s ==> q s [hyp];
qed by STRIP_ASSUME_TAC
  (MP
     (SPECL
        [`p:'a->bool`;
        `q:'a->bool`;
        `CONS (st:'a->'a) Pr`] LEADSTO_thm0)
     (MP
        (SPECL
           [`p:'a->bool`;
           `q:'a->bool`;
           `st:'a->'a`;
           `Pr:('a->'a)list`] ENSURES_cor1)
        (ASSUME `!s:'a. p s ==> q s`))), hyp;
|miz})));;


(* Prove:
  |- !p q q' st Pr.
         (p LEADSTO q)(CONS st Pr) ==> (p LEADSTO (q \/* q'))(CONS st Pr)
*)
let LEADSTO_thm26 = prove_thm
  ("LEADSTO_thm26",
   (`!(p:'a->bool) q q' st Pr.
       (p LEADSTO q)(CONS st Pr) ==> (p LEADSTO (q \/* q'))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1243:4:LEADSTO_thm26:0", {miz|!(p:'a->bool) q q' st Pr. ((p LEADSTO q) (CONS st Pr) ==> (p LEADSTO q \/* q') (CONS st Pr))
proof
  let p q q' be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) (CONS st Pr) [hyp];
  forall s. q s ==> (q \/* q') s [fact] by MATCH_ACCEPT_TAC, IMPLY_WEAK_lemma_b;
qed by then_
  (ASSUME_TAC
     (UNDISCH_ALL
        (SPECL
           [`q:'a->bool`;
           `(q:'a->bool) \/* q'`;
           `st:'a->'a`;
           `Pr:('a->'a)list`] LEADSTO_thm25)))
  (IMP_RES_TAC
     (SPECL
        [`p:'a->bool`;
        `q:'a->bool`;
        `(q:'a->bool) \/* q'`;
        `CONS (st:'a->'a) Pr`] LEADSTO_thm1)), hyp, fact;
|miz})));;


(* Prove:
   |- !p q p' q' st Pr.
        (p LEADSTO q)(CONS st Pr) /\ (p' LEADSTO q')(CONS st Pr) ==>
           ((p \/* p') LEADSTO (q \/* q'))(CONS st Pr)
*)
let LEADSTO_thm27 = prove_thm
  ("LEADSTO_thm27",
   (`!(p:'a->bool) q p' q' st Pr.
      (p LEADSTO q)(CONS st Pr) /\ (p' LEADSTO q')(CONS st Pr)
          ==> ((p \/* p') LEADSTO (q \/* q'))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1263:4:LEADSTO_thm27:0", {miz|!(p:'a->bool) q p' q' st Pr. ((p LEADSTO q) (CONS st Pr) /\ (p' LEADSTO q') (CONS st Pr)
==> (p \/* p' LEADSTO q \/* q') (CONS st Pr))
proof
  let p q p' q' be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) (CONS st Pr) /\ (p' LEADSTO q') (CONS st Pr) [hyp];
  (p LEADSTO q) (CONS st Pr) [part] by MESON_TAC, hyp;
  (p' LEADSTO q') (CONS st Pr) [part2] by MESON_TAC, hyp;
  (p LEADSTO q \/* q') (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (UNDISCH_ALL (SPEC_ALL LEADSTO_thm26)), part;
  (p' LEADSTO q' \/* q) (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (UNDISCH_ALL
       (SPECL
          [`p':'a->bool`;
          `q':'a->bool`;
          `q:'a->bool`;
          `st:'a->'a`;
          `Pr:('a->'a)list`] LEADSTO_thm26)), part2;
qed by then_
  (ASSUME_TAC
     (ONCE_REWRITE_RULE [OR_COMM_lemma]
        (ASSUME
           `((p':'a->bool) LEADSTO (q' \/* q))(CONS st Pr)`)))
  (IMP_RES_TAC
     (SPECL
        [`p:'a->bool`;
        `p':'a->bool`;
        `(q:'a->bool) \/* q'`;
        `CONS (st:'a->'a) Pr`] LEADSTO_thm4)), part, part2, fact, fact2;
|miz})));;


(* Prove:
   |- !p q b r st Pr.
      (p LEADSTO (q \/* b))(CONS st Pr) /\ (b LEADSTO r)(CONS st Pr) ==>
         (p LEADSTO (q \/* r))(CONS st Pr)
*)
let LEADSTO_thm28 = prove_thm
  ("LEADSTO_thm28",
   (`!(p:'a->bool) q b r st Pr.
       (p LEADSTO (q \/* b))(CONS st Pr) /\ (b LEADSTO r)(CONS st Pr)
           ==> (p LEADSTO (q \/* r))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1285:4:LEADSTO_thm28:0", {miz|!(p:'a->bool) q b r st Pr. ((p LEADSTO q \/* b) (CONS st Pr) /\ (b LEADSTO r) (CONS st Pr)
==> (p LEADSTO q \/* r) (CONS st Pr))
proof
  let p q b r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q \/* b) (CONS st Pr) /\ (b LEADSTO r) (CONS st Pr) [hyp];
  (p LEADSTO q \/* b) (CONS st Pr) [part] by MESON_TAC, hyp;
  (b LEADSTO r) (CONS st Pr) [part2] by MESON_TAC, hyp;
  (q LEADSTO q) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC, LEADSTO_thm12;
  (b \/* q LEADSTO r \/* q) (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (MP
       (SPECL
          [`b:'a->bool`;
          `r:'a->bool`;
          `q:'a->bool`;
          `q:'a->bool`;
          `st:'a->'a`;
          `Pr:('a->'a)list`] LEADSTO_thm27)
       (CONJ (ASSUME `((b:'a->bool) LEADSTO r)(CONS st Pr)`)
          (ASSUME `((q:'a->bool) LEADSTO q)(CONS st Pr)`))), part2, fact;
qed by ACCEPT_TAC
  (MP
     (SPECL
        [`p:'a->bool`;
        `(q:'a->bool) \/* b`;
        `(q:'a->bool) \/* r`;
        `CONS (st:'a->'a) Pr`] LEADSTO_thm1)
     (CONJ
        (ASSUME `((p:'a->bool) LEADSTO (q \/* b))(CONS st Pr)`)
        (ONCE_REWRITE_RULE [OR_COMM_lemma]
           (ASSUME
              `(((b:'a->bool) \/* q) LEADSTO (r \/* q))(CONS st Pr)`)))), part, part2, fact, fact2;
|miz})));;

(* Prove:
   !p q r b Pr.
      (p LEADSTO q)Pr /\ (r UNLESS b)Pr
          ==> ((p  /\*  r) LEADSTO ((q  /\*  r) \/* b))Pr
*)
let LEADSTO_thm29_lemma00 =
  (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:1309:4:LEADSTO_thm29_lemma00:0" {miz|parameter p q r b be 'a->bool;
parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
(forall p q.
     ((p ENSURES q) (CONS st Pr)
      ==> (r UNLESS b) (CONS st Pr)
      ==> (p /\* r LEADSTO q /\* r \/* b) (CONS st Pr)) /\
     (forall r'.
          (p LEADSTO r') (CONS st Pr) /\
          ((p LEADSTO r') (CONS st Pr)
           ==> (r UNLESS b) (CONS st Pr)
           ==> (p /\* r LEADSTO r' /\* r \/* b) (CONS st Pr)) /\
          (r' LEADSTO q) (CONS st Pr) /\
          ((r' LEADSTO q) (CONS st Pr)
           ==> (r UNLESS b) (CONS st Pr)
           ==> (r' /\* r LEADSTO q /\* r \/* b) (CONS st Pr))
          ==> (p LEADSTO q) (CONS st Pr)
          ==> (r UNLESS b) (CONS st Pr)
          ==> (p /\* r LEADSTO q /\* r \/* b) (CONS st Pr)) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) (CONS st Pr)) /\
          (forall p.
               p In P
               ==> (p LEADSTO q) (CONS st Pr)
               ==> (r UNLESS b) (CONS st Pr)
               ==> (p /\* r LEADSTO q /\* r \/* b) (CONS st Pr))
          ==> (LUB P LEADSTO q) (CONS st Pr)
          ==> (r UNLESS b) (CONS st Pr)
          ==> (LUB P /\* r LEADSTO q /\* r \/* b) (CONS st Pr)))
==> (p LEADSTO q) (CONS st Pr)
==> (r UNLESS b) (CONS st Pr)
==> (p /\* r LEADSTO q /\* r \/* b) (CONS st Pr) by SPEC `CONS (st:'a->'a) Pr`
  (GEN `Pr:('a->'a)list`
     (BETA_RULE
        (SPEC_ALL
           (SPEC
              `\(p:'a->bool) q Pr.
        (r UNLESS b) Pr ==> ((p  /\*  r) LEADSTO ((q  /\*  r) \/* b)) Pr`
              LEADSTO_thm17))));
|miz});;

let LEADSTO_thm29_lemma05_1 = TAC_PROOF
  (([],
   (`(!p'':'a->bool. p'' In P ==> (p'' LEADSTO q')(CONS st Pr)) ==>
       (!p''. p'' In P ==>
        (p'' LEADSTO q')(CONS st Pr) ==> (r UNLESS b)(CONS st Pr) ==>
        ((p''  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr)) ==>
       (!p''. p'' In P ==> (r UNLESS b)(CONS st Pr) ==>
        ((p''  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1315:4:LEADSTO_thm29_lemma05_1:0", {miz|parameter P be ('a->bool)->bool;
parameter q' r b be 'a->bool;
parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
(forall p''. p'' In P ==> (p'' LEADSTO q') (CONS st Pr))
==> (forall p''.
         p'' In P
         ==> (p'' LEADSTO q') (CONS st Pr)
         ==> (r UNLESS b) (CONS st Pr)
         ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
==> (forall p''.
         p'' In P
         ==> (r UNLESS b) (CONS st Pr)
         ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
proof
  assume forall p''. p'' In P ==> (p'' LEADSTO q') (CONS st Pr) [hyp];
  assume forall p''.
      p'' In P
      ==> (p'' LEADSTO q') (CONS st Pr)
      ==> (r UNLESS b) (CONS st Pr)
      ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [hyp2];
  let p'' be 'a->bool;
  assume p'' In P [hyp3];
  assume (r UNLESS b) (CONS st Pr) [hyp4];
  (p'' LEADSTO q') (CONS st Pr)
  ==> (r UNLESS b) (CONS st Pr)
  ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [fact] by MATCH_MP_TAC, hyp2, hyp3;
  (p'' LEADSTO q') (CONS st Pr) [fact2] by MATCH_MP_TAC, hyp, hyp3;
qed by RES_TAC, hyp, hyp2, hyp3, hyp4, fact, fact2;
|miz})));;

let LEADSTO_thm29_lemma05_2 = TAC_PROOF
  (([],
   (`!(P:('a->bool)->bool) r q st Pr.
    (!p. p In P ==> ((p  /\*  r) LEADSTO q)(CONS st Pr)) ==>
    (!p. p In P ==> (p LEADSTO q)(CONS st Pr)) ==>
    (((LUB P)  /\*  r) LEADSTO q)(CONS st Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1327:4:LEADSTO_thm29_lemma05_2:0", {miz|!(P:('a->bool)->bool) r q st Pr. ((forall p. p In P ==> (p /\* r LEADSTO q) (CONS st Pr))
==> (forall p. p In P ==> (p LEADSTO q) (CONS st Pr))
==> (LUB P /\* r LEADSTO q) (CONS st Pr))
proof
  let P be ('a->bool)->bool;
  let r q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume forall p. p In P ==> (p /\* r LEADSTO q) (CONS st Pr) [hyp];
  assume forall p. p In P ==> (p LEADSTO q) (CONS st Pr) [hyp2];
  (LUB P LEADSTO q) (CONS st Pr) [fact] by (IMP_RES_TAC LEADSTO_thm3a THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2;
  forall s. (LUB P /\* r) s ==> LUB P s [fact2] by MATCH_ACCEPT_TAC, SYM_AND_IMPLY_WEAK_lemma;
  now [sufficient]
    assume (LUB P /\* r ENSURES LUB P) (CONS st Pr) [hyp3];
    assume (LUB P /\* r LEADSTO LUB P) (CONS st Pr) [hyp4];
    thus (LUB P /\* r LEADSTO q) (CONS st Pr) by IMP_RES_TAC LEADSTO_thm1, hyp, hyp2, fact, fact2, hyp3, hyp4;
  end;
qed by then_
  (ASSUME_TAC
     (UNDISCH
        (SPEC_ALL
           (SPECL
              [`(LUB P)  /\*  (r:'a->bool)`;
              `(LUB P):'a->bool`] ENSURES_cor1))))
  (IMP_RES_TAC LEADSTO_thm0), hyp, hyp2, fact, fact2, sufficient;
|miz})));;

let LEADSTO_thm29_lemma05_3 = TAC_PROOF
  (([],
   (`!(p:'a->bool) P r.
      p In (\p''. ?p'. p' In P /\ (p'' = p'  /\*  r))
     =
      (?p'. p' In P /\ (p = p'  /\*  r))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1342:4:LEADSTO_thm29_lemma05_3:0", {miz|!(p:'a->bool) P r. (p In (\p''. exists p'. p' In P /\ (p'' = p' /\* r)) <=>
(exists p'. p' In P /\ (p = p' /\* r))) by REWRITE_TAC [IN];
|miz})));;

let LEADSTO_thm29_lemma05_4 = TAC_PROOF
  (([],
   (`!s:'a.
      ((LUB P)  /\*  r)s =
      (LUB(\p. ?p'. p' In P /\ (p = p'  /\*  r)))s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1352:4:LEADSTO_thm29_lemma05_4:0", {miz|parameter P be ('a->bool)->bool;
parameter r be 'a->bool;
!s. ((LUB P /\* r) s <=> LUB (\p. exists p'. p' In P /\ (p = p' /\* r)) s)
proof
  let s be 'a;
  (exists p. P p /\ p s) /\ r s
  ==> (exists p. (exists p'. p' In P /\ (p = (\s. p' s /\ r s))) /\ p s) [forward]
  proof
    now [sufficient2]
      let p be 'a->bool;
      assume P p [hyp];
      assume p s [hyp2];
      assume r s [hyp3];
      thus exists p. (exists p'. p' In P /\ (p = (\s. p' s /\ r s))) /\ p s
      proof
        take \s. p s /\ r s;
        exists p'. p' In P /\ ((\s. p s /\ r s) = (\s. p' s /\ r s)) [sufficient4]
        proof
          take p;
        qed by ASM_REWRITE_TAC [IN], hyp;
        (exists p'. p' In P /\ ((\s. p s /\ r s) = (\s. p' s /\ r s))) /\
        p s /\
        r s [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient4;
      qed by BETA_TAC, hyp, hyp2, hyp3, sufficient3;
    end;
  qed by REPEAT STRIP_TAC, sufficient2;
  (exists p. (exists p'. p' In P /\ (p = (\s. p' s /\ r s))) /\ p s)
  ==> (exists p. P p /\ p s) /\ r s [backward]
  proof
    now [first]
      let p p' be 'a->bool;
      assume p' In P [hyp4];
      assume p = (\s. p' s /\ r s) [hyp5];
      assume p s [hyp6];
      thus exists p. P p /\ p s
      proof
        take p';
        p' s [sufficient5] by STRIP_ASSUME_TAC
          (BETA_RULE
             (SUBS [ASSUME `p = (\s:'a. p' s /\ r s)`]
                (ASSUME `(p:'a->bool) s`))), hyp4, hyp5, hyp6;
      qed by REWRITE_TAC [REWRITE_RULE [IN] (ASSUME `(p':'a->bool) In P`)], sufficient5;
    end;
    now [second]
      let p p' be 'a->bool;
      assume p' In P [hyp7];
      assume p = (\s. p' s /\ r s) [hyp8];
      assume p s [hyp9];
      thus r s by STRIP_ASSUME_TAC
        (BETA_RULE
           (SUBS [ASSUME `p = (\s:'a. p' s /\ r s)`]
              (ASSUME `(p:'a->bool) s`))), hyp7, hyp8, hyp9;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (exists p. P p /\ p s) /\ r s <=>
  (exists p. (exists p'. p' In P /\ (p = (\s. p' s /\ r s))) /\ p s) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [LUB; AND_def], sufficient;
|miz})));;

let LEADSTO_thm29_lemma05_5 = TAC_PROOF
  (([],
   (`!(P:('a->bool)->bool) r q' b st Pr.
    (!p''. p'' In P ==> ((p''  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr))
      ==>
        (!p. (?p'. p' In P /\ (p = p'  /\*  r)) ==>
                 (p LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1378:4:LEADSTO_thm29_lemma05_5:0", {miz|!(P:('a->bool)->bool) r q' b st Pr. ((forall p''.
     p'' In P ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
==> (forall p.
         (exists p'. p' In P /\ (p = p' /\* r))
         ==> (p LEADSTO q' /\* r \/* b) (CONS st Pr)))
proof
  now [sufficient]
    let p' p q' r b be 'a->bool;
    let P be ('a->bool)->bool;
    let st be 'a->'a;
    let Pr be ('a->'a)list;
    assume forall p''.
        p'' In P ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [hyp];
    assume p' In P [hyp2];
    assume p = p' /\* r [hyp3];
    thus (p LEADSTO q' /\* r \/* b) (CONS st Pr)
    proof
      (p' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [fact] by MATCH_MP_TAC, hyp, hyp2;
    qed by ASM_REWRITE_TAC [], hyp3, fact;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz})));;

let LEADSTO_thm29_lemma05_6 = TAC_PROOF
  (([],
   (`!(P:('a->bool)->bool) r q' b st Pr.
       (!p''.
        p'' In P ==>
        ((p''  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr))
           ==> ((((LUB P)  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1389:4:LEADSTO_thm29_lemma05_6:0", {miz|!(P:('a->bool)->bool) r q' b st Pr. ((forall p''.
     p'' In P ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
==> (LUB P /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
proof
  let P be ('a->bool)->bool;
  let r q' b be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume forall p''.
      p'' In P ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [hyp];
  (forall p.
       (exists p'. p' In P /\ (p = p' /\* r))
       ==> (p LEADSTO q' /\* r \/* b) (CONS st Pr))
  ==> (LUB (\p. exists p'. p' In P /\ (p = p' /\* r)) LEADSTO
       q' /\* r \/* b)
      (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm29_lemma05_3]
       (SPECL
          [`\p:'a->bool. ?p'. p' In P /\ (p = (p'  /\*  r))`;
          `(q'  /\*  r) \/* (b:'a->bool)`;
          `CONS (st:'a->'a) Pr`] LEADSTO_thm3a));
  (LUB (\p. exists p'. p' In P /\ (p = p' /\* r)) LEADSTO q' /\* r \/* b)
  (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (REWRITE_RULE [UNDISCH (SPEC_ALL LEADSTO_thm29_lemma05_5)]
       (ASSUME
          `(!p:'a->bool. (?p'. p' In P /\ (p = p'  /\*  r)) ==>
         (p LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr)) ==>
         ((LUB(\p. ?p'. p' In P /\ (p = p'  /\*  r))) LEADSTO ((q'  /\*  r) \/* b))
          (CONS st Pr)`)), hyp, fact;
qed by ASM_REWRITE_TAC [REWRITE_RULE [ETA_AX] (MK_ABS LEADSTO_thm29_lemma05_4)], fact2;
|miz})));;


let LEADSTO_thm29_lemma05 = TAC_PROOF
  (([],
   (`!(p':'a->bool) q' r b st Pr.
     ((p' ENSURES q')(CONS st Pr) ==>
      (r UNLESS b)(CONS st Pr) ==>
      ((p'  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr)) /\
     (!r'.
       (p' LEADSTO r')(CONS st Pr) /\
       ((p' LEADSTO r')(CONS st Pr) ==>
        (r UNLESS b)(CONS st Pr) ==>
        ((p'  /\*  r) LEADSTO ((r'  /\*  r) \/* b))(CONS st Pr)) /\
       (r' LEADSTO q')(CONS st Pr) /\
       ((r' LEADSTO q')(CONS st Pr) ==>
        (r UNLESS b)(CONS st Pr) ==>
        ((r'  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr)) ==>
       (p' LEADSTO q')(CONS st Pr) ==>
       (r UNLESS b)(CONS st Pr) ==>
       ((p'  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr)) /\
     (!P.
       (!p''. p'' In P ==> (p'' LEADSTO q')(CONS st Pr)) /\
       (!p''.
         p'' In P ==>
         (p'' LEADSTO q')(CONS st Pr) ==>
         (r UNLESS b)(CONS st Pr) ==>
         ((p''  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr)) ==>
       ((LUB P) LEADSTO q')(CONS st Pr) ==>
       (r UNLESS b)(CONS st Pr) ==>
       (((LUB P)  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1409:4:LEADSTO_thm29_lemma05:0", {miz|!(p':'a->bool) q' r b st Pr. (((p' ENSURES q') (CONS st Pr)
 ==> (r UNLESS b) (CONS st Pr)
 ==> (p' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr)) /\
(forall r'.
     (p' LEADSTO r') (CONS st Pr) /\
     ((p' LEADSTO r') (CONS st Pr)
      ==> (r UNLESS b) (CONS st Pr)
      ==> (p' /\* r LEADSTO r' /\* r \/* b) (CONS st Pr)) /\
     (r' LEADSTO q') (CONS st Pr) /\
     ((r' LEADSTO q') (CONS st Pr)
      ==> (r UNLESS b) (CONS st Pr)
      ==> (r' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
     ==> (p' LEADSTO q') (CONS st Pr)
     ==> (r UNLESS b) (CONS st Pr)
     ==> (p' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr)) /\
(forall P.
     (forall p''. p'' In P ==> (p'' LEADSTO q') (CONS st Pr)) /\
     (forall p''.
          p'' In P
          ==> (p'' LEADSTO q') (CONS st Pr)
          ==> (r UNLESS b) (CONS st Pr)
          ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
     ==> (LUB P LEADSTO q') (CONS st Pr)
     ==> (r UNLESS b) (CONS st Pr)
     ==> (LUB P /\* r LEADSTO q' /\* r \/* b) (CONS st Pr)))
proof
  let p' q' r b be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  (p' ENSURES q') (CONS st Pr)
  ==> (r UNLESS b) (CONS st Pr)
  ==> (p' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [branch]
  proof
    assume (p' ENSURES q') (CONS st Pr) [hyp];
    assume (r UNLESS b) (CONS st Pr) [hyp2];
    (r /\* p' ENSURES (r /\* q' \/* p' /\* b) \/* b /\* q') (CONS st Pr) [fact] by (IMP_RES_TAC ENSURES_thm4 THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2;
    forall s. (r /\* q' \/* p' /\* b \/* b /\* q') s ==> (q' /\* r \/* b) s [fact2] by MATCH_ACCEPT_TAC, IMPLY_WEAK_lemma6;
    (r /\* p' ENSURES q' /\* r \/* b) (CONS st Pr) [fact3] by MATCH_ACCEPT_TAC (MP
         (SPECL
            [`(r:'a->bool)  /\*  p'`;
            `((r:'a->bool)  /\*  q') \/* ((p'  /\*  b) \/* (b  /\*  q'))`;
            `((q':'a->bool)  /\*  r) \/* b`;
            `(CONS st Pr):('a->'a)list`] ENSURES_thm2)
         (CONJ
            (REWRITE_RULE [OR_ASSOC_lemma]
               (ASSUME
                  `(((r:'a->bool)  /\*  p') ENSURES
                      (((r  /\*  q') \/* (p'  /\*  b)) \/* (b  /\*  q')))(CONS st Pr)`))
            (ASSUME
               `!s:'a. ((r  /\*  q') \/* ((p'  /\*  b) \/* (b  /\*  q')))s ==>
                              ((q'  /\*  r) \/* b)s`))), fact2, fact;
    (r /\* p' LEADSTO q' /\* r \/* b) (CONS st Pr) [sufficient2] by IMP_RES_TAC
      (SPECL
         [`(r:'a->bool)  /\*  p'`;
         `((q':'a->bool)  /\*  r) \/* b`;
         `(CONS st Pr):('a->'a)list`] LEADSTO_thm0), hyp, hyp2, fact, fact2, fact3;
    (r /\* p' LEADSTO r /\* q' \/* b) (CONS st Pr) [sufficient] by ONCE_REWRITE_TAC [AND_COMM_OR_lemma], sufficient2;
  qed by ONCE_REWRITE_TAC [AND_COMM_lemma], sufficient;
  forall r'.
      (p' LEADSTO r') (CONS st Pr) /\
      ((p' LEADSTO r') (CONS st Pr)
       ==> (r UNLESS b) (CONS st Pr)
       ==> (p' /\* r LEADSTO r' /\* r \/* b) (CONS st Pr)) /\
      (r' LEADSTO q') (CONS st Pr) /\
      ((r' LEADSTO q') (CONS st Pr)
       ==> (r UNLESS b) (CONS st Pr)
       ==> (r' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
      ==> (p' LEADSTO q') (CONS st Pr)
      ==> (r UNLESS b) (CONS st Pr)
      ==> (p' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [branch2]
  proof
    let r' be 'a->bool;
    assume (p' LEADSTO r') (CONS st Pr) /\
    ((p' LEADSTO r') (CONS st Pr)
     ==> (r UNLESS b) (CONS st Pr)
     ==> (p' /\* r LEADSTO r' /\* r \/* b) (CONS st Pr)) /\
    (r' LEADSTO q') (CONS st Pr) /\
    ((r' LEADSTO q') (CONS st Pr)
     ==> (r UNLESS b) (CONS st Pr)
     ==> (r' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr)) [hyp3];
    (p' LEADSTO r') (CONS st Pr) [part] by MESON_TAC, hyp3;
    (p' LEADSTO r') (CONS st Pr)
    ==> (r UNLESS b) (CONS st Pr)
    ==> (p' /\* r LEADSTO r' /\* r \/* b) (CONS st Pr) [part2] by MESON_TAC, hyp3;
    (r' LEADSTO q') (CONS st Pr) [part3] by MESON_TAC, hyp3;
    (r' LEADSTO q') (CONS st Pr)
    ==> (r UNLESS b) (CONS st Pr)
    ==> (r' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [part4] by MESON_TAC, hyp3;
    assume (p' LEADSTO q') (CONS st Pr) [hyp4];
    assume (r UNLESS b) (CONS st Pr) [hyp5];
    (p' /\* r LEADSTO r' /\* r \/* b) (CONS st Pr) [fact4] by MATCH_ACCEPT_TAC (MP
         (MP
            (ASSUME
               `((p':'a->bool) LEADSTO r')(CONS st Pr) ==>
             (r UNLESS b)(CONS st Pr)
                 ==> ((p'  /\*  r) LEADSTO ((r'  /\*  r) \/* b))(CONS st Pr)`)
            (ASSUME `((p':'a->bool) LEADSTO r')(CONS st Pr)`))
         (ASSUME `((r:'a->bool) UNLESS b)(CONS st Pr)`)), part2, part, hyp5;
    (r' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [fact5] by MATCH_ACCEPT_TAC (MP
         (MP
            (ASSUME
               `((r':'a->bool) LEADSTO q')(CONS st Pr) ==>
             (r UNLESS b)(CONS st Pr)
                 ==> ((r'  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr)`)
            (ASSUME `((r':'a->bool) LEADSTO q')(CONS st Pr)`))
         (ASSUME `((r:'a->bool) UNLESS b)(CONS st Pr)`)), part4, part3, hyp5;
  qed by ACCEPT_TAC
    (REWRITE_RULE [OR_ASSOC_lemma; OR_OR_lemma]
       (ONCE_REWRITE_RULE [OR_COMM_lemma]
          (MP
             (SPECL
                [`(p':'a->bool)  /\*  r`;
                `b:'a->bool`;
                `(r':'a->bool)  /\*  r`;
                `((q':'a->bool)  /\*  r) \/* b`;
                `st:'a->'a`;
                `Pr:('a->'a)list`] LEADSTO_thm28)
             (CONJ
                (ONCE_REWRITE_RULE [OR_COMM_lemma]
                   (ASSUME
                      `(((p':'a->bool)  /\*  r) LEADSTO ((r'  /\*  r) \/* b))(CONS st Pr)`))
                (ASSUME
                   `(((r':'a->bool)  /\*  r) LEADSTO ((q'  /\*  r) \/* b))(CONS st Pr)`))))), part, part2, part3, part4, hyp4, hyp5, fact4, fact5;
  forall P.
      (forall p''. p'' In P ==> (p'' LEADSTO q') (CONS st Pr)) /\
      (forall p''.
           p'' In P
           ==> (p'' LEADSTO q') (CONS st Pr)
           ==> (r UNLESS b) (CONS st Pr)
           ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr))
      ==> (LUB P LEADSTO q') (CONS st Pr)
      ==> (r UNLESS b) (CONS st Pr)
      ==> (LUB P /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [branch3]
  proof
    let P be ('a->bool)->bool;
    assume (forall p''. p'' In P ==> (p'' LEADSTO q') (CONS st Pr)) /\
    (forall p''.
         p'' In P
         ==> (p'' LEADSTO q') (CONS st Pr)
         ==> (r UNLESS b) (CONS st Pr)
         ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr)) [hyp6];
    forall p''. p'' In P ==> (p'' LEADSTO q') (CONS st Pr) [part5] by MESON_TAC, hyp6;
    forall p''.
        p'' In P
        ==> (p'' LEADSTO q') (CONS st Pr)
        ==> (r UNLESS b) (CONS st Pr)
        ==> (p'' /\* r LEADSTO q' /\* r \/* b) (CONS st Pr) [part6] by MESON_TAC, hyp6;
    assume (LUB P LEADSTO q') (CONS st Pr) [hyp7];
    assume (r UNLESS b) (CONS st Pr) [hyp8];
  qed by then_
    (ASSUME_TAC
       (REWRITE_RULE
          [ASSUME `((r:'a->bool) UNLESS b)(CONS st Pr)`]
          (UNDISCH_ALL LEADSTO_thm29_lemma05_1)))
    (IMP_RES_TAC LEADSTO_thm29_lemma05_6), part5, part6, hyp7, hyp8;
qed by REPEAT CONJ_TAC, branch, branch2, branch3;
|miz})));;

let LEADSTO_thm29_lemma06 =
   (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:1486:4:LEADSTO_thm29_lemma06:0" {miz|!(p:'a->bool) q r b st Pr. ((p LEADSTO q) (CONS st Pr)
==> (r UNLESS b) (CONS st Pr)
==> (p /\* r LEADSTO q /\* r \/* b) (CONS st Pr)) by GEN_ALL
  (MP (SPEC_ALL LEADSTO_thm29_lemma00)
     (GEN `p':'a->bool`
        (GEN `q':'a->bool` (SPEC_ALL LEADSTO_thm29_lemma05))));
|miz});;

let LEADSTO_thm29 = prove_thm
  ("LEADSTO_thm29",
   (`!(p:'a->bool) q r b st Pr.
    (p LEADSTO q)(CONS st Pr) /\ (r UNLESS b)(CONS st Pr)
      ==> ((p  /\*  r) LEADSTO ((q  /\*  r) \/* b))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1490:4:LEADSTO_thm29:0", {miz|!(p:'a->bool) q r b st Pr. ((p LEADSTO q) (CONS st Pr) /\ (r UNLESS b) (CONS st Pr)
==> (p /\* r LEADSTO q /\* r \/* b) (CONS st Pr))
proof
  let p q r b be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) (CONS st Pr) /\ (r UNLESS b) (CONS st Pr) [hyp];
  (p LEADSTO q) (CONS st Pr) [part] by MESON_TAC, hyp;
  (r UNLESS b) (CONS st Pr) [part2] by MESON_TAC, hyp;
qed by REWRITE_TAC [UNDISCH_ALL (SPEC_ALL LEADSTO_thm29_lemma06)];
|miz})));;

(* Prove:
      !p st Pr. (p LEADSTO False)(CONS st Pr) ==> (!s. Not p s)
*)
let LEADSTO_thm30_lemma00 = (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:1501:4:LEADSTO_thm30_lemma00:0" {miz|parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
parameter q p be 'a->bool;
(forall p q.
     ((p ENSURES q) (CONS st Pr)
      ==> (q = False)
      ==> (forall (s :'a). Not p (s :'a))) /\
     (forall r.
          ((r = False) ==> (forall (s :'a). Not p (s :'a))) /\
          ((q = False) ==> (forall (s :'a). Not r (s :'a)))
          ==> (q = False)
          ==> (forall (s :'a). Not p (s :'a))) /\
     (forall P.
          (p = LUB P) /\
          (forall p.
               p In P
               ==> (q = False)
               ==> (forall (s :'a). Not p (s :'a)))
          ==> (q = False)
          ==> (forall (s :'a). Not p (s :'a))))
==> (p LEADSTO q) (CONS st Pr)
==> (q = False)
==> (forall (s :'a). Not p (s :'a)) by BETA_RULE
  (SPEC `CONS (st:'a->'a) Pr`
     (GEN `Pr:('a->'a)list`
        (BETA_RULE
           (SPEC_ALL
              (SPEC
                 `\(p:'a->bool) (q:'a->bool) (Pr:('a->'a)list). (q = False) ==> (!s. Not p s)`
                 LEADSTO_thm21)))));
|miz});;

let LEADSTO_thm30_lemma01 = TAC_PROOF
  (([],
   (`!(r:'a->bool). (!s. Not r s) ==> (!s. r s = False s)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1506:4:LEADSTO_thm30_lemma01:0", {miz|!(r:'a->bool). ((forall s. Not r s) ==> (forall s. r s <=> False s)) by REWRITE_TAC [NOT_def1; FALSE_def];
|miz})));;

(*
  |- (!s. Not r s) ==> (r = False)
*)
let LEADSTO_thm30_lemma02 = (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:1516:4:LEADSTO_thm30_lemma02:0" {miz|parameter r be 'a->bool;
(forall s. Not r s) ==> (r = False) by DISCH_ALL
  (REWRITE_RULE [ETA_AX] (MK_ABS (UNDISCH (SPEC_ALL LEADSTO_thm30_lemma01))));
|miz});;

let LEADSTO_thm30_lemma03 = TAC_PROOF
  (([],
  (`!p:'a->bool.
    (p' = (\s:'a->'a. ?p. P p /\ p s)) ==> (!s. p' s = ?p. P p /\ p s)`)),
  (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1519:4:LEADSTO_thm30_lemma03:0", {miz|parameter p' be ('a->'a)->bool;
parameter P be (('a->'a)->bool)->bool;
!(p:'a->bool). ((p' = (\s. exists p. P p /\ p s))
==> (forall s. p' s <=> (exists p. P p /\ p s)))
proof
  let p be 'a->bool;
  assume p' = (\s. exists p. P p /\ p s) [hyp];
  let s be 'a->'a;
  (\s. exists p. P p /\ p s) s <=> (exists p. P p /\ p s) [sufficient] by (BETA_TAC THEN REFL_TAC), hyp;
qed by ONCE_ASM_REWRITE_TAC [], hyp, sufficient;
|miz})));;

let LEADSTO_thm30_lemma04 = TAC_PROOF
  (([],
   (`!(p':'a->bool) (q':'a->bool).
     ((p' ENSURES q')(CONS st Pr) ==> (q' = False) ==> (!s. Not p' s)) /\
     (!r:'a->bool.
       ((r = False) ==> (!s. Not p' s)) /\
       ((q' = False) ==> (!s. Not r s)) ==>
       (q' = False) ==> (!s. Not p' s)) /\
     (!P:('a->bool)->bool.
       (p' = LUB P) /\
       (!p''. p'' In P ==> (q' = False) ==> (!s. Not p'' s)) ==>
       (q' = False) ==> (!s. Not p' s))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1530:4:LEADSTO_thm30_lemma04:0", {miz|parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
!p' q'. (((p' ENSURES q') (CONS st Pr)
 ==> (q' = False)
 ==> (forall (s :'a). Not p' (s :'a))) /\
(forall r.
     ((r = False) ==> (forall (s :'a). Not p' (s :'a))) /\
     ((q' = False) ==> (forall (s :'a). Not r (s :'a)))
     ==> (q' = False)
     ==> (forall (s :'a). Not p' (s :'a))) /\
(forall P.
     (p' = LUB P) /\
     (forall p''.
          p'' In P
          ==> (q' = False)
          ==> (forall (s :'a). Not p'' (s :'a)))
     ==> (q' = False)
     ==> (forall (s :'a). Not p' (s :'a))))
proof
  let p' q' be 'a->bool;
  (p' ENSURES q') (CONS st Pr) ==> (q' = False) ==> (forall s. Not p' s) [branch]
  proof
    assume (p' ENSURES q') (CONS st Pr) [hyp];
    assume q' = False [hyp2];
    let s be 'a;
    now [sufficient]
      assume forall s. Not p' s [hyp4];
      thus Not p' s by ASM_REWRITE_TAC [], hyp4;
    end;
  qed by then_
    (ASSUME_TAC
       (REWRITE_RULE [ASSUME `(q':'a->bool) = False`]
          (ASSUME `((p':'a->bool) ENSURES q')(CONS st Pr)`)))
    (IMP_RES_TAC ENSURES_thm3), hyp, hyp2, sufficient;
  forall (r :'a->bool).
      (((r :'a->bool) = False) ==> (forall s. Not p' s)) /\
      ((q' = False) ==> (forall s. Not (r :'a->bool) s))
      ==> (q' = False)
      ==> (forall s. Not p' s) [branch2]
  proof
    let r be 'a->bool;
    assume ((r = False) ==> (forall s. Not p' s)) /\
    ((q' = False) ==> (forall s. Not r s)) [hyp5];
    (r = False) ==> (forall s. Not p' s) [part] by MESON_TAC, hyp5;
    (q' = False) ==> (forall s. Not r s) [part2] by MESON_TAC, hyp5;
    assume q' = False [hyp6];
    let s be 'a;
    forall s. Not r s [fact] by MATCH_MP_TAC, part2, hyp6;
    r = False [fact2] by (IMP_RES_TAC LEADSTO_thm30_lemma02 THEN FIRST_ASSUM ACCEPT_TAC), part, part2, hyp6, fact;
    forall s. Not p' s [fact3] by MATCH_MP_TAC, part, fact2;
  qed by ASM_REWRITE_TAC [], part, part2, hyp6, fact, fact2, fact3;
  forall P.
      (p' = LUB P) /\
      (forall p''. p'' In P ==> (q' = False) ==> (forall s. Not p'' s))
      ==> (q' = False)
      ==> (forall s. Not p' s) [branch3]
  proof
    let P be ('a->bool)->bool;
    now [sufficient3]
      let s be 'a;
      assume p' = (\s. exists p. P p /\ p s) [hyp7];
      assume forall p''. P p'' ==> (q' = (\s. false)) ==> (forall s. ~p'' s) [hyp8];
      assume q' = (\s. false) [hyp9];
      assume p' s [hyp10];
      thus false
      proof
        forall p''. P p'' ==> (forall s. ~p'' s) [fact4] by (then_
          (ASSUME_TAC
             (REWRITE_RULE [ASSUME `(q':'a->bool) = \s. F`]
                (ASSUME
                   `!p'':'a->bool. P p''
                    ==> ((q':'a->bool) = \s. F) ==> (!s. ~p'' s)`)))
          (IMP_RES_TAC LEADSTO_thm30_lemma03) THEN FIRST_ASSUM ACCEPT_TAC), hyp7, hyp8, hyp9, hyp10;
        now [sufficient6]
          let p be 'a->bool;
          assume P p [hyp11];
          assume p s [hyp12];
          thus false by RES_TAC, hyp7, hyp8, hyp9, fact4, hyp11, hyp12;
        end;
        ~(exists p. P p /\ p s) [sufficient5] by REPEAT STRIP_TAC, hyp7, hyp8, hyp9, fact4, sufficient6;
        p' s ==> false [sufficient4] by ASM_REWRITE_TAC [], hyp7, hyp8, hyp9, fact4, sufficient5;
      qed by MATCH_MP_TAC, sufficient4, hyp10;
    end;
    (p' = (\s. exists p. P p /\ p s)) /\
    (forall p''. P p'' ==> (q' = (\s. false)) ==> (forall s. ~p'' s))
    ==> (q' = (\s. false))
    ==> (forall s. ~p' s) [sufficient2] by REPEAT STRIP_TAC, sufficient3;
  qed by REWRITE_TAC [LUB; IN; NOT_def1; FALSE_def], sufficient2;
qed by REPEAT CONJ_TAC, branch, branch2, branch3;
|miz})));;

(*
  |- !p q st Pr. (p LEADSTO q)(CONS st Pr) ==> (q = False) ==> (!s. Not p s)
*)
let LEADSTO_thm30_lemma05 =
   (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:1575:4:LEADSTO_thm30_lemma05:0" {miz|!(st:'a->'a) Pr q p. ((p LEADSTO q) (CONS st Pr) ==> (q = False) ==> (forall s. Not p s)) by GEN_ALL (MP (SPEC_ALL LEADSTO_thm30_lemma00) LEADSTO_thm30_lemma04);
|miz});;

let LEADSTO_thm30_lemma06 = TAC_PROOF
  (([],
   (`!(p:'a->bool) st Pr.
       (p LEADSTO False)(CONS st Pr)
          ==> (?q. (q = False) /\ (p LEADSTO q)(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1578:4:LEADSTO_thm30_lemma06:0", {miz|!(p:'a->bool) st Pr. ((p LEADSTO False) (CONS st Pr)
==> (exists q. (q = False) /\ (p LEADSTO q) (CONS st Pr)))
proof
  let p be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO False) (CONS st Pr) [hyp];
  take (False :'a->bool);
qed by ASM_REWRITE_TAC [], hyp;
|miz})));;

(* Now Prove:
   |- !p st Pr. (p LEADSTO False)(CONS st Pr) ==> (!s. Not p s)
*)
let LEADSTO_thm30 = prove_thm
  ("LEADSTO_thm30",
   (`!(p:'a->bool) st Pr. (p LEADSTO False)(CONS st Pr) ==> (!s. Not p s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1590:4:LEADSTO_thm30:0", {miz|!(p :'a->bool) st Pr.
    ((p :'a->bool) LEADSTO False) (CONS st Pr)
    ==> (!s. Not (p :'a->bool) s) [1]
proof
  !st Pr (p :'a->bool) s.
      ((p :'a->bool) LEADSTO False) (CONS st Pr)
      ==> Not (p :'a->bool) s [2]
  proof
    let st be 'a->'a;
    let Pr be ('a->'a)list;
    let p be 'a->bool;
    let s be 'a;
    assume (p LEADSTO False) (CONS st Pr) [3];
    !q. (p LEADSTO q) (CONS st Pr) ==> (q = False) ==> Not p s [4]
    proof
      let q be 'a->bool;
      assume (p LEADSTO q) (CONS st Pr) [5];
      assume q = False [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [UNDISCH_ALL (SPEC_ALL LEADSTO_thm30_lemma05)]),3,6,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (IMP_RES_TAC LEADSTO_thm30_lemma06),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;


(* Prove:
  |- !p b q Pr.
    ((p  /\*  b) LEADSTO q)Pr /\ ((p  /\*  (Not b)) LEADSTO q)Pr ==> (p LEADSTO q)Pr
*)
let LEADSTO_cor1 = prove_thm
  ("LEADSTO_cor1",
   (`!(p:'a->bool) b q Pr.
       ((p  /\*  b) LEADSTO q) Pr /\ ((p  /\*  (Not b)) LEADSTO q) Pr
           ==> (p LEADSTO q) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1602:4:LEADSTO_cor1:0", {miz|!(p:'a->bool) b q Pr. ((p /\* b LEADSTO q) Pr /\ (p /\* Not b LEADSTO q) Pr
==> (p LEADSTO q) Pr)
proof
  let p b q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p /\* b LEADSTO q) Pr /\ (p /\* Not b LEADSTO q) Pr [hyp];
  (p /\* b LEADSTO q) Pr [part] by MESON_TAC, hyp;
  (p /\* Not b LEADSTO q) Pr [part2] by MESON_TAC, hyp;
  now [sufficient]
    assume (p /\* Not (Not b) LEADSTO q) Pr
    ==> (p /\* Not b \/* p /\* Not (Not b) LEADSTO q) Pr [hyp2];
    assume (p /\* b \/* p /\* Not b LEADSTO q) Pr [hyp3];
    thus (p LEADSTO q) Pr by ACCEPT_TAC
      (REWRITE_RULE
         [SYM (SPEC_ALL AND_OR_DISTR_lemma); P_OR_NOT_P_lemma; AND_True_lemma]
         (ASSUME
            `((((p:'a->bool)  /\*  b) \/* (p  /\*  (Not b))) LEADSTO q)Pr`)), part, part2, hyp2, hyp3;
  end;
qed by IMP_RES_TAC
  (SPECL
     [`(p:'a->bool)  /\*  b`;
     `(p:'a->bool)  /\*  (Not b)`;
     `q:'a->bool`;
     `Pr:('a->'a)list`] LEADSTO_thm4), part, part2, sufficient;
|miz})));;


(* Prove:
  |- !p q r st Pr.
       (p LEADSTO q)(CONS st Pr) /\ r STABLE (CONS st Pr) ==>
           ((p  /\*  r) LEADSTO (q  /\*  r))(CONS st Pr)
*)
let LEADSTO_cor2 = prove_thm
  ("LEADSTO_cor2",
   (`!(p:'a->bool) q r st Pr.
       (p LEADSTO q)(CONS st Pr) /\ r STABLE (CONS st Pr)
            ==> ((p  /\*  r) LEADSTO (q  /\*  r))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1620:4:LEADSTO_cor2:0", {miz|!(p:'a->bool) q r st Pr. ((p LEADSTO q) (CONS st Pr) /\ r STABLE CONS st Pr
==> (p /\* r LEADSTO q /\* r) (CONS st Pr))
proof
  let p q r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  (p LEADSTO q) (CONS st Pr) /\ (r UNLESS False) (CONS st Pr)
  ==> (p /\* r LEADSTO q /\* r) (CONS st Pr) [sufficient]
  proof
    assume (p LEADSTO q) (CONS st Pr) /\ (r UNLESS False) (CONS st Pr) [hyp];
    (p LEADSTO q) (CONS st Pr) [part] by MESON_TAC, hyp;
    (r UNLESS False) (CONS st Pr) [part2] by MESON_TAC, hyp;
    now [sufficient2]
      assume (p /\* r LEADSTO q /\* r \/* False) (CONS st Pr) [hyp2];
      assume ((p /\* r) /\* r LEADSTO (q /\* r \/* False) /\* r \/* False)
      (CONS st Pr) [hyp3];
      thus (p /\* r LEADSTO q /\* r) (CONS st Pr) by ACCEPT_TAC
        (REWRITE_RULE [OR_False_lemma]
           (ASSUME
              `(((p:'a->bool)  /\*  r) LEADSTO ((q  /\*  r) \/* False))(CONS st Pr)`)), part, part2, hyp2, hyp3;
    end;
  qed by IMP_RES_TAC LEADSTO_thm29, part, part2, sufficient2;
qed by REWRITE_TAC [STABLE], sufficient;
|miz})));;


(* Prove:
   |- !p q st Pr.
           (p LEADSTO q)(CONS st Pr) = ((p  /\*  (Not q)) LEADSTO q)(CONS st Pr)
*)
let LEADSTO_cor3 = prove_thm
  ("LEADSTO_cor3",
   (`!(p:'a->bool) q st Pr.
        (p LEADSTO q)(CONS st  Pr) = ((p  /\*  (Not q)) LEADSTO q)(CONS st  Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1637:4:LEADSTO_cor3:0", {miz|!(p:'a->bool) q st Pr. ((p LEADSTO q) (CONS st Pr) <=> (p /\* Not q LEADSTO q) (CONS st Pr))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  now [forward]
    assume (p LEADSTO q) (CONS st Pr) [hyp];
    thus (p /\* Not q LEADSTO q) (CONS st Pr)
    proof
      now [sufficient]
        assume (Not q UNLESS q) (CONS st Pr) [hyp2];
        assume (p /\* Not q LEADSTO q /\* Not q \/* q) (CONS st Pr) [hyp3];
        assume forall q'.
            ((p /\* Not q) /\* Not q' LEADSTO
             (q /\* Not q \/* q) /\* Not q' \/* q')
            (CONS st Pr) [hyp4];
        assume forall q'. (p /\* Not q' LEADSTO q /\* Not q' \/* q') (CONS st Pr) [hyp5];
        thus (p /\* Not q LEADSTO q) (CONS st Pr)
        proof
          (p /\* Not q LEADSTO False \/* q) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [P_AND_NOT_P_lemma]
               (ASSUME
                  `(((p:'a->bool) /\* (Not q)) LEADSTO
                           ((q /\* (Not q)) \/* q))(CONS st Pr)`)), hyp3;
        qed by ACCEPT_TAC
          (REWRITE_RULE [OR_False_lemma]
             (ONCE_REWRITE_RULE [OR_COMM_lemma]
                (ASSUME
                   `(((p:'a->bool) /\* (Not q)) LEADSTO (False \/* q))(CONS st Pr)`))), hyp, hyp2, hyp3, hyp4, hyp5, fact;
      end;
    qed by then_
      (ASSUME_TAC
         (REWRITE_RULE [NOT_NOT_lemma]
            (SPECL
               [`Not (q:'a->bool)`; `CONS (st:'a->'a) Pr`]
               UNLESS_thm2))) (IMP_RES_TAC LEADSTO_thm29), hyp, sufficient;
  end;
  now [backward]
    assume (p /\* Not q LEADSTO q) (CONS st Pr) [hyp6];
    thus (p LEADSTO q) (CONS st Pr) by then_
      (ASSUME_TAC
         (MP
            (SPECL
               [`(p:'a->bool) /\* q`;
               `q:'a->bool`;
               `st:'a->'a`;
               `Pr:('a->'a)list`] LEADSTO_thm25)
            (SPECL [`p:'a->bool`; `q:'a->bool`]
               AND_IMPLY_WEAK_lemma))) (IMP_RES_TAC LEADSTO_cor1), hyp6;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;


(* Prove:
   |- !p b q st Pr.
       ((p /\* b) LEADSTO q)(CONS st Pr) /\
       ((p /\* (Not b)) LEADSTO ((p /\* b) \/* q))(CONS st Pr) ==>
           (p LEADSTO q)(CONS st Pr)
*)
let LEADSTO_cor4 = prove_thm
  ("LEADSTO_cor4",
   (`!(p:'a->bool) b q st Pr.
     ((p /\* b) LEADSTO q)(CONS st Pr) /\
     ((p /\* (Not b)) LEADSTO ((p /\* b) \/* q))(CONS st Pr)
          ==> (p LEADSTO q)(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1669:4:LEADSTO_cor4:0", {miz|!(p:'a->bool) b q st Pr. ((p /\* b LEADSTO q) (CONS st Pr) /\
(p /\* Not b LEADSTO p /\* b \/* q) (CONS st Pr)
==> (p LEADSTO q) (CONS st Pr))
proof
  forall (p :'a->bool) b q st Pr.
      ((p :'a->bool) /\* b LEADSTO q) (CONS st Pr) /\
      ((p :'a->bool) /\* Not b LEADSTO q \/* (p :'a->bool) /\* b)
      (CONS st Pr)
      ==> ((p :'a->bool) LEADSTO q) (CONS st Pr) [sufficient]
  proof
    let p b q be 'a->bool;
    let st be 'a->'a;
    let Pr be ('a->'a)list;
    assume (p /\* b LEADSTO q) (CONS st Pr) /\
    (p /\* Not b LEADSTO q \/* p /\* b) (CONS st Pr) [hyp];
    (p /\* b LEADSTO q) (CONS st Pr) [part] by MESON_TAC, hyp;
    (p /\* Not b LEADSTO q \/* p /\* b) (CONS st Pr) [part2] by MESON_TAC, hyp;
    now [sufficient2]
      assume (p /\* Not b LEADSTO q \/* q) (CONS st Pr) [hyp2];
      assume forall p' q'.
          (p' LEADSTO q' \/* p /\* Not b) (CONS st Pr)
          ==> (p' LEADSTO q' \/* q \/* p /\* b) (CONS st Pr) [hyp3];
      thus (p LEADSTO q) (CONS st Pr) by then_
        (ASSUME_TAC
           (REWRITE_RULE [OR_OR_lemma]
              (ASSUME
                 `(((p:'a->bool) /\* (Not b)) LEADSTO (q \/* q))(CONS st Pr)`)))
        (IMP_RES_TAC LEADSTO_cor1), part, part2, hyp2, hyp3;
    end;
  qed by IMP_RES_TAC LEADSTO_thm28, part, part2, sufficient2;
qed by ONCE_REWRITE_TAC [OR_COMM_lemma], sufficient;
|miz})));;


(* Prove:
  |- !p q r st Pr.
   ((p /\* q) LEADSTO r)(CONS st Pr) ==> (p LEADSTO ((Not q) \/* r))(CONS st Pr)
*)
let LEADSTO_cor5 = prove_thm
  ("LEADSTO_cor5",
   (`!(p:'a->bool) q r st Pr.
          ((p /\* q) LEADSTO r)(CONS st Pr)
               ==> (p LEADSTO ((Not q) \/* r))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1687:4:LEADSTO_cor5:0", {miz|!(p:'a->bool) q r st Pr. ((p /\* q LEADSTO r) (CONS st Pr)
==> (p LEADSTO Not q \/* r) (CONS st Pr))
proof
  let p q r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p /\* q LEADSTO r) (CONS st Pr) [hyp];
  now [sufficient3]
    assume (Not r UNLESS r) (CONS st Pr) [hyp2];
    assume ((p /\* q) /\* Not r LEADSTO r /\* Not r \/* r) (CONS st Pr) [hyp3];
    assume forall r'.
        (((p /\* q) /\* Not r) /\* Not r' LEADSTO
         (r /\* Not r \/* r) /\* Not r' \/* r')
        (CONS st Pr) [hyp4];
    assume forall r'.
        ((p /\* q) /\* Not r' LEADSTO r /\* Not r' \/* r') (CONS st Pr) [hyp5];
    thus (p /\* q /\* Not r LEADSTO Not q \/* r) (CONS st Pr)
    proof
      (p /\* q /\* Not r LEADSTO False \/* r) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [AND_ASSOC_lemma; P_AND_NOT_P_lemma]
           (ASSUME
              `((((p:'a->bool) /\* q) /\* (Not r)) LEADSTO ((r /\* (Not r)) \/* r))
                                                     (CONS st Pr)`)), hyp3;
      (p /\* q /\* Not r LEADSTO r) (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (REWRITE_RULE [OR_False_lemma]
           (ONCE_REWRITE_RULE [OR_COMM_lemma]
              (ASSUME
                 `(((p:'a->bool) /\* (q /\* (Not r))) LEADSTO
                                   (False \/* r))(CONS st Pr)`))), fact;
    qed by then_
      (ASSUME_TAC
         (MP
            (SPEC_ALL
               (SPECL
                  [`r:'a->bool`;
                  `(Not (q:'a->bool)) \/* r`] LEADSTO_thm25))
            (SPECL [`r:'a->bool`; `Not (q:'a->bool)`]
               SYM_OR_IMPLY_WEAK_lemma))) (IMP_RES_TAC LEADSTO_thm1), hyp, hyp2, hyp3, hyp4, hyp5, fact, fact2;
  end;
  (p /\* q /\* Not r LEADSTO Not q \/* r) (CONS st Pr) [sufficient2] by then_
    (ASSUME_TAC
       (REWRITE_RULE [NOT_NOT_lemma]
          (SPECL
             [`Not (r:'a->bool)`; `CONS (st:'a->'a) Pr`]
             UNLESS_thm2))) (IMP_RES_TAC LEADSTO_thm29), hyp, sufficient3;
  (p /\* Not (Not q \/* r) LEADSTO Not q \/* r) (CONS st Pr) [sufficient] by REWRITE_TAC [NOT_OR_AND_NOT_lemma; NOT_NOT_lemma], sufficient2;
qed by ONCE_REWRITE_TAC [LEADSTO_cor3], sufficient;
|miz})));;


(* Prove:
   |- !p q r st Pr.
       (p LEADSTO q)(CONS st Pr) /\ (r UNLESS (q /\* r))(CONS st Pr) ==>
           ((p /\* r) LEADSTO (q /\* r))(CONS st Pr)
*)
let LEADSTO_cor6 = prove_thm
  ("LEADSTO_cor6",
   (`!(p:'a->bool) q r st Pr.
       (p LEADSTO q)(CONS st Pr) /\ (r UNLESS (q /\* r))(CONS st Pr)
            ==> ((p /\* r) LEADSTO (q /\* r))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1715:4:LEADSTO_cor6:0", {miz|!(p:'a->bool) q r st Pr. ((p LEADSTO q) (CONS st Pr) /\ (r UNLESS q /\* r) (CONS st Pr)
==> (p /\* r LEADSTO q /\* r) (CONS st Pr))
proof
  let p q r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) (CONS st Pr) /\ (r UNLESS q /\* r) (CONS st Pr) [hyp];
  (p LEADSTO q) (CONS st Pr) [part] by MESON_TAC, hyp;
  (r UNLESS q /\* r) (CONS st Pr) [part2] by MESON_TAC, hyp;
  now [sufficient]
    assume (p /\* r LEADSTO q /\* r \/* q /\* r) (CONS st Pr) [hyp2];
    assume ((p /\* r) /\* r LEADSTO (q /\* r \/* q /\* r) /\* r \/* q /\* r)
    (CONS st Pr) [hyp3];
    thus (p /\* r LEADSTO q /\* r) (CONS st Pr) by ACCEPT_TAC
      (REWRITE_RULE [OR_OR_lemma]
         (ASSUME
            `(((p:'a->bool) /\* r) LEADSTO ((q /\* r) \/* (q /\* r)))(CONS st Pr)`)), part, part2, hyp2, hyp3;
  end;
qed by IMP_RES_TAC LEADSTO_thm29, part, part2, sufficient;
|miz})));;


(* Prove:
   |- !p q r st Pr.
       (p LEADSTO q)(CONS st Pr) /\ (r /\* (Not q)) STABLE (CONS st Pr) ==>
           (!s. (p /\* r)s ==> q s)
*)
let LEADSTO_cor7 = prove_thm
  ("LEADSTO_cor7",
   (`!(p:'a->bool) q r st Pr.
     (p LEADSTO q)(CONS st Pr) /\ (r /\* (Not q)) STABLE (CONS st Pr)
          ==> (!s. (p /\* r)s ==> q s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1731:4:LEADSTO_cor7:0", {miz|!(p:'a->bool) q r st Pr. ((p LEADSTO q) (CONS st Pr) /\ r /\* Not q STABLE CONS st Pr
==> (forall s. (p /\* r) s ==> q s))
proof
  let p q r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) (CONS st Pr) /\ r /\* Not q STABLE CONS st Pr [hyp];
  (p LEADSTO q) (CONS st Pr) [part] by MESON_TAC, hyp;
  r /\* Not q STABLE CONS st Pr [part2] by MESON_TAC, hyp;
  now [sufficient]
    assume (p /\* r /\* Not q LEADSTO q /\* r /\* Not q) (CONS st Pr) [hyp2];
    assume ((p /\* r /\* Not q) /\* r /\* Not q LEADSTO
     (q /\* r /\* Not q) /\* r /\* Not q)
    (CONS st Pr) [hyp3];
    thus forall s. (p /\* r) s ==> q s
    proof
      ((p /\* Not q) /\* r LEADSTO False /\* r) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL AND_ASSOC_lemma); P_AND_NOT_P_lemma]
           (ONCE_REWRITE_RULE [AND_AND_COMM_lemma]
              (ASSUME
                 `(((p:'a->bool) /\* (r /\* (Not q))) LEADSTO
                 (q /\* (r /\* (Not q))))(CONS st Pr)`))), hyp2;
      now [sufficient2]
        assume (r /\* p /\* Not q LEADSTO False) (CONS st Pr) [hyp4];
        assume forall s. Not (r /\* p /\* Not q) s [hyp5];
        thus forall s. (p /\* r) s ==> q s
        proof
          let s be 'a;
          now [branch]
            assume ~r s [hyp6];
            assume p s [hyp7];
            assume r s [hyp8];
            thus q s by RES_TAC, part, part2, hyp2, hyp3, fact, hyp4, hyp5, hyp6, hyp7, hyp8;
          end;
          now [branch2]
            assume ~p s [hyp9];
            assume p s [hyp10];
            assume r s [hyp11];
            thus q s by RES_TAC, part, part2, hyp2, hyp3, fact, hyp4, hyp5, hyp9, hyp10, hyp11;
          end;
          now [branch3]
            assume q s [hyp12];
            assume p s [hyp13];
            assume r s [hyp14];
            thus q s by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, fact, hyp4, hyp5, hyp12, hyp13, hyp14;
          end;
          ~r s \/ ~p s \/ q s ==> p s /\ r s ==> q s [sufficient5] by REPEAT STRIP_TAC, part, part2, hyp2, hyp3, fact, hyp4, hyp5, branch, branch2, branch3;
          ~(r s /\ p s /\ ~q s) ==> p s /\ r s ==> q s [sufficient4] by REWRITE_TAC [DE_MORGAN_THM], sufficient5;
          Not (r /\* p /\* Not q) s ==> (p /\* r) s ==> q s [sufficient3] by REWRITE_TAC [NOT_def1; AND_def], sufficient4;
        qed by MP_TAC
          (SPEC_ALL (ASSUME `!s:'a. Not (r /\* (p /\* (Not q)))s`)), part, part2, hyp2, hyp3, fact, hyp4, hyp5, sufficient3;
      end;
    qed by then_
      (ASSUME_TAC
         (REWRITE_RULE [AND_False_lemma]
            (ONCE_REWRITE_RULE [AND_COMM_lemma]
               (ASSUME
                  `((((p:'a->bool) /\* (Not q)) /\* r) LEADSTO (False /\* r))
                                                (CONS st Pr)`))))
      (IMP_RES_TAC LEADSTO_thm30), part, part2, hyp2, hyp3, fact, sufficient2;
  end;
qed by IMP_RES_TAC LEADSTO_cor2, part, part2, sufficient;
|miz})));;

(*
  Prove:
   |- !p r q st Pr.
            (p LEADSTO r)(CONS st Pr) ==> ((p /\* q) LEADSTO r)(CONS st Pr)
*)
let LEADSTO_cor8 = prove_thm
  ("LEADSTO_cor8",
   (`!(p:'a->bool) r q st Pr. (p LEADSTO r)(CONS st Pr)
                   ==> ((p /\* q) LEADSTO r)(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1761:4:LEADSTO_cor8:0", {miz|!(p:'a->bool) r q st Pr. ((p LEADSTO r) (CONS st Pr) ==> (p /\* q LEADSTO r) (CONS st Pr))
proof
  let p r q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO r) (CONS st Pr) [hyp];
  forall s. (p /\* q) s ==> p s [fact] by MATCH_ACCEPT_TAC, SYM_AND_IMPLY_WEAK_lemma;
qed by then_
  (ASSUME_TAC
     (UNDISCH_ALL
        (SPECL
           [`(p:'a->bool) /\* q`;
           `p:'a->bool`;
           `st:'a->'a`;
           `Pr:('a->'a)list`] LEADSTO_thm25)))
  (IMP_RES_TAC LEADSTO_thm1), hyp, fact;
|miz})));;

(*
  Prove:
   |- !p q r st Pr.
       (p LEADSTO q)(CONS st Pr) /\ (!s. q s ==> r s) ==>
           (p LEADSTO r)(CONS st Pr)
*)
let LEADSTO_cor9 = prove_thm
  ("LEADSTO_cor9",
   (`!(p:'a->bool) q r st Pr.
        (p LEADSTO q)(CONS st Pr) /\ (!s. q s ==> r s)
              ==> (p LEADSTO r)(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1779:4:LEADSTO_cor9:0", {miz|!(p:'a->bool) q r st Pr. ((p LEADSTO q) (CONS st Pr) /\ (forall s. q s ==> r s)
==> (p LEADSTO r) (CONS st Pr))
proof
  let p q r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) (CONS st Pr) /\ (forall s. q s ==> r s) [hyp];
  (p LEADSTO q) (CONS st Pr) [part] by MESON_TAC, hyp;
  forall s. q s ==> r s [part2] by MESON_TAC, hyp;
  forall st Pr. (q LEADSTO r) (CONS st Pr) [fact] by (IMP_RES_TAC LEADSTO_thm25 THEN FIRST_ASSUM ACCEPT_TAC), part, part2;
qed by then_
  (ASSUME_TAC
     (SPEC_ALL
        (ASSUME `!st Pr. ((q:'a->bool) LEADSTO r)(CONS st Pr)`)))
  (IMP_RES_TAC LEADSTO_thm1), part, part2, fact;
|miz})));;


(* Prove:
   |- !P q Pr. (!i. ((P i) LEADSTO q)Pr) ==> (!i. (( \<=/*  P i) LEADSTO q)Pr)
*)
let LEADSTO_cor10 = prove_thm
  ("LEADSTO_cor10",
   (`!(P:num->'a->bool) q Pr.
      (!i. ((P i) LEADSTO q)Pr) ==> (!i. (( \<=/*  P i) LEADSTO q)Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1794:4:LEADSTO_cor10:0", {miz|!(P:num->'a->bool) q Pr. ((forall i. (P i LEADSTO q) Pr) ==> (forall i. (\<=/* P i LEADSTO q) Pr))
proof
  let P be num->'a->bool;
  let q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall i. (P i LEADSTO q) Pr [hyp];
  (\<=/* P 0 LEADSTO q) Pr [base] by ASM_REWRITE_TAC [OR_LE_N_def], hyp;
  now [step]
    let i be num;
    assume (\<=/* P i LEADSTO q) Pr [hyp2];
    thus (\<=/* P (SUC i) LEADSTO q) Pr
    proof
      (\<=/* P i \/* P (SUC i) LEADSTO q) Pr [sufficient] by ACCEPT_TAC
        (MP
           (SPECL
              [` \<=/*  (P:num->'a->bool) i`;
              `(P:num->'a->bool) (SUC i)`;
              `q:'a->bool`;
              `Pr:('a->'a)list`] LEADSTO_thm4)
           (CONJ
              (ASSUME `(( \<=/*  (P:num->'a->bool) i) LEADSTO q)Pr`)
              (SPEC `SUC i`
                 (ASSUME `!i. (((P:num->'a->bool) i) LEADSTO q)Pr`)))), hyp, hyp2;
    qed by REWRITE_TAC [OR_LE_N_def], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz})));;


(* Prove:
   !p st Pr. (False LEADSTO p) (CONS st Pr)
*)
let LEADSTO_cor11 = prove_thm
  ("LEADSTO_cor11",
   (`!(p:'a->bool) st Pr. (False LEADSTO p) (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1816:4:LEADSTO_cor11:0", {miz|!(p:'a->bool) st Pr. ((False LEADSTO p) (CONS st Pr))
proof
  let p be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  forall R.
      (forall p q.
           ((p ENSURES q) (CONS st Pr) ==> R p q (CONS st Pr)) /\
           (forall r.
                R p r (CONS st Pr) /\ R r q (CONS st Pr)
                ==> R p q (CONS st Pr)) /\
           (forall P.
                (p = LUB P) /\ (forall p. p In P ==> R p q (CONS st Pr))
                ==> R p q (CONS st Pr)))
      ==> R False p (CONS st Pr) [sufficient]
  proof
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    assume forall p q.
        ((p ENSURES q) (CONS st Pr) ==> R p q (CONS st Pr)) /\
        (forall r.
             R p r (CONS st Pr) /\ R r q (CONS st Pr)
             ==> R p q (CONS st Pr)) /\
        (forall P.
             (p = LUB P) /\ (forall p. p In P ==> R p q (CONS st Pr))
             ==> R p q (CONS st Pr)) [hyp];
  qed by ACCEPT_TAC
    (REWRITE_RULE [ENSURES_cor6]
       (CONJUNCT1
          (SPECL [`False:'a->bool`; `p:'a->bool`]
             (ASSUME
                `!(p:'a->bool) q.
          ((p ENSURES q)(CONS st Pr) ==> R p q(CONS st Pr)) /\
          (!r. R p r(CONS st Pr) /\ R r q(CONS st Pr) ==> R p q(CONS st Pr)) /\
          (!P. (p = LUB P) /\ (!p'. p' In P ==> R p' q(CONS st Pr)) ==>
                             R p q(CONS st Pr))`)))), hyp;
qed by REWRITE_TAC [LEADSTO; LeadstoRel], sufficient;
|miz})));;


(* Prove:
   |- !P q st Pr. (!i. ((P i) LEADSTO q)(CONS st Pr)) ==>
                  (!i. (( \</*  P i) LEADSTO q)(CONS st Pr))
*)
let LEADSTO_cor12 = prove_thm
  ("LEADSTO_cor12",
   (`!(P:num->'a->bool) q st Pr.
      (!i. ((P i) LEADSTO q)(CONS st Pr))
             ==> (!i. (( \</*  P i) LEADSTO q)(CONS st Pr))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1835:4:LEADSTO_cor12:0", {miz|!(P:num->'a->bool) q st Pr. ((forall i. (P i LEADSTO q) (CONS st Pr))
==> (forall i. (\</* P i LEADSTO q) (CONS st Pr)))
proof
  let P be num->'a->bool;
  let q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume forall i. (P i LEADSTO q) (CONS st Pr) [hyp];
  (\</* P 0 LEADSTO q) (CONS st Pr) [base] by ASM_REWRITE_TAC [OR_LT_N_def; LEADSTO_cor11];
  now [step]
    let i be num;
    assume (\</* P i LEADSTO q) (CONS st Pr) [hyp2];
    thus (\</* P (SUC i) LEADSTO q) (CONS st Pr)
    proof
      (\</* P i \/* P i LEADSTO q) (CONS st Pr) [sufficient] by ACCEPT_TAC
        (MP
           (SPECL
              [` \</*  (P:num->'a->bool) i`;
              `(P:num->'a->bool) i`;
              `q:'a->bool`;
              `CONS (st:'a->'a) Pr`] LEADSTO_thm4)
           (CONJ
              (ASSUME
                 `(( \</*  (P:num->'a->bool) i) LEADSTO q)(CONS st Pr)`)
              (SPEC `i:num`
                 (ASSUME
                    `!i. (((P:num->'a->bool) i) LEADSTO q)(CONS st Pr)`)))), hyp, hyp2;
    qed by ASM_REWRITE_TAC [OR_LT_N_def; LEADSTO_cor11], hyp, hyp2, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz})));;

(*
  We now want to introduce some tactics for allowing structural induction
  of leadsto relations, but we have problems with the induction principle
  for the completion theorem:

   !P Q R P' Q' Pr.
     (P LEADSTO Q)Pr /\ (P' LEADSTO Q')Pr /\ (Q UNLESS R)Pr /\ (Q' UNLESS R)Pr
       ==> ((P /\* P') LEADSTO ((Q /\* Q') \/* R))Pr

  since this theorems demands another induction principle not directly
  derivable from the given definition of leadsto.

  We circumvent the problem by proving that leadsto may be defined by another
  functional.

  This time we use the results of Tarski directly.
*)
(* *)
(*
  Suppose we wanted to change the transitive inductitive axiom into

                   p ensures r, r leadsto q
                 --------------------------- (2)
                        p leadsto q

  instead of the previous given.

  Let us investigate the following definition a litte:

  Now the functional becomes
*)

(*
  |- !R Pr.
    LEADSTO2Fn R Pr =
    (\p q.
      (p ENSURES q) Pr \/
      (?r. (p ENSURES r) Pr /\ R r q Pr) \/
      (?P. (p = LUB P) /\ (!p'. p' In P ==> R p' q Pr)))
*)
let LEADSTO2Fn = new_definition
  (`LEADSTO2Fn R = \(p:'a->bool) q Pr.
     (p ENSURES q) Pr \/
     (?r. (p ENSURES r) Pr /\ R r q Pr) \/
     (?P. (p = LUB P) /\ (!p. p In P ==> R p q Pr))`);;

(*
  |- !p q Pr.
      LEADSTO2 p q Pr =
        (!R Pr. (!p' q'. LEADSTO2Fn R p' q' Pr ==> R p' q' Pr) ==> R p q Pr)
*)
let LEADSTO2 = new_definition
   (`LEADSTO2 (p:'a->bool) q Pr =
      !R. (!p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==> R p q Pr`);;

(*
  |- !R p q Pr.
    (!p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==>
    (!p q.
      (\p q Pr. !R.
           (!p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==> R p q Pr) p q Pr
    ==>
      R p q Pr)
*)
let LEADSTO2Imply_1 = TAC_PROOF
  (([],
   (`!R (p:'a->bool) (q:'a->bool) (Pr:('a->'a)list).
       (!p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==>
          (!p q. (\p q Pr. !R. (!p q. LEADSTO2Fn R p q Pr ==> R p q Pr)
                           ==> R p q Pr) p q Pr
                   ==> R p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1915:4:LEADSTO2Imply_1:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool) (p:'a->bool) (q:'a->bool) Pr. ((forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr)
==> (forall p q.
         (\p q Pr.
              forall R.
                  (forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr)
                  ==> R p q Pr)
         p
         q
         Pr
         ==> R p q Pr))
proof
  forall R (p :'a->bool) (q :'a->bool) Pr.
      (forall (p :'a->bool) (q :'a->bool).
           LEADSTO2Fn R (p :'a->bool) (q :'a->bool) Pr
           ==> R (p :'a->bool) (q :'a->bool) Pr)
      ==> (forall (p :'a->bool) (q :'a->bool).
               (forall R.
                    (forall (p :'a->bool) (q :'a->bool).
                         LEADSTO2Fn R (p :'a->bool) (q :'a->bool) Pr
                         ==> R (p :'a->bool) (q :'a->bool) Pr)
                    ==> R (p :'a->bool) (q :'a->bool) Pr)
               ==> R (p :'a->bool) (q :'a->bool) Pr) [sufficient]
  proof
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr [hyp];
    let p q be 'a->bool;
    assume forall R. (forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==> R p q Pr [hyp2];
  qed by RES_TAC, hyp, hyp2;
qed by BETA_TAC, sufficient;
|miz})));;

(*
  |- !R1 R2 Pr.
    (!p q. R1 p q Pr ==> R2 p q Pr) ==>
    (!p q. LEADSTO2Fn R1 p q Pr ==> LEADSTO2Fn R2 p q Pr)
*)
let IsMonoLEADSTO2 = TAC_PROOF
  (([],
   (`!R1 R2 (Pr:('a->'a)list).
      (!p q. R1 p q Pr ==> R2 p q Pr)
            ==> (!p q. LEADSTO2Fn R1 p q Pr ==> LEADSTO2Fn R2 p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1931:4:IsMonoLEADSTO2:0", {miz|!(R1:('a->bool)->('a->bool)->('a->'a)list->bool) R2 Pr. ((forall p q. R1 p q Pr ==> R2 p q Pr)
==> (forall p q. LEADSTO2Fn R1 p q Pr ==> LEADSTO2Fn R2 p q Pr))
proof
  now [branch]
    let R1 R2 be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume (p ENSURES q) Pr [hyp2];
    thus (p ENSURES q) Pr \/
    (exists r. (p ENSURES r) Pr /\ R2 r q Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> R2 p q Pr)) by ASM_REWRITE_TAC [], hyp2;
  end;
  now [branch2]
    let r p q be 'a->bool;
    let R1 R2 be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume forall p q. R1 p q Pr ==> R2 p q Pr [hyp3];
    assume (p ENSURES r) Pr [hyp4];
    assume R1 r q Pr [hyp5];
    thus (p ENSURES q) Pr \/
    (exists r. (p ENSURES r) Pr /\ R2 r q Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> R2 p q Pr))
    proof
      R2 r q Pr [fact] by MATCH_MP_TAC, hyp3, hyp5;
      exists r. (p ENSURES r) Pr /\ R2 r q Pr [sufficient3] by (EXISTS_TAC `r:'a->bool` THEN ASM_REWRITE_TAC []), hyp3, hyp4, hyp5, fact;
      (exists r. (p ENSURES r) Pr /\ R2 r q Pr) \/
      (exists P. (p = LUB P) /\ (forall p. p In P ==> R2 p q Pr)) [sufficient2] by DISJ1_TAC, hyp3, hyp4, hyp5, fact, sufficient3;
    qed by DISJ2_TAC, hyp3, hyp4, hyp5, fact, sufficient2;
  end;
  now [branch3]
    let P be ('a->bool)->bool;
    let R1 R2 be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume forall p q. R1 p q Pr ==> R2 p q Pr [hyp6];
    assume p = LUB P [hyp7];
    assume forall p. p In P ==> R1 p q Pr [hyp8];
    thus (p ENSURES q) Pr \/
    (exists r. (p ENSURES r) Pr /\ R2 r q Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> R2 p q Pr))
    proof
      now [sufficient8]
        let p' be 'a->bool;
        assume p' In P [hyp9];
        thus R2 p' q Pr
        proof
          R1 p' q Pr [fact2] by MATCH_MP_TAC, hyp8, hyp9;
        qed by RES_TAC, hyp6, hyp7, hyp8, hyp9, fact2;
      end;
      forall p. p In P ==> R2 p q Pr [sufficient7] by REPEAT STRIP_TAC, hyp6, hyp7, hyp8, sufficient8;
      (p = LUB P) /\ (forall p. p In P ==> R2 p q Pr) [sufficient6] by ASM_REWRITE_TAC [], hyp6, hyp7, hyp8, sufficient7;
      exists P. (p = LUB P) /\ (forall p. p In P ==> R2 p q Pr) [sufficient5] by EXISTS_TAC `P:('a->bool)->bool`, hyp6, hyp7, hyp8, sufficient6;
      (exists r. (p ENSURES r) Pr /\ R2 r q Pr) \/
      (exists P. (p = LUB P) /\ (forall p. p In P ==> R2 p q Pr)) [sufficient4] by DISJ2_TAC, hyp6, hyp7, hyp8, sufficient5;
    qed by DISJ2_TAC, hyp6, hyp7, hyp8, sufficient4;
  end;
  forall (R1 :('a->bool)->('a->bool)->('a->'a)list->bool) R2 Pr.
      (forall p q.
           (R1 :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr
           ==> R2 p q Pr)
      ==> (forall p q.
               (p ENSURES q) Pr \/
               (exists r.
                    (p ENSURES r) Pr /\
                    (R1 :('a->bool)->('a->bool)->('a->'a)list->bool) r q
                    Pr) \/
               (exists P.
                    (p = LUB P) /\
                    (forall p.
                         p In P
                         ==> (R1 :('a->bool)->('a->bool)->('a->'a)list->bool)
                             p
                             q
                             Pr))
               ==> (p ENSURES q) Pr \/
                   (exists r. (p ENSURES r) Pr /\ R2 r q Pr) \/
                   (exists P.
                        (p = LUB P) /\ (forall p. p In P ==> R2 p q Pr))) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [LEADSTO2Fn], sufficient;
|miz})));;

(*
LEADSTO2th =
  |- LEADSTO2 =
   (\p q Pr.
     !R. (!p' q'. LEADSTO2Fn R p' q' Pr ==> R p' q' Pr) ==> R p q Pr)
*)
let LEADSTO2th = (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:1963:4:LEADSTO2th:0" {miz|LEADSTO2 =
(\p q Pr.
     forall (R :('a->bool)->('a->bool)->('a->'a)list->bool).
         (forall p q.
              LEADSTO2Fn
              (R :('a->bool)->('a->bool)->('a->'a)list->bool)
              p
              q
              Pr
              ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q
                  Pr)
         ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr) by REWRITE_RULE [ETA_AX]
  (MK_ABS
     (GEN `p:'a->bool`
        (MK_ABS
           (GEN `q:'a->bool`
              (MK_ABS
                 (GEN `Pr:('a->'a)list` (SPEC_ALL LEADSTO2)))))));
|miz});;

(*
  |- !p q Pr. LEADSTO2Fn LEADSTO2 p q Pr ==> LEADSTO2 p q Pr
*)
let LEADSTO2Imply1 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q Pr.
       LEADSTO2Fn LEADSTO2 p q Pr ==> LEADSTO2 p q Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1969:4:LEADSTO2Imply1:0", {miz|!(p:'a->bool) q Pr. (LEADSTO2Fn LEADSTO2 p q Pr ==> LEADSTO2 p q Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  forall R1 R2.
      (forall p q. R1 p q Pr ==> R2 p q Pr)
      ==> (forall p q. LEADSTO2Fn R1 p q Pr ==> LEADSTO2Fn R2 p q Pr) [fact] by MATCH_ACCEPT_TAC (GENL
       [`R1:('a->bool)->('a->bool)->(('a->'a)list)->bool`;
       `R2:('a->bool)->('a->bool)->(('a->'a)list)->bool`]
       (SPEC_ALL IsMonoLEADSTO2));
  LEADSTO2Fn
  (\p q Pr.
       forall R.
           (forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==> R p q Pr)
  p
  q
  Pr
  ==> (forall R.
           (forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==> R p q Pr) [sufficient]
  proof
    assume LEADSTO2Fn
    (\p q Pr.
         forall R.
             (forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==> R p q Pr)
    p
    q
    Pr [hyp];
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    assume forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr [hyp2];
    LEADSTO2Fn R p q Pr [fact2] by MATCH_ACCEPT_TAC (MP
         (SPEC_ALL
            (MP
               (BETA_RULE
                  (SPEC_ALL
                     (SPECL
                        [`\(p:'a->bool) q Pr. !R. (!p' q'. LEADSTO2Fn R p' q' Pr ==> R p' q' Pr)
                ==> R p q Pr`;
                        `R:('a->bool)->('a->bool)->(('a->'a)list)->bool`]
                        IsMonoLEADSTO2)))
               (BETA_RULE
                  (MP (SPEC_ALL LEADSTO2Imply_1)
                     (ASSUME
                        `!(p':'a->bool) q'. LEADSTO2Fn R p' q' Pr ==> R p' q' Pr`)))))
         (ASSUME
            `LEADSTO2Fn (\(p:'a->bool) q Pr.
            !R. (!p' q'. LEADSTO2Fn R p' q' Pr ==> R p' q' Pr)
                    ==> R p q Pr) p q Pr`)), hyp2, hyp;
  qed by RES_TAC, fact, hyp, hyp2, fact2;
qed by REWRITE_TAC [LEADSTO2th], sufficient;
|miz})));;

(*
  |- !p q Pr. LEADSTO2 p q Pr ==> LEADSTO2Fn LEADSTO2 p q Pr
*)
let LEADSTO2Imply2 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q Pr. LEADSTO2 p q Pr ==> LEADSTO2Fn LEADSTO2 p q Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:1995:4:LEADSTO2Imply2:0", {miz|!(p:'a->bool) q Pr. (LEADSTO2 p q Pr ==> LEADSTO2Fn LEADSTO2 p q Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume LEADSTO2 p q Pr [hyp];
  forall p q.
      LEADSTO2Fn (LEADSTO2Fn LEADSTO2) p q Pr
      ==> LEADSTO2Fn LEADSTO2 p q Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [ETA_AX]
       (MP
          (BETA_RULE
             (SPECL
                [`\p q Pr. LEADSTO2Fn LEADSTO2 (p:'a->bool) q Pr`;
                `LEADSTO2:('a->bool)->('a->bool)->(('a->'a)list)->bool`;
                `Pr:('a->'a)list`] IsMonoLEADSTO2))
          (GENL [`p:'a->bool`; `q:'a->bool`]
             (SPEC_ALL LEADSTO2Imply1))));
qed by ACCEPT_TAC
  (UNDISCH
     (GEN_ALL
        (SPEC
           `LEADSTO2Fn (LEADSTO2:('a->bool)->('a->bool)->(('a->'a)list)->bool)`
           (BETA_RULE
              (REWRITE_RULE [LEADSTO2]
                 (ASSUME `LEADSTO2 (p:'a->bool) q Pr`)))))), hyp, fact;
|miz})));;

(*
  |- !p q Pr. LEADSTO2 p q Pr = LEADSTO2Fn LEADSTO2 p q Pr
*)
let LEADSTO2EQs = TAC_PROOF
  (([],
   (`!(p:'a->bool) q Pr. LEADSTO2 p q Pr = LEADSTO2Fn LEADSTO2 p q Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2011:4:LEADSTO2EQs:0", {miz|!(p:'a->bool) q Pr. (LEADSTO2 p q Pr <=> LEADSTO2Fn LEADSTO2 p q Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  LEADSTO2 p q Pr ==> LEADSTO2Fn LEADSTO2 p q Pr [forward] by ACCEPT_TAC (SPEC_ALL LEADSTO2Imply2);
  LEADSTO2Fn LEADSTO2 p q Pr ==> LEADSTO2 p q Pr [backward] by ACCEPT_TAC (SPEC_ALL LEADSTO2Imply1);
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  |- LEADSTO2 = LEADSTO2Fn LEADSTO2
*)
let LEADSTO2EQ =
  (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:2025:4:LEADSTO2EQ:0" {miz|(LEADSTO2 :('a->bool)->('a->bool)->('a->'a)list->bool) =
LEADSTO2Fn (LEADSTO2 :('a->bool)->('a->bool)->('a->'a)list->bool) by REWRITE_RULE [ETA_AX]
  (MK_ABS
     (GEN `p:'a->bool`
        (MK_ABS
           (GEN `q:'a->bool`
              (MK_ABS
                 (GEN `Pr:('a->'a)list` (SPEC_ALL LEADSTO2EQs)))))));
|miz});;

(*
  |- !R. (R = LEADSTO2Fn R) ==> (!p q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr)
*)
let LEADSTO2Thm1_1 = TAC_PROOF
  (([],
   (`!R. (R = LEADSTO2Fn R)
           ==> (!(p:'a->bool) q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2034:4:LEADSTO2Thm1_1:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool). ((R = LEADSTO2Fn R)
==> (forall p q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr))
proof
  let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume R = LEADSTO2Fn R [hyp];
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume LEADSTO2Fn R p q Pr [hyp2];
qed by ONCE_REWRITE_TAC
  [ASSUME
     `R = LEADSTO2Fn (R:('a->bool)->('a->bool)->(('a->'a)list)->bool)`], hyp2;
|miz})));;

(*
  |- !R. (R = LEADSTO2Fn R) ==> (!p q Pr. LEADSTO2 p q Pr ==> R p q Pr)
*)
let LEADSTO2MinFixThm = TAC_PROOF
  (([],
   (`!R. (R = LEADSTO2Fn R)
           ==> (!(p:'a->bool) q Pr. LEADSTO2 p q Pr ==> R p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2047:4:LEADSTO2MinFixThm:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool). ((R = LEADSTO2Fn R) ==> (forall p q Pr. LEADSTO2 p q Pr ==> R p q Pr))
proof
  forall (R :('a->bool)->('a->bool)->('a->'a)list->bool).
      ((R :('a->bool)->('a->bool)->('a->'a)list->bool) =
       LEADSTO2Fn (R :('a->bool)->('a->bool)->('a->'a)list->bool))
      ==> (forall p q Pr.
               (forall (R :('a->bool)->('a->bool)->('a->'a)list->bool).
                    (forall p q.
                         LEADSTO2Fn
                         (R :('a->bool)->('a->bool)->('a->'a)list->bool)
                         p
                         q
                         Pr
                         ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool)
                             p
                             q
                             Pr)
                    ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p
                        q
                        Pr)
               ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr) [sufficient]
  proof
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    assume R = LEADSTO2Fn R [hyp];
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume forall R. (forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==> R p q Pr [hyp2];
    (forall p' q'. LEADSTO2Fn R p' q' Pr ==> R p' q' Pr) ==> R p q Pr [fact] by MATCH_ACCEPT_TAC (SPEC_ALL
         (ASSUME
            `!R. (!(p':'a->bool) q'. LEADSTO2Fn R p' q' Pr ==> R p' q' Pr)
                  ==> R p q Pr`)), hyp2;
    forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr [fact2] by MATCH_ACCEPT_TAC (GENL [`p:'a->bool`; `q:'a->bool`]
         (SPEC_ALL (UNDISCH (SPEC_ALL LEADSTO2Thm1_1)))), hyp;
  qed by RES_TAC, hyp, hyp2, fact, fact2;
qed by REWRITE_TAC [LEADSTO2], sufficient;
|miz})));;

(*
  |- !R.
    (!p q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr) ==>
    (!p q Pr. LEADSTO2 p q Pr ==> R p q Pr)
*)
let LEADSTO2InductThm = TAC_PROOF
  (([],
   (`!R. (!(p:'a->bool) q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr)
             ==> (!p q Pr. LEADSTO2 p q Pr ==> R p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2065:4:LEADSTO2InductThm:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool). ((forall p q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr)
==> (forall p q Pr. LEADSTO2 p q Pr ==> R p q Pr))
proof
  let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
  (forall p q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr)
  ==> (forall p q Pr.
           (forall R.
                (forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr)
                ==> R p q Pr)
           ==> R p q Pr) [sufficient]
  proof
    assume forall p q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr [hyp];
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume forall R. (forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr) ==> R p q Pr [hyp2];
    forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr [fact] by MATCH_ACCEPT_TAC (GENL [`p:'a->bool`; `q:'a->bool`]
         (SPEC_ALL
            (ASSUME
               `!(p:'a->bool) q Pr. LEADSTO2Fn R p q Pr ==> R p q Pr`))), hyp;
  qed by RES_TAC, hyp, hyp2, fact;
qed by REWRITE_TAC [LEADSTO2], sufficient;
|miz})));;

(*
  |- !R Pr.
    LEADSTO2Fam R Pr =
    (!p q.
      ((p ENSURES q)Pr ==> R p q Pr) /\
      (!r. (p ENSURES r)Pr /\ R r q Pr ==> R p q Pr) /\
      (!P. (!p. p In P ==> R p q Pr)    ==> R (LUB P) q Pr)
*)
let LEADSTO2Fam = new_definition
   (`LEADSTO2Fam R Pr =
     !(p:'a->bool) (q:'a->bool).
         ((p ENSURES q) Pr                 ==> R p q Pr) /\
         (!r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
         (!P. (!p. p In P ==> R p q Pr)    ==> R (LUB P) q Pr)`);;

(*
  |- !R Pr. (!p q. LEADSTO2Fn R p q Pr ==> R p q Pr) = LEADSTO2Fam R Pr
*)
let LEADSTO2Fn_EQ_LEADSTO2Fam = TAC_PROOF
  (([],
   (`!R Pr.
      (!(p:'a->bool) q. LEADSTO2Fn R p q Pr ==> R p q Pr) = LEADSTO2Fam R Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2094:4:LEADSTO2Fn_EQ_LEADSTO2Fam:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q. LEADSTO2Fn R p q Pr ==> R p q Pr) <=> LEADSTO2Fam R Pr)
proof
  forall R Pr.
      (forall (p :'a->bool) q.
           ((p :'a->bool) ENSURES q) Pr \/
           (exists r. ((p :'a->bool) ENSURES r) Pr /\ R r q Pr) \/
           (exists P.
                ((p :'a->bool) = LUB P) /\
                (forall (p :'a->bool).
                     (p :'a->bool) In P ==> R (p :'a->bool) q Pr))
           ==> R (p :'a->bool) q Pr) <=>
      (forall (p :'a->bool) q.
           (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
           (forall r.
                ((p :'a->bool) ENSURES r) Pr /\ R r q Pr
                ==> R (p :'a->bool) q Pr) /\
           (forall P.
                (forall (p :'a->bool).
                     (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                ==> R (LUB P) q Pr)) [sufficient]
  proof
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    (forall p q.
         (p ENSURES q) Pr \/
         (exists r. (p ENSURES r) Pr /\ R r q Pr) \/
         (exists P. (p = LUB P) /\ (forall p. p In P ==> R p q Pr))
         ==> R p q Pr)
    ==> (forall p q.
             ((p ENSURES q) Pr ==> R p q Pr) /\
             (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
             (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr)) [forward]
    proof
      now [branch]
        let p q be 'a->bool;
        assume forall p q.
            (p ENSURES q) Pr \/
            (exists r. (p ENSURES r) Pr /\ R r q Pr) \/
            (exists P. (p = LUB P) /\ (forall p. p In P ==> R p q Pr))
            ==> R p q Pr [hyp];
        assume (p ENSURES q) Pr [hyp2];
        thus R p q Pr by RES_TAC, hyp, hyp2;
      end;
      now [branch2]
        let r p q be 'a->bool;
        assume forall p q.
            (p ENSURES q) Pr \/
            (exists r. (p ENSURES r) Pr /\ R r q Pr) \/
            (exists P. (p = LUB P) /\ (forall p. p In P ==> R p q Pr))
            ==> R p q Pr [hyp3];
        assume (p ENSURES r) Pr [hyp4];
        assume R r q Pr [hyp5];
        thus R p q Pr by RES_TAC, hyp3, hyp4, hyp5;
      end;
      now [branch3]
        let P be ('a->bool)->bool;
        let q be 'a->bool;
        assume forall p q.
            (p ENSURES q) Pr \/
            (exists r. (p ENSURES r) Pr /\ R r q Pr) \/
            (exists P. (p = LUB P) /\ (forall p. p In P ==> R p q Pr))
            ==> R p q Pr [hyp6];
        assume forall p. p In P ==> R p q Pr [hyp7];
        thus R (LUB P) q Pr
        proof
          R (LUB P) q Pr [sufficient2] by REWRITE_TAC
            [REWRITE_RULE []
               (SPEC `LUB (P:('a->bool)->bool)`
                  (ASSUME
                     `!p. (p = LUB (P:('a->bool)->bool)) ==>
                       (R:('a->bool)->('a->bool)->(('a->'a)list)->bool) p q Pr`))];
        qed by RES_TAC, hyp6, hyp7, sufficient2;
      end;
    qed by REPEAT STRIP_TAC, branch, branch2, branch3;
    (forall p q.
         ((p ENSURES q) Pr ==> R p q Pr) /\
         (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
         (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr))
    ==> (forall p q.
             (p ENSURES q) Pr \/
             (exists r. (p ENSURES r) Pr /\ R r q Pr) \/
             (exists P. (p = LUB P) /\ (forall p. p In P ==> R p q Pr))
             ==> R p q Pr) [backward]
    proof
      now [branch4]
        let p q be 'a->bool;
        assume forall p q.
            ((p ENSURES q) Pr ==> R p q Pr) /\
            (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
            (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [hyp9];
        assume (p ENSURES q) Pr [hyp10];
        thus R p q Pr by RES_TAC, hyp9, hyp10;
      end;
      now [branch5]
        let r p q be 'a->bool;
        assume forall p q.
            ((p ENSURES q) Pr ==> R p q Pr) /\
            (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
            (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [hyp11];
        assume (p ENSURES r) Pr [hyp12];
        assume R r q Pr [hyp13];
        thus R p q Pr by RES_TAC, hyp11, hyp12, hyp13;
      end;
      now [branch6]
        let P be ('a->bool)->bool;
        let p q be 'a->bool;
        assume forall p q.
            ((p ENSURES q) Pr ==> R p q Pr) /\
            (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
            (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [hyp14];
        assume p = LUB P [hyp15];
        assume forall p. p In P ==> R p q Pr [hyp16];
        thus R p q Pr
        proof
          now [sufficient3]
            assume R (LUB P) q Pr [hyp17];
            thus R p q Pr by ASM_REWRITE_TAC [], hyp15, hyp17;
          end;
        qed by RES_TAC, hyp14, hyp15, hyp16, sufficient3;
      end;
    qed by REPEAT STRIP_TAC, branch4, branch5, branch6;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [LEADSTO2Fam; LEADSTO2Fn], sufficient;
|miz})));;


(*
        Prove that the wanted axioms 1;  2, 3 are really theorems for the found
        fixed point
*)

(*
  |- !p q Pr. (p ENSURES q)Pr ==> LEADSTO2 p q Pr
*)
let LEADSTO2_thm0 = prove_thm
  ("LEADSTO2_thm0",
   (`!(p:'a->bool) q Pr. (p ENSURES q) Pr ==> LEADSTO2 p q Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2121:4:LEADSTO2_thm0:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr ==> LEADSTO2 p q Pr)
proof
  forall (p :'a->bool) q Pr.
      ((p :'a->bool) ENSURES q) Pr
      ==> (forall R.
               (forall (p :'a->bool) q.
                    ((p :'a->bool) ENSURES q) Pr \/
                    (exists r. ((p :'a->bool) ENSURES r) Pr /\ R r q Pr) \/
                    (exists P.
                         ((p :'a->bool) = LUB P) /\
                         (forall (p :'a->bool).
                              (p :'a->bool) In P ==> R (p :'a->bool) q Pr))
                    ==> R (p :'a->bool) q Pr)
               ==> R (p :'a->bool) q Pr) [sufficient]
  proof
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume (p ENSURES q) Pr [hyp];
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    assume forall p q.
        (p ENSURES q) Pr \/
        (exists r. (p ENSURES r) Pr /\ R r q Pr) \/
        (exists P. (p = LUB P) /\ (forall p. p In P ==> R p q Pr))
        ==> R p q Pr [hyp2];
  qed by RES_TAC, hyp, hyp2;
qed by REWRITE_TAC [LEADSTO2; LEADSTO2Fn], sufficient;
|miz})));;

(*
  |- !p r q Pr. (p ENSURES r)Pr /\ LEADSTO2 r q Pr ==> LEADSTO2 p q Pr
*)
let LEADSTO2_thm1 = prove_thm
  ("LEADSTO2_thm1",
   (`!(p:'a->bool) r q Pr.
        (p ENSURES r) Pr /\ (LEADSTO2 r q Pr) ==> (LEADSTO2 p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2132:4:LEADSTO2_thm1:0", {miz|!(p :'a->bool) r q Pr.
    ((p :'a->bool) ENSURES r) Pr /\ LEADSTO2 r q Pr
    ==> LEADSTO2 (p :'a->bool) q Pr [1]
proof
  !r (p :'a->bool) q R Pr.
      (!(p :'a->bool) q.
           (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
           (!r.
                ((p :'a->bool) ENSURES r) Pr /\ R r q Pr
                ==> R (p :'a->bool) q Pr) /\
           (!P.
                (!(p :'a->bool).
                     (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                ==> R (LUB P) q Pr))
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         ((p :'a->bool) ENSURES r) Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (LUB P) q Pr))
               ==> R r q Pr)
      ==> ((p :'a->bool) ENSURES r) Pr
      ==> R (p :'a->bool) q Pr [2]
  proof
    let r p q be 'a->bool;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume !p q.
               ((p ENSURES q) Pr ==> R p q Pr) /\
               (!r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
               (!P. (!p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [3];
    assume !R.
               (!p q.
                    ((p ENSURES q) Pr ==> R p q Pr) /\
                    (!r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
                    (!P. (!p. p In P ==> R p q Pr) ==> R (LUB P) q Pr))
               ==> R r q Pr [4];
    assume (p ENSURES r) Pr [5];
    R r q Pr ==> (!q. R r q Pr ==> R p q Pr) ==> R p r Pr ==> R p q Pr [6]
    proof
      assume R r q Pr [7];
      assume !q. R r q Pr ==> R p q Pr [8];
      assume R p r Pr [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (RES_TAC),5,4,3,9,8,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),5,4,3,6;
  !(p :'a->bool) r q Pr.
      ((p :'a->bool) ENSURES r) Pr /\
      (!R.
           (!(p :'a->bool) q.
                (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
                (!r.
                     ((p :'a->bool) ENSURES r) Pr /\ R r q Pr
                     ==> R (p :'a->bool) q Pr) /\
                (!P.
                     (!(p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                     ==> R (LUB P) q Pr))
           ==> R r q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (!r.
                         ((p :'a->bool) ENSURES r) Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (!P.
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr)
                         ==> R (LUB P) q Pr))
               ==> R (p :'a->bool) q Pr) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEADSTO2; LEADSTO2Fn_EQ_LEADSTO2Fam; LEADSTO2Fam]),10;
|miz})));;


(* Prove:
   |- !P q Pr. (!p. p In P ==> LEADSTO2 p q Pr) ==> LEADSTO2(LUB P)q Pr
*)
let LEADSTO2_thm3_lemma1 = TAC_PROOF
  (([],
   (`(!p:'a->bool. p In P ==>
     (!R.
       (!p q.
         ((p ENSURES q)Pr ==> R p q Pr) /\
         (!r. (p ENSURES r)Pr /\ R r q Pr ==> R p q Pr) /\
         (!P. (!p'. p' In P ==> R p' q Pr) ==> R (LUB P) q Pr)) ==>
       R p q Pr)) ==>
   (!p. p In P ==>
     (!p q.
       ((p ENSURES q)Pr ==> R p q Pr) /\
       (!r. (p ENSURES r)Pr /\ R r q Pr ==> R p q Pr) /\
       (!P. (!p'. p' In P ==> R p' q Pr) ==> R (LUB P) q Pr)) ==>
     R p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2145:4:LEADSTO2_thm3_lemma1:0", {miz|parameter P be ('a->bool)->bool;
parameter R be ('a->bool)->('a->bool)->('a->'a)list->bool;
parameter q be 'a->bool;
parameter Pr be ('a->'a)list;
(forall p.
     p In P
     ==> (forall R.
              (forall p q.
                   ((p ENSURES q) Pr ==> R p q Pr) /\
                   (forall r.
                        (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
                   (forall P.
                        (forall p'. p' In P ==> R p' q Pr)
                        ==> R (LUB P) q Pr))
              ==> R p q Pr))
==> (forall p.
         p In P
         ==> (forall p q.
                  ((p ENSURES q) Pr ==> R p q Pr) /\
                  (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
                  (forall P.
                       (forall p'. p' In P ==> R p' q Pr)
                       ==> R (LUB P) q Pr))
         ==> R p q Pr)
proof
  assume forall p.
      p In P
      ==> (forall R.
               (forall p q.
                    ((p ENSURES q) Pr ==> R p q Pr) /\
                    (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
                    (forall P.
                         (forall p'. p' In P ==> R p' q Pr)
                         ==> R (LUB P) q Pr))
               ==> R p q Pr) [hyp];
  let p be 'a->bool;
  assume p In P [hyp2];
  assume forall p q.
      ((p ENSURES q) Pr ==> R p q Pr) /\
      (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
      (forall P. (forall p'. p' In P ==> R p' q Pr) ==> R (LUB P) q Pr) [hyp3];
qed by RES_TAC, hyp, hyp2, hyp3;
|miz})));;

let LEADSTO2_thm3 = prove_thm
  ("LEADSTO2_thm3",
   (`!(P:('a->bool)->bool) q Pr.
       (!p. p In P ==> LEADSTO2 p q Pr) ==> LEADSTO2 (LUB P) q Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2163:4:LEADSTO2_thm3:0", {miz|!(P:('a->bool)->bool) q Pr. ((forall p. p In P ==> LEADSTO2 p q Pr) ==> LEADSTO2 (LUB P) q Pr)
proof
  let P be ('a->bool)->bool;
  let q be 'a->bool;
  let Pr be ('a->'a)list;
  (forall p.
       p In P
       ==> (forall R.
                (forall p q.
                     ((p ENSURES q) Pr ==> R p q Pr) /\
                     (forall r.
                          (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
                     (forall P.
                          (forall p. p In P ==> R p q Pr)
                          ==> R (LUB P) q Pr))
                ==> R p q Pr))
  ==> (forall R.
           (forall p q.
                ((p ENSURES q) Pr ==> R p q Pr) /\
                (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
                (forall P.
                     (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr))
           ==> R (LUB P) q Pr) [sufficient]
  proof
    assume forall p.
        p In P
        ==> (forall R.
                 (forall p q.
                      ((p ENSURES q) Pr ==> R p q Pr) /\
                      (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
                      (forall P.
                           (forall p. p In P ==> R p q Pr)
                           ==> R (LUB P) q Pr))
                 ==> R p q Pr) [hyp];
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [hyp2];
    forall p. p In P ==> R p q Pr [fact] by MATCH_ACCEPT_TAC (GEN_ALL
         (REWRITE_RULE
            [ASSUME
               `!(p:'a->bool) q.
            ((p ENSURES q)Pr ==> R p q Pr) /\
            (!r. (p ENSURES r)Pr /\ R r q Pr ==> R p q Pr) /\
            (!P. (!p'. p' In P ==> R p' q Pr) ==> R (LUB P) q Pr)`]
            (SPEC_ALL (UNDISCH (SPEC_ALL LEADSTO2_thm3_lemma1))))), hyp2, hyp;
  qed by RES_TAC, hyp, hyp2, fact;
qed by REWRITE_TAC [LEADSTO2; LEADSTO2Fn_EQ_LEADSTO2Fam; LEADSTO2Fam], sufficient;
|miz})));;

let LEADSTO2_thm3a = prove_thm
  ("LEADSTO2_thm3a",
   (`!(P:('a->bool)->bool) q Pr.
       (p = LUB P) /\ (!p. p In P ==> LEADSTO2 p q Pr)
             ==> LEADSTO2 p q Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2178:4:LEADSTO2_thm3a:0", {miz|parameter p be 'a->bool;
forall P q Pr.
    (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr)
    ==> LEADSTO2 p q Pr
proof
  let P be ('a->bool)->bool;
  let q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr) [hyp];
  p = LUB P [part] by MESON_TAC, hyp;
  forall p. p In P ==> LEADSTO2 p q Pr [part2] by MESON_TAC, hyp;
  LEADSTO2 (LUB P) q Pr [fact] by (IMP_RES_TAC LEADSTO2_thm3 THEN FIRST_ASSUM ACCEPT_TAC), part, part2;
qed by ASM_REWRITE_TAC [], part, fact;
|miz})));;

(*
   !p1 p2 q Pr. (LEADSTO2 p1 q Pr) /\ (LEADSTO2 p2 q Pr)
                     ==> (LEADSTO2 (p1 \/* p2) q Pr)
*)

(*
  To prove this we need some general lemmas about expressing two known
  relations as one relation:
*)

(*
  |- !p1 p2 s. (p1 \/* p2)s = LUB(\p. (p = p1) \/ (p = p2))s
*)
let LEADSTO2_thm4_lemma1a = TAC_PROOF
  (([],
   (`!(p1:'a->bool) p2 s. (p1 \/* p2) s = (LUB (\p. (p = p1) \/ (p = p2))) s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2200:4:LEADSTO2_thm4_lemma1a:0", {miz|!(p1 :'a->bool) p2 s.
    ((p1 :'a->bool) \/* p2) s =
    LUB (\p. (p = (p1 :'a->bool)) \/ (p = p2)) s [1]
proof
  let p1 p2 be 'a->bool;
  let s be 'a;
  p1 s ==> (?p. ((p = p1) \/ (p = p2)) /\ p s) [2]
  proof
    assume p1 s [3];
    ((p1 = p1) \/ (p1 = p2)) /\ p1 s [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p1:'a->bool")),3,4;
  p2 s ==> (?p. ((p = p1) \/ (p = p2)) /\ p s) [5]
  proof
    assume p2 s [6];
    ((p2 = p1) \/ (p2 = p2)) /\ p2 s [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "p2:'a->bool")),6,7;
  p1 s \/ p2 s ==> (?p. ((p = p1) \/ (p = p2)) /\ p s) [8]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),2,5;
  !p. p s ==> (p = p1) ==> p1 s \/ p2 s [9]
  proof
    let p be 'a->bool;
    assume p s [10];
    assume p = p1 [11];
  qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [REWRITE_RULE [ASSUME (parse_term "(p:'a->bool) = p1")]
     (ASSUME (parse_term "(p:'a->bool) s"))]),11,10;
  !p. p s ==> (p = p2) ==> p1 s \/ p2 s [12]
  proof
    let p be 'a->bool;
    assume p s [13];
    assume p = p2 [14];
  qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [REWRITE_RULE [ASSUME (parse_term "(p:'a->bool) = p2")]
     (ASSUME (parse_term "(p:'a->bool) s"))]),14,13;
  (?p. ((p = p1) \/ (p = p2)) /\ p s) ==> p1 s \/ p2 s [15]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),9,12;
  p1 s \/ p2 s = (?p. ((p = p1) \/ (p = p2)) /\ p s) [16]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),8,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LUB; OR_def]),16;
|miz})));;

(*
  |- !p1 p2. p1 \/* p2 = LUB(\p. (p = p1) \/ (p = p2))
*)
let LEADSTO2_thm4_lemma1 =  (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:2230:4:LEADSTO2_thm4_lemma1:0" {miz|!(p1:'a->bool) p2. (p1 \/* p2 = LUB (\p. (p = p1) \/ (p = p2))) by GEN_ALL
  (REWRITE_RULE [ETA_AX]
     (MK_ABS (GEN `s:'a` (SPEC_ALL LEADSTO2_thm4_lemma1a))));
|miz});;

(*
  |- !R Pr.
    (!p' q'.
      (p' ENSURES q')Pr \/
      (?r. (p' ENSURES r)Pr /\ R r q' Pr) \/
      (?P. (p' = LUB P) /\ (!p. p In P ==> R p q' Pr)) ==>
      R p' q' Pr) ==>
    (!p q P. (p = LUB P) /\ (!p. p In P ==> R p q Pr) ==> R p q Pr)
*)
let LEADSTO2_thm4_lemma2 = TAC_PROOF
  (([],
   (`!(R:('a->bool)->('a->bool)->(('a->'a)list)->bool) Pr.
     (!p' q'.
        (p' ENSURES q') Pr \/ (?r. (p' ENSURES r) Pr /\ R r q' Pr) \/
        (?P. (p' = LUB P) /\ (!p. p In P ==> R p q' Pr)) ==> R p' q' Pr)
      ==> (!p q P. ((p = LUB P) /\ (!p. p In P ==> R p q Pr)) ==> R p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2242:4:LEADSTO2_thm4_lemma2:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p' q'.
     (p' ENSURES q') Pr \/
     (exists r. (p' ENSURES r) Pr /\ R r q' Pr) \/
     (exists P. (p' = LUB P) /\ (forall p. p In P ==> R p q' Pr))
     ==> R p' q' Pr)
==> (forall p q P.
         (p = LUB P) /\ (forall p. p In P ==> R p q Pr) ==> R p q Pr))
proof
  let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  assume forall p' q'.
      (p' ENSURES q') Pr \/
      (exists r. (p' ENSURES r) Pr /\ R r q' Pr) \/
      (exists P. (p' = LUB P) /\ (forall p. p In P ==> R p q' Pr))
      ==> R p' q' Pr [hyp];
  let p q be 'a->bool;
  let P be ('a->bool)->bool;
  assume (p = LUB P) /\ (forall p. p In P ==> R p q Pr) [hyp2];
  p = LUB P [part] by MESON_TAC, hyp2;
  forall p. p In P ==> R p q Pr [part2] by MESON_TAC, hyp2;
qed by RES_TAC, hyp, part, part2;
|miz})));;

(*
  |- !R p1 p2 q Pr Pr. R p1 q Pr ==> R p2 q Pr ==>
                          (!p. (\p. (p = p1) \/ (p = p2))p ==> R p q Pr)
*)
let LEADSTO2_thm4_lemma3 = TAC_PROOF
  (([],
   (`!R (p1:'a->bool) p2 (q:'a->bool) (Pr:('a->'a)list) (Pr:('a->'a)list).
      R p1 q Pr ==> R p2 q Pr ==>
       (!p. (\p. (p = p1) \/ (p = p2))p ==> R p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2256:4:LEADSTO2_thm4_lemma3:0", {miz|!(R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 p2 q (Pr :('a->'a)list) 
    (Pr :('a->'a)list).
    (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q
    (Pr :('a->'a)list)
    ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q
        (Pr :('a->'a)list)
    ==> (!p.
             (\p. (p = p1) \/ (p = p2)) p
             ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q
                 (Pr :('a->'a)list)) [1]
proof
  !p2 p1 p q (R :('a->bool)->('a->bool)->('a->'a)list->bool) Pr.
      (p = p1)
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr [2]
  proof
    let p2 p1 p q be 'a->bool;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume p = p1 [3];
    assume R p2 q Pr [4];
    assume R p1 q Pr [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
  !p2 p1 p q (R :('a->bool)->('a->bool)->('a->'a)list->bool) Pr.
      (p = p2)
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr [6]
  proof
    let p2 p1 p q be 'a->bool;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume p = p2 [7];
    assume R p2 q Pr [8];
    assume R p1 q Pr [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,7;
  !(R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 p2 q (Pr :('a->'a)list) 
      (Pr :('a->'a)list).
      (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q
      (Pr :('a->'a)list)
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q
          (Pr :('a->'a)list)
      ==> (!p.
               (p = p1) \/ (p = p2)
               ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q
                   (Pr :('a->'a)list)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (BETA_TAC)),10;
|miz})));;

(*
  |- !R p1 p2 q Pr. R p1 q Pr ==> R p2 q Pr ==>
       (!p q P. (p = LUB P) /\ (!p. p In P ==> R p q Pr) ==> R p q Pr) ==>
                 R(p1 \/* p2)q Pr
*)
let LEADSTO2_thm4_lemma4 = TAC_PROOF
  (([],
   (`!R (p1:'a->bool) (p2:'a->bool) (q:'a->bool)  (Pr:('a->'a)list).
      R p1 q Pr ==> R p2 q Pr ==>
       (!p q P. (p = LUB P) /\ (!p. p In P ==> R p q Pr) ==> R p q Pr) ==>
          R (p1 \/* p2) q Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2274:4:LEADSTO2_thm4_lemma4:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool) p1 p2 q Pr. (R p1 q Pr
==> R p2 q Pr
==> (forall p q P.
         (p = LUB P) /\ (forall p. p In P ==> R p q Pr) ==> R p q Pr)
==> R (p1 \/* p2) q Pr)
proof
  forall (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 p2 q Pr.
      (R :('a->bool)->('a->bool)->('a->'a)list->bool) p1 q Pr
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p2 q Pr
      ==> (forall p q P.
               (p = LUB P) /\
               (forall p.
                    P p
                    ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p
                        q
                        Pr)
               ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr)
      ==> (R :('a->bool)->('a->bool)->('a->'a)list->bool) (p1 \/* p2) q
          Pr [sufficient]
  proof
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let p1 p2 q be 'a->bool;
    let Pr be ('a->'a)list;
    assume R p1 q Pr [hyp];
    assume R p2 q Pr [hyp2];
    assume forall p q P. (p = LUB P) /\ (forall p. P p ==> R p q Pr) ==> R p q Pr [hyp3];
  qed by ACCEPT_TAC
    (REWRITE_RULE
       [SYM (SPEC_ALL LEADSTO2_thm4_lemma1);
       UNDISCH_ALL (SPEC_ALL LEADSTO2_thm4_lemma3)]
       (SPECL
          [`(p1:'a->bool) \/* p2`;
          `q:'a->bool`;
          `\p:'a->bool. (p = p1) \/ (p = p2)`]
          (ASSUME
             `!p (q:'a->bool) (P:('a->bool)->bool). (p = LUB P) /\
                       (!p. P p ==> R p q Pr) ==> R p q (Pr:('a->'a)list)`))), hyp, hyp2, hyp3;
qed by REWRITE_TAC [IN], sufficient;
|miz})));;

(*
  Now Prove that the finite disjunction is satisfied
*)

(*
  |- !p1 p2 q Pr.
       LEADSTO2 p1 q Pr /\ LEADSTO2 p2 q Pr ==> LEADSTO2(p1 \/* p2)q Pr
*)
let LEADSTO2_thm4 = prove_thm
  ("LEADSTO2_thm4",
   (`!(p1:'a->bool) p2 q Pr.
       (LEADSTO2 p1 q Pr) /\ (LEADSTO2 p2 q Pr) ==> LEADSTO2 (p1 \/* p2) q Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2298:4:LEADSTO2_thm4:0", {miz|!(p1 :'a->bool) p2 q Pr.
    LEADSTO2 (p1 :'a->bool) q Pr /\ LEADSTO2 p2 q Pr
    ==> LEADSTO2 ((p1 :'a->bool) \/* p2) q Pr [1]
proof
  !R p1 p2 q Pr.
      (!(p :'a->bool) q.
           ((p :'a->bool) ENSURES q) Pr \/
           (?r. ((p :'a->bool) ENSURES r) Pr /\ R r q Pr) \/
           (?P.
                ((p :'a->bool) = LUB P) /\
                (!(p :'a->bool).
                     (p :'a->bool) In P ==> R (p :'a->bool) q Pr))
           ==> R (p :'a->bool) q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    ((p :'a->bool) ENSURES q) Pr \/
                    (?r. ((p :'a->bool) ENSURES r) Pr /\ R r q Pr) \/
                    (?P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr))
                    ==> R (p :'a->bool) q Pr)
               ==> R p2 q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    ((p :'a->bool) ENSURES q) Pr \/
                    (?r. ((p :'a->bool) ENSURES r) Pr /\ R r q Pr) \/
                    (?P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr))
                    ==> R (p :'a->bool) q Pr)
               ==> R p1 q Pr)
      ==> R (p1 \/* p2) q Pr [2]
  proof
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let p1 p2 q be 'a->bool;
    let Pr be ('a->'a)list;
    assume !p q.
               (p ENSURES q) Pr \/
               (?r. (p ENSURES r) Pr /\ R r q Pr) \/
               (?P. (p = LUB P) /\ (!p. p In P ==> R p q Pr))
               ==> R p q Pr [3];
    assume !R.
               (!p q.
                    (p ENSURES q) Pr \/
                    (?r. (p ENSURES r) Pr /\ R r q Pr) \/
                    (?P. (p = LUB P) /\ (!p. p In P ==> R p q Pr))
                    ==> R p q Pr)
               ==> R p2 q Pr [4];
    assume !R.
               (!p q.
                    (p ENSURES q) Pr \/
                    (?r. (p ENSURES r) Pr /\ R r q Pr) \/
                    (?P. (p = LUB P) /\ (!p. p In P ==> R p q Pr))
                    ==> R p q Pr)
               ==> R p1 q Pr [5];
    R p1 q Pr ==> R p2 q Pr ==> R (p1 \/* p2) q Pr [6]
    proof
      assume R p1 q Pr [7];
      assume R p2 q Pr [8];
      (!p q P. (p = LUB P) /\ (!p. p In P ==> R p q Pr) ==> R p q Pr)
      ==> R (p1 \/* p2) q Pr [9]
      proof
        assume !p q P.
                   (p = LUB P) /\ (!p. p In P ==> R p q Pr)
                   ==> R p q Pr [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ACCEPT_TAC (UNDISCH_ALL (SPEC_ALL LEADSTO2_thm4_lemma4))),5,4,3,8,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC (UNDISCH (SPEC_ALL LEADSTO2_thm4_lemma2))),5,4,3,8,7,9;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),5,4,3,6;
  !p1 p2 q Pr.
      (!R.
           (!(p :'a->bool) q.
                ((p :'a->bool) ENSURES q) Pr \/
                (?r. ((p :'a->bool) ENSURES r) Pr /\ R r q Pr) \/
                (?P.
                     ((p :'a->bool) = LUB P) /\
                     (!(p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr))
                ==> R (p :'a->bool) q Pr)
           ==> R p1 q Pr) /\
      (!R.
           (!(p :'a->bool) q.
                ((p :'a->bool) ENSURES q) Pr \/
                (?r. ((p :'a->bool) ENSURES r) Pr /\ R r q Pr) \/
                (?P.
                     ((p :'a->bool) = LUB P) /\
                     (!(p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr))
                ==> R (p :'a->bool) q Pr)
           ==> R p2 q Pr)
      ==> (!R.
               (!(p :'a->bool) q.
                    ((p :'a->bool) ENSURES q) Pr \/
                    (?r. ((p :'a->bool) ENSURES r) Pr /\ R r q Pr) \/
                    (?P.
                         ((p :'a->bool) = LUB P) /\
                         (!(p :'a->bool).
                              (p :'a->bool) In P
                              ==> R (p :'a->bool) q Pr))
                    ==> R (p :'a->bool) q Pr)
               ==> R (p1 \/* p2) q Pr) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEADSTO2; LEADSTO2Fn]),11;
|miz})));;


(* Prove:

   This is more difficult and we need to use structural induction

*)

(*
  Prove the induction theorem:
  |- !X p q Pr.
      (!p q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r. (p ENSURES r)Pr /\ X r q Pr ==> X p q Pr) /\
        (!P. (!p. p In P ==> X p q Pr) ==> X(LUB P)q Pr))
     ==>
      LEADSTO2 p q Pr ==> X p q Pr
*)
let LEADSTO2_thm8 = prove_thm
  ("LEADSTO2_thm8",
   (`!X (p:'a->bool) q Pr.
      (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r. (p ENSURES r)Pr /\ X r q Pr ==> (X p q Pr)) /\
        (!P. (!p. p In P ==> X p q Pr) ==> (X (LUB P) q Pr)))
     ==> ((LEADSTO2 p q Pr) ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2326:4:LEADSTO2_thm8:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r. (p ENSURES r) Pr /\ X r q Pr ==> X p q Pr) /\
     (forall P. (forall p. p In P ==> X p q Pr) ==> X (LUB P) q Pr))
==> LEADSTO2 p q Pr
==> X p q Pr)
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall p q.
      ((p ENSURES q) Pr ==> X p q Pr) /\
      (forall r. (p ENSURES r) Pr /\ X r q Pr ==> X p q Pr) /\
      (forall P. (forall p. p In P ==> X p q Pr) ==> X (LUB P) q Pr) [hyp];
  assume LEADSTO2 p q Pr [hyp2];
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r. (p ENSURES r) Pr /\ X r q Pr ==> X p q Pr) /\
       (forall P. (forall p. p In P ==> X p q Pr) ==> X (LUB P) q Pr))
  ==> X p q Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL CONJ_ASSOC)]
       (BETA_RULE
          (SPEC
             `\(p:'a->bool) (q:'a->bool) (Pr:('a->'a)list). X p q Pr:bool`
             (REWRITE_RULE [LEADSTO2; LEADSTO2Fn_EQ_LEADSTO2Fam; LEADSTO2Fam]
                (ASSUME `LEADSTO2 (p:'a->bool) q Pr`))))), hyp2;
qed by RES_TAC, hyp, hyp2, fact;
|miz})));;

(*
  We now use LEADSTO2_thm8 to prove a slightly modified writing of the wanted
  theorem:

     !p q Pr. (LEADSTO2 p q Pr) ==> (!r. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr)

*)

(*
  We get by specialization:

  |- (!p' q'.

       ((p' ENSURES q')Pr ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p' r Pr)) /\

       (!r.
         (p' ENSURES r)Pr /\ (!r'. LEADSTO2 q' r' Pr ==> LEADSTO2 r r' Pr)
            ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p' r Pr)) /\

       (!P.
         (!p''. p'' In P ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p'' r Pr))
            ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2(LUB P)r Pr)))

    ==>

      LEADSTO2 p q Pr ==> (!r. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr)

*)

let LEADSTO2_thm2a = (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:2371:4:LEADSTO2_thm2a:0" {miz|parameter q p be 'a->bool;
parameter Pr be ('a->'a)list;
(forall p q.
     ((p ENSURES q) Pr
      ==> (forall r. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr)) /\
     (forall r.
          (p ENSURES r) Pr /\
          (forall r'. LEADSTO2 q r' Pr ==> LEADSTO2 r r' Pr)
          ==> (forall r. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr)) /\
     (forall P.
          (forall p.
               p In P
               ==> (forall r. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr))
          ==> (forall r. LEADSTO2 q r Pr ==> LEADSTO2 (LUB P) r Pr)))
==> LEADSTO2 p q Pr
==> (forall r. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr) by BETA_RULE
  (SPECL
     [`\p q Pr. !r:'a->bool. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr`;
     `p:'a->bool`;
     `q:'a->bool`;
     `Pr:('a->'a)list`] LEADSTO2_thm8);
|miz});;

(*
  We prove the implications of Rel_thm2a:
*)

(*
  |- !p' q'. (p' ENSURES q')Pr ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p' r Pr)
*)
let LEADSTO2_thm2b = TAC_PROOF
  (([],
   (`!(p':'a->bool) q'.
     ((p' ENSURES q')Pr ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p' r Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2382:4:LEADSTO2_thm2b:0", {miz|parameter Pr be ('a->'a)list;
forall p' q'.
    (p' ENSURES q') Pr
    ==> (forall r. LEADSTO2 q' r Pr ==> LEADSTO2 p' r Pr)
proof
  let p' q' be 'a->bool;
  assume (p' ENSURES q') Pr [hyp];
  let r be 'a->bool;
  assume LEADSTO2 q' r Pr [hyp2];
qed by IMP_RES_TAC LEADSTO2_thm1, hyp, hyp2;
|miz})));;

(*
  |- !p' q' r.
    (p' ENSURES r)Pr /\ (!r'. LEADSTO2 q' r' Pr ==> LEADSTO2 r r' Pr) ==>
    (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p' r Pr)
*)
let LEADSTO2_thm2c = TAC_PROOF
  (([],
   (`!(p':'a->bool) q'.
     (!r.
       (p' ENSURES r)Pr /\ (!r'. LEADSTO2 q' r' Pr ==> LEADSTO2 r r' Pr) ==>
       (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p' r Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2394:4:LEADSTO2_thm2c:0", {miz|parameter Pr be ('a->'a)list;
forall p' q' r.
    (p' ENSURES r) Pr /\
    (forall r'. LEADSTO2 q' r' Pr ==> LEADSTO2 r r' Pr)
    ==> (forall r. LEADSTO2 q' r Pr ==> LEADSTO2 p' r Pr)
proof
  now [sufficient]
    let q' r p' r' be 'a->bool;
    assume (p' ENSURES r) Pr [hyp];
    assume forall r'. LEADSTO2 q' r' Pr ==> LEADSTO2 r r' Pr [hyp2];
    assume LEADSTO2 q' r' Pr [hyp3];
    thus LEADSTO2 p' r' Pr
    proof
      LEADSTO2 r r' Pr [fact] by MATCH_MP_TAC, hyp2, hyp3;
    qed by IMP_RES_TAC LEADSTO2_thm1, hyp, hyp2, hyp3, fact;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz})));;

(*
  |- !p' q' P.
      (!p''. p'' In P ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p'' r Pr)) ==>
         (!r. LEADSTO2 q' r Pr ==> LEADSTO2(LUB P)r Pr)
*)
let LEADSTO2_thm2d_lemma1 = TAC_PROOF
  (([],
   (`!(q':'a->bool) r Pr.
     LEADSTO2 q' r Pr ==>
      (!p'':'a->bool. p'' In P ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p'' r Pr))
          ==> (!p'':'a->bool. p'' In P ==> LEADSTO2 p'' r Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2409:4:LEADSTO2_thm2d_lemma1:0", {miz|parameter P be ('a->bool)->bool;
forall q' r Pr.
    LEADSTO2 q' r Pr
    ==> (forall p''.
             p'' In P
             ==> (forall r. LEADSTO2 q' r Pr ==> LEADSTO2 p'' r Pr))
    ==> (forall p''. p'' In P ==> LEADSTO2 p'' r Pr)
proof
  let q' r be 'a->bool;
  let Pr be ('a->'a)list;
  assume LEADSTO2 q' r Pr [hyp];
  assume forall p''.
      p'' In P ==> (forall r. LEADSTO2 q' r Pr ==> LEADSTO2 p'' r Pr) [hyp2];
  let p'' be 'a->bool;
  assume p'' In P [hyp3];
qed by RES_TAC, hyp, hyp2, hyp3;
|miz})));;

let LEADSTO2_thm2d = TAC_PROOF
  (([],
   (`!(p':'a->bool) q'.
      (!P:('a->bool)->bool.
       (!p''. p'' In P ==> (!r. LEADSTO2 q' r Pr ==> LEADSTO2 p'' r Pr)) ==>
       (!r. LEADSTO2 q' r Pr ==> LEADSTO2(LUB P)r Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2418:4:LEADSTO2_thm2d:0", {miz|parameter Pr be ('a->'a)list;
!(p':'a->bool) q' P. ((forall p''.
     p'' In P ==> (forall r. LEADSTO2 q' r Pr ==> LEADSTO2 p'' r Pr))
==> (forall r. LEADSTO2 q' r Pr ==> LEADSTO2 (LUB P) r Pr))
proof
  let p' q' be 'a->bool;
  let P be ('a->bool)->bool;
  assume forall p''.
      p'' In P ==> (forall r. LEADSTO2 q' r Pr ==> LEADSTO2 p'' r Pr) [hyp];
  let r be 'a->bool;
  assume LEADSTO2 q' r Pr [hyp2];
  forall p''. p'' In P ==> LEADSTO2 p'' r Pr [fact] by (IMP_RES_TAC LEADSTO2_thm2d_lemma1 THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2;
qed by IMP_RES_TAC LEADSTO2_thm3, hyp, hyp2, fact;
|miz})));;

(*
  Hence by rewriting we get:

  |- LEADSTO2 p q Pr ==> (!r. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr)

*)
let LEADSTO2_thm2e =
(Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:2434:4:LEADSTO2_thm2e:0" {miz|parameter q p be 'a->bool;
parameter Pr be ('a->'a)list;
LEADSTO2 p q Pr ==> (forall r. LEADSTO2 q r Pr ==> LEADSTO2 p r Pr) by REWRITE_RULE [LEADSTO2_thm2b; LEADSTO2_thm2c; LEADSTO2_thm2d] LEADSTO2_thm2a;
|miz});;

(* Now we may Prove:

  |- !p r q Pr. LEADSTO2 p r Pr /\ LEADSTO2 r q Pr ==> LEADSTO2 p q Pr

*)
let LEADSTO2_thm2 = prove_thm
  ("LEADSTO2_thm2",
   (`!(p:'a->bool) r q Pr.
       (LEADSTO2 p r Pr) /\ (LEADSTO2 r q Pr) ==> (LEADSTO2 p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2442:4:LEADSTO2_thm2:0", {miz|!(p:'a->bool) r q Pr. (LEADSTO2 p r Pr /\ LEADSTO2 r q Pr ==> LEADSTO2 p q Pr)
proof
  let p r q be 'a->bool;
  let Pr be ('a->'a)list;
  assume LEADSTO2 p r Pr /\ LEADSTO2 r q Pr [hyp];
  LEADSTO2 p r Pr [part] by MESON_TAC, hyp;
  LEADSTO2 r q Pr [part2] by MESON_TAC, hyp;
qed by IMP_RES_TAC LEADSTO2_thm2e, part, part2;
|miz})));;

(*
  |- !p q Pr.
    (p ENSURES q)Pr \/
    (?r. LEADSTO2 p r Pr /\ LEADSTO2 r q Pr) \/
    (?P. (p = LUB P) /\ (!p. p In P ==> LEADSTO2 p q Pr))
   =
    LEADSTO2 p q Pr
*)
let LEADSTO2_thm5 = prove_thm
  ("LEADSTO2_thm5",
   (`!(p:'a->bool) q Pr.
       ((p ENSURES q)Pr \/
        (?r. (LEADSTO2 p r Pr) /\ (LEADSTO2 r q Pr)) \/
        (?P. (p = (LUB P)) /\ (!p. p In P ==> LEADSTO2 p q Pr)))
      =
       (LEADSTO2 p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2457:4:LEADSTO2_thm5:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr \/
(exists r. LEADSTO2 p r Pr /\ LEADSTO2 r q Pr) \/
(exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr)) <=>
LEADSTO2 p q Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (p ENSURES q) Pr \/
  (exists r. LEADSTO2 p r Pr /\ LEADSTO2 r q Pr) \/
  (exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr))
  ==> LEADSTO2 p q Pr [forward]
  proof
    now [branch]
      assume (p ENSURES q) Pr [hyp];
      thus LEADSTO2 p q Pr by ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO2_thm0)), hyp;
    end;
    now [branch2]
      let r be 'a->bool;
      assume LEADSTO2 p r Pr [hyp2];
      assume LEADSTO2 r q Pr [hyp3];
      thus LEADSTO2 p q Pr by IMP_RES_TAC LEADSTO2_thm2, hyp2, hyp3;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp4];
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp5];
      thus LEADSTO2 p q Pr
      proof
        LEADSTO2 (LUB P) q Pr [fact] by (IMP_RES_TAC LEADSTO2_thm3 THEN FIRST_ASSUM ACCEPT_TAC), hyp4, hyp5;
      qed by ASM_REWRITE_TAC [], hyp4, fact;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  now [backward]
    assume LEADSTO2 p q Pr [hyp6];
    thus (p ENSURES q) Pr \/
    (exists r. LEADSTO2 p r Pr /\ LEADSTO2 r q Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr))
    proof
      exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr) [sufficient2]
      proof
        take \p'. if p = p' then true else false;
        (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
        (forall p'. (if p = p' then true else false) ==> LEADSTO2 p' q Pr) [sufficient3]
        proof
          thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp6;
          thus forall p'. (if p = p' then true else false) ==> LEADSTO2 p' q Pr
          proof
            forall p'. (p = p') ==> LEADSTO2 p' q Pr [sufficient4]
            proof
              let p' be 'a->bool;
              assume p = p' [hyp7];
            qed by ACCEPT_TAC
              (ONCE_REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
                 (ASSUME `LEADSTO2 (p:'a->bool) q Pr`)), hyp6, hyp7;
          qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient4;
        end;
      qed by REWRITE_TAC [LUB; IN], sufficient3;
      (exists r. LEADSTO2 p r Pr /\ LEADSTO2 r q Pr) \/
      (exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr)) [sufficient] by DISJ2_TAC, hyp6, sufficient2;
    qed by DISJ2_TAC, hyp6, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  |- !p q Pr.
    (p ENSURES q)Pr \/
    (?r. (p ENSURES r)Pr /\ LEADSTO2 r q Pr) \/
    (?P. (p = ?*  P) /\ (!i. LEADSTO2(P i)q Pr))
   =
    LEADSTO2 p q Pr
*)
let LEADSTO2_thm6 = prove_thm
  ("LEADSTO2_thm6",
   (`!(p:'a->bool) q Pr.
       ((p ENSURES q)Pr \/
        (?r. (p ENSURES r)Pr /\ (LEADSTO2 r q Pr)) \/
        (?P. (p = (LUB P)) /\ (!p. p In P ==> LEADSTO2 p q Pr)))
      =
       (LEADSTO2 p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2503:4:LEADSTO2_thm6:0", {miz|!(p:'a->bool) q Pr. ((p ENSURES q) Pr \/
(exists r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr) \/
(exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr)) <=>
LEADSTO2 p q Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (p ENSURES q) Pr \/
  (exists r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr) \/
  (exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr))
  ==> LEADSTO2 p q Pr [forward]
  proof
    now [branch]
      assume (p ENSURES q) Pr [hyp];
      thus LEADSTO2 p q Pr by ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO2_thm0)), hyp;
    end;
    now [branch2]
      let r be 'a->bool;
      assume (p ENSURES r) Pr [hyp2];
      assume LEADSTO2 r q Pr [hyp3];
      thus LEADSTO2 p q Pr by IMP_RES_TAC LEADSTO2_thm1, hyp2, hyp3;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      assume p = LUB P [hyp4];
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp5];
      thus LEADSTO2 p q Pr
      proof
        LEADSTO2 (LUB P) q Pr [fact] by (IMP_RES_TAC LEADSTO2_thm3 THEN FIRST_ASSUM ACCEPT_TAC), hyp4, hyp5;
      qed by ASM_REWRITE_TAC [], hyp4, fact;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  now [backward]
    assume LEADSTO2 p q Pr [hyp6];
    thus (p ENSURES q) Pr \/
    (exists r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr) \/
    (exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr))
    proof
      exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr) [sufficient2]
      proof
        take \p'. if p = p' then true else false;
        (p = (\s. exists p'. (if p = p' then true else false) /\ p' s)) /\
        (forall p'. (if p = p' then true else false) ==> LEADSTO2 p' q Pr) [sufficient3]
        proof
          thus p = (\s. exists p'. (if p = p' then true else false) /\ p' s) by ACCEPT_TAC (SPEC_ALL LEADSTO_thm5_lemma2), hyp6;
          thus forall p'. (if p = p' then true else false) ==> LEADSTO2 p' q Pr
          proof
            forall p'. (p = p') ==> LEADSTO2 p' q Pr [sufficient4]
            proof
              let p' be 'a->bool;
              assume p = p' [hyp7];
            qed by ACCEPT_TAC
              (ONCE_REWRITE_RULE [ASSUME `(p:'a->bool) = p'`]
                 (ASSUME `LEADSTO2 (p:'a->bool) q Pr`)), hyp6, hyp7;
          qed by REWRITE_TAC [LEADSTO_thm5_lemma3], sufficient4;
        end;
      qed by REWRITE_TAC [LUB; IN], sufficient3;
      (exists r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr) \/
      (exists P. (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr)) [sufficient] by DISJ2_TAC, hyp6, sufficient2;
    qed by DISJ2_TAC, hyp6, sufficient;
  end;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  Now we are able to prove another induction principle
*)

(*
  We need a lemma

*)
let LEADSTO2_thm7_lemma01 = TAC_PROOF
  (([],
  (`(!p':'a->bool.
      p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr))
    =
     ((!p'. p' In P ==> LEADSTO2 p' q Pr) /\
      (!p'. p' In P ==> LEADSTO2 p' q Pr ==> X p' q Pr))`)),
  (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2549:4:LEADSTO2_thm7_lemma01:0", {miz|parameter P be ('a->bool)->bool;
parameter X be ('a->bool)->('a->bool)->('a->'a)list->bool;
parameter q be 'a->bool;
parameter Pr be ('a->'a)list;
(forall p'.
     p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr)) <=>
(forall p'. p' In P ==> LEADSTO2 p' q Pr) /\
(forall p'. p' In P ==> LEADSTO2 p' q Pr ==> X p' q Pr)
proof
  (forall p'.
       p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr))
  ==> (forall p'. p' In P ==> LEADSTO2 p' q Pr) /\
      (forall p'. p' In P ==> LEADSTO2 p' q Pr ==> X p' q Pr) [forward]
  proof
    now [first]
      let p' be 'a->bool;
      assume forall p'.
          p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr) [hyp];
      assume p' In P [hyp2];
      thus LEADSTO2 p' q Pr by RES_TAC, hyp, hyp2;
    end;
    now [second]
      let p' be 'a->bool;
      assume forall p'.
          p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr) [hyp3];
      assume p' In P [hyp4];
      assume LEADSTO2 p' q Pr [hyp5];
      thus X p' q Pr by RES_TAC, hyp3, hyp4, hyp5;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (forall p'. p' In P ==> LEADSTO2 p' q Pr) /\
  (forall p'. p' In P ==> LEADSTO2 p' q Pr ==> X p' q Pr)
  ==> (forall p'.
           p' In P
           ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr)) [backward]
  proof
    now [first2]
      let p' be 'a->bool;
      assume forall p'. p' In P ==> LEADSTO2 p' q Pr [hyp6];
      assume forall p'. p' In P ==> LEADSTO2 p' q Pr ==> X p' q Pr [hyp7];
      assume p' In P [hyp8];
      thus LEADSTO2 p' q Pr by RES_TAC, hyp6, hyp7, hyp8;
    end;
    now [second2]
      let p' be 'a->bool;
      assume forall p'. p' In P ==> LEADSTO2 p' q Pr [hyp9];
      assume forall p'. p' In P ==> LEADSTO2 p' q Pr ==> X p' q Pr [hyp10];
      assume p' In P [hyp11];
      assume LEADSTO2 p' q Pr [hyp12];
      thus X p' q Pr by RES_TAC, hyp9, hyp10, hyp11, hyp12;
    end;
  qed by REPEAT STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO2_thm7_lemma = TAC_PROOF
  (([],
   (`!X Pr.
     (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r.
          (p ENSURES r)Pr /\
          LEADSTO2 r q Pr /\
          (LEADSTO2 r q Pr ==> X r q Pr) ==>
          LEADSTO2 p q Pr ==>
          X p q Pr) /\
        (!P.
          (!p. p In P ==> LEADSTO2 p q Pr) /\
          (!p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr) ==>
          LEADSTO2(LUB P)q Pr ==>
          X(LUB P)q Pr))
    =
     (!(p:'a->bool) q.
         ((p ENSURES q)Pr ==>
          LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
         (!r.
           (p ENSURES r)Pr /\
           LEADSTO2 r q Pr /\
           (LEADSTO2 r q Pr ==> X r q Pr) ==>
           LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
         (!P.
           (!p'.
             p' In P ==>
             LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr)) ==>
           LEADSTO2(LUB P)q Pr /\ (LEADSTO2(LUB P)q Pr ==> X(LUB P)q Pr)))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2560:4:LEADSTO2_thm7_lemma:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\
          LEADSTO2 r q Pr /\
          (LEADSTO2 r q Pr ==> X r q Pr)
          ==> LEADSTO2 p q Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> LEADSTO2 p q Pr) /\
          (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
          ==> LEADSTO2 (LUB P) q Pr
          ==> X (LUB P) q Pr)) <=>
(forall p q.
     ((p ENSURES q) Pr
      ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
     (forall r.
          (p ENSURES r) Pr /\
          LEADSTO2 r q Pr /\
          (LEADSTO2 r q Pr ==> X r q Pr)
          ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
     (forall P.
          (forall p'.
               p' In P
               ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr))
          ==> LEADSTO2 (LUB P) q Pr /\
              (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q Pr))))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p ENSURES r) Pr /\
            LEADSTO2 r q Pr /\
            (LEADSTO2 r q Pr ==> X r q Pr)
            ==> LEADSTO2 p q Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> LEADSTO2 p q Pr) /\
            (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
            ==> LEADSTO2 (LUB P) q Pr
            ==> X (LUB P) q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr
            ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
           (forall r.
                (p ENSURES r) Pr /\
                LEADSTO2 r q Pr /\
                (LEADSTO2 r q Pr ==> X r q Pr)
                ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
           (forall P.
                (forall p'.
                     p' In P
                     ==> LEADSTO2 p' q Pr /\
                         (LEADSTO2 p' q Pr ==> X p' q Pr))
                ==> LEADSTO2 (LUB P) q Pr /\
                    (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q Pr))) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr
               ==> X (LUB P) q Pr) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus LEADSTO2 p q Pr by IMP_RES_TAC LEADSTO2_thm0, hyp, hyp2;
    end;
    now [branch2]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr
               ==> X (LUB P) q Pr) [hyp3];
      assume (p ENSURES q) Pr [hyp4];
      assume LEADSTO2 p q Pr [hyp5];
      thus X p q Pr by RES_TAC, hyp3, hyp4, hyp5;
    end;
    now [branch3]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr
               ==> X (LUB P) q Pr) [hyp6];
      assume (p ENSURES r) Pr [hyp7];
      assume LEADSTO2 r q Pr [hyp8];
      assume LEADSTO2 r q Pr ==> X r q Pr [hyp9];
      thus LEADSTO2 p q Pr by IMP_RES_TAC LEADSTO2_thm1, hyp6, hyp7, hyp8, hyp9;
    end;
    now [branch4]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr
               ==> X (LUB P) q Pr) [hyp10];
      assume (p ENSURES r) Pr [hyp11];
      assume LEADSTO2 r q Pr [hyp12];
      assume LEADSTO2 r q Pr ==> X r q Pr [hyp13];
      assume LEADSTO2 p q Pr [hyp14];
      thus X p q Pr by RES_TAC, hyp10, hyp11, hyp12, hyp13, hyp14;
    end;
    now [branch5]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr
               ==> X (LUB P) q Pr) [hyp15];
      assume forall p'.
          p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr) [hyp16];
      thus LEADSTO2 (LUB P) q Pr
      proof
        now [sufficient]
          assume forall p'. p' In P ==> LEADSTO2 p' q Pr [hyp17];
          assume forall p'. p' In P ==> LEADSTO2 p' q Pr ==> X p' q Pr [hyp18];
          thus LEADSTO2 (LUB P) q Pr by IMP_RES_TAC LEADSTO2_thm3, hyp15, hyp16, hyp17, hyp18;
        end;
      qed by STRIP_ASSUME_TAC
        (REWRITE_RULE [LEADSTO2_thm7_lemma01]
           (ASSUME
              `!p':'a->bool. p' In P
               ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr)`)), hyp15, hyp16, sufficient;
    end;
    now [branch6]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr
               ==> X (LUB P) q Pr) [hyp19];
      assume forall p'.
          p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr) [hyp20];
      assume LEADSTO2 (LUB P) q Pr [hyp21];
      thus X (LUB P) q Pr
      proof
        now [sufficient2]
          assume forall p'. p' In P ==> LEADSTO2 p' q Pr [hyp22];
          assume forall p'. p' In P ==> LEADSTO2 p' q Pr ==> X p' q Pr [hyp23];
          thus X (LUB P) q Pr by RES_TAC, hyp19, hyp20, hyp21, hyp22, hyp23;
        end;
      qed by STRIP_ASSUME_TAC
        (REWRITE_RULE [LEADSTO2_thm7_lemma01]
           (ASSUME
              `!p':'a->bool. p' In P
               ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr)`)), hyp19, hyp20, hyp21, sufficient2;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
  (forall p q.
       ((p ENSURES q) Pr
        ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
       (forall r.
            (p ENSURES r) Pr /\
            LEADSTO2 r q Pr /\
            (LEADSTO2 r q Pr ==> X r q Pr)
            ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
       (forall P.
            (forall p'.
                 p' In P
                 ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr))
            ==> LEADSTO2 (LUB P) q Pr /\
                (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q Pr)))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p ENSURES r) Pr /\
                LEADSTO2 r q Pr /\
                (LEADSTO2 r q Pr ==> X r q Pr)
                ==> LEADSTO2 p q Pr
                ==> X p q Pr) /\
           (forall P.
                (forall p. p In P ==> LEADSTO2 p q Pr) /\
                (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
                ==> LEADSTO2 (LUB P) q Pr
                ==> X (LUB P) q Pr)) [backward]
  proof
    now [branch7]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
          (forall P.
               (forall p'.
                    p' In P
                    ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr))
               ==> LEADSTO2 (LUB P) q Pr /\
                   (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q Pr)) [hyp24];
      assume (p ENSURES q) Pr [hyp25];
      thus X p q Pr by RES_TAC, hyp24, hyp25;
    end;
    now [branch8]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
          (forall P.
               (forall p'.
                    p' In P
                    ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr))
               ==> LEADSTO2 (LUB P) q Pr /\
                   (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q Pr)) [hyp26];
      assume (p ENSURES r) Pr [hyp27];
      assume LEADSTO2 r q Pr [hyp28];
      assume LEADSTO2 r q Pr ==> X r q Pr [hyp29];
      assume LEADSTO2 p q Pr [hyp30];
      thus X p q Pr by RES_TAC, hyp26, hyp27, hyp28, hyp29, hyp30;
    end;
    now [branch9]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q Pr)
               ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr)) /\
          (forall P.
               (forall p'.
                    p' In P
                    ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q Pr))
               ==> LEADSTO2 (LUB P) q Pr /\
                   (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q Pr)) [hyp31];
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp32];
      assume forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr [hyp33];
      assume LEADSTO2 (LUB P) q Pr [hyp34];
      thus X (LUB P) q Pr
      proof
        forall p. p In P ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM LEADSTO2_thm7_lemma01]
             (CONJ (ASSUME `!p:'a->bool. p In P ==> LEADSTO2 p q Pr`)
                (ASSUME
                   `!p:'a->bool. p In P ==> LEADSTO2 p q Pr ==> X p q Pr`))), hyp33, hyp32;
      qed by RES_TAC, hyp31, hyp32, hyp33, hyp34, fact;
    end;
  qed by REPEAT STRIP_TAC, branch7, branch8, branch9;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  The induction theorem:

  |- !X p q Pr.

    (!p q.

      ((p ENSURES q)Pr ==> X p q Pr) /\

      (!r.
        (p ENSURES r)Pr /\ LEADSTO2 r q Pr /\ (LEADSTO2 r q Pr ==> X r q Pr)
            ==> LEADSTO2 p q Pr ==> X p q Pr) /\

      (!P.
        (!p. p In P ==> LEADSTO2 p q Pr) /\
        (!p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
            ==> LEADSTO2(LUB P)q Pr ==> X(LUB P)q Pr))
   ==>

    LEADSTO2 p q Pr ==> X p q Pr

*)
let LEADSTO2_thm7 = prove_thm
  ("LEADSTO2_thm7",
   (`!X (p:'a->bool) q Pr.
      (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r. (p ENSURES r)Pr /\ (LEADSTO2 r q Pr) /\
             ((LEADSTO2 r q Pr) ==> X r q Pr)
            ==> ((LEADSTO2 p q Pr) ==> X p q Pr)) /\
        (!P. (!p. p In P ==> LEADSTO2 p q Pr) /\
             (!p.  p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
            ==> ((LEADSTO2 (LUB P) q Pr) ==> X (LUB P) q Pr)))
     ==> ((LEADSTO2 p q Pr) ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2644:4:LEADSTO2_thm7:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\
          LEADSTO2 r q Pr /\
          (LEADSTO2 r q Pr ==> X r q Pr)
          ==> LEADSTO2 p q Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> LEADSTO2 p q Pr) /\
          (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
          ==> LEADSTO2 (LUB P) q Pr
          ==> X (LUB P) q Pr))
==> LEADSTO2 p q Pr
==> X p q Pr)
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall p q.
      ((p ENSURES q) Pr ==> X p q Pr) /\
      (forall r.
           (p ENSURES r) Pr /\
           LEADSTO2 r q Pr /\
           (LEADSTO2 r q Pr ==> X r q Pr)
           ==> LEADSTO2 p q Pr
           ==> X p q Pr) /\
      (forall P.
           (forall p. p In P ==> LEADSTO2 p q Pr) /\
           (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
           ==> LEADSTO2 (LUB P) q Pr
           ==> X (LUB P) q Pr) [hyp];
  assume LEADSTO2 p q Pr [hyp2];
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p ENSURES r) Pr /\
            LEADSTO2 r q Pr /\
            (LEADSTO2 r q Pr ==> X r q Pr)
            ==> LEADSTO2 p q Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> LEADSTO2 p q Pr) /\
            (forall p. p In P ==> LEADSTO2 p q Pr ==> X p q Pr)
            ==> LEADSTO2 (LUB P) q Pr
            ==> X (LUB P) q Pr))
  ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL LEADSTO2_thm7_lemma)]
       (BETA_RULE
          (SPEC
             `\(p:'a->bool) q Pr. (LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q Pr))`
             (REWRITE_RULE [LEADSTO2; LEADSTO2Fn_EQ_LEADSTO2Fam; LEADSTO2Fam]
                (ASSUME `LEADSTO2 (p:'a->bool) q Pr`))))), hyp2;
qed by RES_TAC, hyp, hyp2, fact;
|miz})));;

(*
  Finally we want to prove that LEADSTO is equal to LEADSTO2:
*)

(*
  We do the proving as two implication proofs:
*)

(*
  |- !R Pr.
    (!p q.
      ((p ENSURES q)Pr ==> R p q Pr) /\
      (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
      (!P. (!p. p In P ==> R p q Pr) ==> R(LUB P)q Pr))
   ==>
    (!p q.
      ((p ENSURES q)Pr ==> R p q Pr) /\
      (!r. (p ENSURES r)Pr /\ R r q Pr ==> R p q Pr) /\
      (!P. (!p. p In P ==> R p q Pr) ==> R(LUB P)q Pr))

*)
let LEADSTO_EQ_LEADSTO2a = TAC_PROOF
  (([],
   (`!R (Pr:('a->'a)list).
       (!p q. ((p ENSURES q)Pr ==> R p q Pr) /\
              (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
              (!P. (!p. p In P ==> R p q Pr) ==> R (LUB P) q Pr))
            ==>
       (!p q. ((p ENSURES q)Pr ==> R p q Pr) /\
              (!r. (p ENSURES r)Pr /\ R r q Pr ==> R p q Pr) /\
              (!P. (!p. p In P ==> R p q Pr) ==> R (LUB P) q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2686:4:LEADSTO_EQ_LEADSTO2a:0", {miz|!(R:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> R p q Pr) /\
     (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
     (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr))
==> (forall p q.
         ((p ENSURES q) Pr ==> R p q Pr) /\
         (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
         (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr)))
proof
  now [branch]
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [hyp];
    assume (p ENSURES q) Pr [hyp2];
    thus R p q Pr by RES_TAC, hyp, hyp2;
  end;
  now [branch2]
    let r p q be 'a->bool;
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [hyp3];
    assume (p ENSURES r) Pr [hyp4];
    assume R r q Pr [hyp5];
    thus R p q Pr by RES_TAC, hyp3, hyp4, hyp5;
  end;
  now [branch3]
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let P be ('a->bool)->bool;
    let q be 'a->bool;
    let Pr be ('a->'a)list;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [hyp6];
    assume forall p. p In P ==> R p q Pr [hyp7];
    thus R (LUB P) q Pr by RES_TAC, hyp6, hyp7;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})));;

(*
  |- !p q Pr. LEADSTO2 p q Pr ==> (p LEADSTO q)Pr
*)
let LEADSTO_EQ_LEADSTO2b_lemma = TAC_PROOF
  (([],
   (`(!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> R p q Pr) /\
        (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (!P. (p = LUB P) /\ (!p'. p' In P ==> R p' q Pr) ==> R p q Pr))
   ==>
    (!p q.
        ((p ENSURES q)Pr ==> R p q Pr) /\
        (!r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (!P. (!p'. p' In P ==> R p' q Pr) ==> R (LUB P) q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2702:4:LEADSTO_EQ_LEADSTO2b_lemma:0", {miz|parameter R be ('a->bool)->('a->bool)->('a->'a)list->bool;
parameter Pr be ('a->'a)list;
(forall p q.
     ((p ENSURES q) Pr ==> R p q Pr) /\
     (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
     (forall P.
          (p = LUB P) /\ (forall p'. p' In P ==> R p' q Pr)
          ==> R p q Pr))
==> (forall p q.
         ((p ENSURES q) Pr ==> R p q Pr) /\
         (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
         (forall P.
              (forall p'. p' In P ==> R p' q Pr) ==> R (LUB P) q Pr))
proof
  now [branch]
    let p q be 'a->bool;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P.
             (p = LUB P) /\ (forall p'. p' In P ==> R p' q Pr) ==> R p q Pr) [hyp];
    assume (p ENSURES q) Pr [hyp2];
    thus R p q Pr by RES_TAC, hyp, hyp2;
  end;
  now [branch2]
    let r p q be 'a->bool;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P.
             (p = LUB P) /\ (forall p'. p' In P ==> R p' q Pr) ==> R p q Pr) [hyp3];
    assume R p r Pr [hyp4];
    assume R r q Pr [hyp5];
    thus R p q Pr by RES_TAC, hyp3, hyp4, hyp5;
  end;
  now [branch3]
    let P be ('a->bool)->bool;
    let q be 'a->bool;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P.
             (p = LUB P) /\ (forall p'. p' In P ==> R p' q Pr) ==> R p q Pr) [hyp6];
    assume forall p'. p' In P ==> R p' q Pr [hyp7];
    thus R (LUB P) q Pr
    proof
      forall p. (p = LUB P) ==> R p q Pr [fact] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp6, hyp7;
    qed by ACCEPT_TAC
      (REWRITE_RULE []
         (SPEC `LUB (P:('a->bool)->bool)`
            (ASSUME
               `!p:'a->bool. (p = LUB P) ==> R p (q:'a->bool) (Pr:('a->'a)list)`))), hyp6, hyp7, fact;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3;
|miz})));;

let LEADSTO_EQ_LEADSTO2b = TAC_PROOF
  (([],
   (`!(p:'a->bool) q Pr. LEADSTO2 p q Pr ==> (p LEADSTO q) Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2718:4:LEADSTO_EQ_LEADSTO2b:0", {miz|!(p:'a->bool) q Pr. (LEADSTO2 p q Pr ==> (p LEADSTO q) Pr)
proof
  forall (p :'a->bool) q Pr.
      (forall R.
           (forall (p :'a->bool) q.
                (((p :'a->bool) ENSURES q) Pr ==> R (p :'a->bool) q Pr) /\
                (forall r.
                     ((p :'a->bool) ENSURES r) Pr /\ R r q Pr
                     ==> R (p :'a->bool) q Pr) /\
                (forall P.
                     (forall (p :'a->bool).
                          (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                     ==> R (LUB P) q Pr))
           ==> R (p :'a->bool) q Pr)
      ==> (forall R.
               (forall (p :'a->bool) q.
                    (((p :'a->bool) ENSURES q) Pr
                     ==> R (p :'a->bool) q Pr) /\
                    (forall r.
                         R (p :'a->bool) r Pr /\ R r q Pr
                         ==> R (p :'a->bool) q Pr) /\
                    (forall P.
                         ((p :'a->bool) = LUB P) /\
                         (forall (p :'a->bool).
                              (p :'a->bool) In P ==> R (p :'a->bool) q Pr)
                         ==> R (p :'a->bool) q Pr))
               ==> R (p :'a->bool) q Pr) [sufficient]
  proof
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume forall R.
        (forall p q.
             ((p ENSURES q) Pr ==> R p q Pr) /\
             (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
             (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr))
        ==> R p q Pr [hyp];
    let R be ('a->bool)->('a->bool)->('a->'a)list->bool;
    assume forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P.
             (p = LUB P) /\ (forall p. p In P ==> R p q Pr) ==> R p q Pr) [hyp2];
    forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. R p r Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P. (forall p'. p' In P ==> R p' q Pr) ==> R (LUB P) q Pr) [fact] by MATCH_ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO_EQ_LEADSTO2b_lemma)), hyp2;
    forall p q.
        ((p ENSURES q) Pr ==> R p q Pr) /\
        (forall r. (p ENSURES r) Pr /\ R r q Pr ==> R p q Pr) /\
        (forall P. (forall p. p In P ==> R p q Pr) ==> R (LUB P) q Pr) [fact2] by MATCH_ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO_EQ_LEADSTO2a)), fact;
  qed by RES_TAC, hyp, hyp2, fact, fact2;
qed by REWRITE_TAC
  [LEADSTO; LeadstoRel; LEADSTO2; LEADSTO2Fn_EQ_LEADSTO2Fam; LEADSTO2Fam], sufficient;
|miz})));;

(*
 |- (!p' q'.
      ((p' ENSURES q')Pr ==> LEADSTO2 p' q' Pr) /\
      (!r. LEADSTO2 p' r Pr /\ LEADSTO2 r q' Pr ==> LEADSTO2 p' q' Pr) /\
      (!P. (p' = LUB P) /\
           (!p''. p'' In P ==> LEADSTO2 p'' q' Pr) ==> LEADSTO2 p' q' Pr))
     ==>
      (p LEADSTO q)Pr ==> LEADSTO2 p q Pr
*)
let LEADSTO_EQ_LEADSTO2c = (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:2737:4:LEADSTO_EQ_LEADSTO2c:0" {miz|parameter p q be 'a->bool;
parameter Pr be ('a->'a)list;
(forall p q.
     ((p ENSURES q) Pr ==> LEADSTO2 p q Pr) /\
     (forall r. LEADSTO2 p r Pr /\ LEADSTO2 r q Pr ==> LEADSTO2 p q Pr) /\
     (forall P.
          (p = LUB P) /\ (forall p. p In P ==> LEADSTO2 p q Pr)
          ==> LEADSTO2 p q Pr))
==> (p LEADSTO q) Pr
==> LEADSTO2 p q Pr by SPECL
  [`LEADSTO2:('a->bool)->('a->bool)->(('a->'a)list)->bool`;
  `p:'a->bool`;
  `q:'a->bool`;
  `Pr:('a->'a)list`] LEADSTO_thm21;
|miz});;

(*
  |- !p q Pr. (p LEADSTO q)Pr ==> LEADSTO2 p q Pr
*)
let LEADSTO_EQ_LEADSTO2d =
   (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:2744:4:LEADSTO_EQ_LEADSTO2d:0" {miz|!(p:'a->bool) q Pr. ((p LEADSTO q) Pr ==> LEADSTO2 p q Pr) by GEN_ALL
  (REWRITE_RULE [LEADSTO2_thm0; LEADSTO2_thm2; LEADSTO2_thm3a]
     LEADSTO_EQ_LEADSTO2c);
|miz});;

(*
  The equivalence proof:

  |- !p q Pr. (p LEADSTO q)Pr = LEADSTO2 p q Pr

*)
let LEADSTO_EQ_LEADSTO2 = prove_thm
  ("LEADSTO_EQ_LEADSTO2",
   (`!(p:'a->bool) q Pr. (p LEADSTO q)Pr = LEADSTO2 p q Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2754:4:LEADSTO_EQ_LEADSTO2:0", {miz|!(p:'a->bool) q Pr. ((p LEADSTO q) Pr <=> LEADSTO2 p q Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  (p LEADSTO q) Pr ==> LEADSTO2 p q Pr [forward] by REWRITE_TAC [LEADSTO_EQ_LEADSTO2d];
  LEADSTO2 p q Pr ==> (p LEADSTO q) Pr [backward] by REWRITE_TAC [LEADSTO_EQ_LEADSTO2b];
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  Hence now we may conclude all theorems proven valid for both relations
*)

(*
  We get the last two induction principles for LEADSTO:
*)

(*
  |- !X p q Pr.

    (!p q.

      ((p ENSURES q)Pr ==> X p q Pr) /\

      (!r. (p ENSURES r)Pr /\ X r q Pr ==> X p q Pr) /\

      (!P. (!p. p In P ==> X p q Pr) ==> X(LUB P)q Pr)) ==>

   ==>

    (p LEADSTO q)Pr ==> X p q Pr
*)
let LEADSTO_thm31 = prove_thm
   ("LEADSTO_thm31",
    (`!X (p:'a->bool) q Pr.
      (!p q.
        ((p ENSURES q)Pr ==> X p q Pr) /\
        (!r. (p ENSURES r)Pr /\ X r q Pr ==> X p q Pr) /\
        (!P. (!p. p In P ==> X p q Pr) ==> X (LUB P) q Pr))
     ==>
      (p LEADSTO q)Pr ==> X p q Pr`),
    (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2788:4:LEADSTO_thm31:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r. (p ENSURES r) Pr /\ X r q Pr ==> X p q Pr) /\
     (forall P. (forall p. p In P ==> X p q Pr) ==> X (LUB P) q Pr))
==> (p LEADSTO q) Pr
==> X p q Pr) by ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL LEADSTO_EQ_LEADSTO2)] LEADSTO2_thm8);
|miz})));;

(*
  The theorem may also be written:
*)
let LEADSTO_thm32 = prove_thm
 ("LEADSTO_thm32",
  (`!X.
    (!p q Pr.   (p ENSURES q)Pr ==> X p q Pr) /\
    (!p r q Pr. (p ENSURES r)Pr /\ X r q Pr ==> X p q Pr) /\
    (!P q Pr. (!p. p In P ==> X p q Pr) ==> X(LUB P)q Pr)
   ==>
     !(p:'a->bool) q Pr. (p LEADSTO q)Pr ==> X p q Pr`),
  (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2803:4:LEADSTO_thm32:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool). ((forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
(forall p r q Pr. (p ENSURES r) Pr /\ X r q Pr ==> X p q Pr) /\
(forall P q Pr. (forall p. p In P ==> X p q Pr) ==> X (LUB P) q Pr)
==> (forall p q Pr. (p LEADSTO q) Pr ==> X p q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
  (forall p r q Pr. (p ENSURES r) Pr /\ X r q Pr ==> X p q Pr) /\
  (forall P q Pr. (forall p. p In P ==> X p q Pr) ==> X (LUB P) q Pr) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q Pr. (p ENSURES r) Pr /\ X r q Pr ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall P q Pr. (forall p. p In P ==> X p q Pr) ==> X (LUB P) q Pr [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
  (p LEADSTO q) Pr ==> X p q Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE
       [ASSUME `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr`;
       ASSUME
         `!(p:'a->bool) (r:'a->bool) (q:'a->bool) Pr.
                (p ENSURES r)Pr /\ X r q Pr ==> X p q Pr`;
       ASSUME
         `!(P:('a->bool)->bool) (q:'a->bool) (Pr:('a->'a)list).
                (!p. p In P ==> X p q Pr) ==> X(LUB P)q Pr`]
       (SPEC_ALL LEADSTO_thm31)), part2, part, part3;
qed by RES_TAC, part, part2, part3, hyp2, fact;
|miz})));;


(*
  |- !X p q Pr.

    (!p q.

      ((p ENSURES q)Pr ==> X p q Pr) /\

      (!r.
        (p ENSURES r)Pr /\
        (r LEADSTO q)Pr /\
        ((r LEADSTO q)Pr ==> X r q Pr)
           ==> (p LEADSTO q)Pr ==> X p q Pr) /\

      (!P.
        (!p. p In P ==> (p LEADSTO q)Pr) /\
        (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)
           ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))

    ==>

    (p LEADSTO q)Pr ==> X p q Pr
*)
let LEADSTO_thm33 = prove_thm
  ("LEADSTO_thm33",
   (`!X (p:'a->bool) q Pr.
    (!p q.
      ((p ENSURES q)Pr ==> X p q Pr) /\
      (!r.
        (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\
        ((r LEADSTO q)Pr ==> X r q Pr) ==>
        (p LEADSTO q)Pr ==> X p q Pr) /\
      (!P.
        (!p. p In P ==> (p LEADSTO q)Pr) /\
        (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr) ==>
        ((LUB P) LEADSTO q)Pr ==> X (LUB P) q Pr))
      ==>
        (p LEADSTO q)Pr ==> X p q Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2844:4:LEADSTO_thm33:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\
          (r LEADSTO q) Pr /\
          ((r LEADSTO q) Pr ==> X r q Pr)
          ==> (p LEADSTO q) Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
          ==> (LUB P LEADSTO q) Pr
          ==> X (LUB P) q Pr))
==> (p LEADSTO q) Pr
==> X p q Pr) by ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL LEADSTO_EQ_LEADSTO2)] LEADSTO2_thm7);
|miz})));;

(*
  We may now derive the theorem:
*)
let LEADSTO_thm34 = prove_thm
  ("LEADSTO_thm34",
   (`!X.
    (!p q Pr. (p ENSURES q)Pr ==> X p q Pr) /\
    (!p r q Pr.
        (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\
        ((r LEADSTO q)Pr ==> X r q Pr) ==>
        (p LEADSTO q)Pr ==> X p q Pr) /\
    (!P q Pr.
      (!p. p In P ==> (p LEADSTO q)Pr) /\
      (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr) ==>
      ((LUB P) LEADSTO q)Pr ==> X (LUB P) q Pr)
      ==>
        !(p:'a->bool) q Pr. (p LEADSTO q)Pr ==> X p q Pr`),
  (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2865:4:LEADSTO_thm34:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool). ((forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
(forall p r q Pr.
     (p ENSURES r) Pr /\
     (r LEADSTO q) Pr /\
     ((r LEADSTO q) Pr ==> X r q Pr)
     ==> (p LEADSTO q) Pr
     ==> X p q Pr) /\
(forall P q Pr.
     (forall p. p In P ==> (p LEADSTO q) Pr) /\
     (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
     ==> (LUB P LEADSTO q) Pr
     ==> X (LUB P) q Pr)
==> (forall p q Pr. (p LEADSTO q) Pr ==> X p q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
  (forall p r q Pr.
       (p ENSURES r) Pr /\
       (r LEADSTO q) Pr /\
       ((r LEADSTO q) Pr ==> X r q Pr)
       ==> (p LEADSTO q) Pr
       ==> X p q Pr) /\
  (forall P q Pr.
       (forall p. p In P ==> (p LEADSTO q) Pr) /\
       (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
       ==> (LUB P LEADSTO q) Pr
       ==> X (LUB P) q Pr) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q Pr.
      (p ENSURES r) Pr /\
      (r LEADSTO q) Pr /\
      ((r LEADSTO q) Pr ==> X r q Pr)
      ==> (p LEADSTO q) Pr
      ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall P q Pr.
      (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
      ==> (LUB P LEADSTO q) Pr
      ==> X (LUB P) q Pr [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
  (p LEADSTO q) Pr ==> X p q Pr [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE
       [ASSUME `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr`;
       ASSUME
         `!(p:'a->bool) r q Pr. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\
          ((r LEADSTO q)Pr ==> X r q Pr) ==> (p LEADSTO q)Pr ==> X p q Pr`;
       ASSUME
         `!(P:('a->bool)->bool) q Pr.
          (!p. p In P ==> (p LEADSTO q)Pr) /\
          (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr) ==>
          ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr`]
       (SPEC_ALL LEADSTO_thm33)), part2, part, part3;
qed by RES_TAC, part, part2, part3, hyp2, fact;
|miz})));;


(*
  And the theorem:

  |- !X Pr.

    (!p q. (p ENSURES q)Pr ==> X p q Pr) /\

    (!p r q.
      (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X r q Pr
                           ==> X p q Pr) /\

    (!P q.
      (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
                           ==> X(LUB P)q Pr)

   ==>

    (!p q. (p LEADSTO q)Pr ==> X p q Pr)

  which may be used for deriving a tactic supporting given programs.
*)
let LEADSTO_thm34a_lemma1 = TAC_PROOF
  (([],
   (`!P q Pr. (!p:'a->bool. p In P ==> (p LEADSTO q)Pr) ==>
       (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)
          ==> (!p. p In P ==> X p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2913:4:LEADSTO_thm34a_lemma1:0", {miz|parameter X be ('a->bool)->('a->bool)->('a->'a)list->bool;
forall P q Pr.
    (forall p. p In P ==> (p LEADSTO q) Pr)
    ==> (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
    ==> (forall p. p In P ==> X p q Pr)
proof
  let P be ('a->bool)->bool;
  let q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall p. p In P ==> (p LEADSTO q) Pr [hyp];
  assume forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr [hyp2];
  let p be 'a->bool;
  assume p In P [hyp3];
  (p LEADSTO q) Pr ==> X p q Pr [fact] by MATCH_MP_TAC, hyp2, hyp3;
  (p LEADSTO q) Pr [fact2] by MATCH_MP_TAC, hyp, hyp3;
qed by RES_TAC, hyp, hyp2, hyp3, fact, fact2;
|miz})));;

let LEADSTO_thm34a_lemma2 = TAC_PROOF
  (([],
   (`!P q Pr. (!p:'a->bool. p In P ==> (p LEADSTO q)Pr) ==>
                   (!p. p In P ==> X p q Pr) ==>
                       (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2922:4:LEADSTO_thm34a_lemma2:0", {miz|parameter X be ('a->bool)->('a->bool)->('a->'a)list->bool;
forall P q Pr.
    (forall p. p In P ==> (p LEADSTO q) Pr)
    ==> (forall p. p In P ==> X p q Pr)
    ==> (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
proof
  let P be ('a->bool)->bool;
  let q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall p. p In P ==> (p LEADSTO q) Pr [hyp];
  assume forall p. p In P ==> X p q Pr [hyp2];
  let p be 'a->bool;
  assume p In P [hyp3];
  assume (p LEADSTO q) Pr [hyp4];
qed by RES_TAC, hyp, hyp2, hyp3, hyp4;
|miz})));;

let LEADSTO_thm34a_lemma3 = TAC_PROOF
  (([],
   (`((!(p:'a->bool) q. (p ENSURES q)Pr ==> X p q Pr) /\
       (!p r q.
         (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X r q Pr ==> X p q Pr) /\
       (!P q.
         (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr) ==>
         X(LUB P)q Pr))
     =
    (!p q.
     ((p ENSURES q)Pr ==> X p q Pr) /\
     (!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)
                      ==> (p LEADSTO q)Pr ==> X p q Pr) /\
     (!P. (!p. p In P ==> (p LEADSTO q)Pr) /\
          (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr)
                      ==> ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2930:4:LEADSTO_thm34a_lemma3:0", {miz|parameter X be ('a->bool)->('a->bool)->('a->'a)list->bool;
parameter Pr be ('a->'a)list;
(forall p q. (p ENSURES q) Pr ==> X p q Pr) /\
(forall p r q.
     (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
(forall P q.
     (forall p. p In P ==> (p LEADSTO q) Pr) /\
     (forall p. p In P ==> X p q Pr)
     ==> X (LUB P) q Pr) <=>
(forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\
          (r LEADSTO q) Pr /\
          ((r LEADSTO q) Pr ==> X r q Pr)
          ==> (p LEADSTO q) Pr
          ==> X p q Pr) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
          ==> (LUB P LEADSTO q) Pr
          ==> X (LUB P) q Pr))
proof
  (forall p q. (p ENSURES q) Pr ==> X p q Pr) /\
  (forall p r q.
       (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
  (forall P q.
       (forall p. p In P ==> (p LEADSTO q) Pr) /\
       (forall p. p In P ==> X p q Pr)
       ==> X (LUB P) q Pr)
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p ENSURES r) Pr /\
                (r LEADSTO q) Pr /\
                ((r LEADSTO q) Pr ==> X r q Pr)
                ==> (p LEADSTO q) Pr
                ==> X p q Pr) /\
           (forall P.
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
                ==> (LUB P LEADSTO q) Pr
                ==> X (LUB P) q Pr)) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q. (p ENSURES q) Pr ==> X p q Pr [hyp];
      assume forall p r q.
          (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr [hyp2];
      assume forall P q.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X (LUB P) q Pr [hyp3];
      assume (p ENSURES q) Pr [hyp4];
      thus X p q Pr by RES_TAC, hyp, hyp2, hyp3, hyp4;
    end;
    now [branch2]
      let r p q be 'a->bool;
      assume forall p q. (p ENSURES q) Pr ==> X p q Pr [hyp5];
      assume forall p r q.
          (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr [hyp6];
      assume forall P q.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X (LUB P) q Pr [hyp7];
      assume (p ENSURES r) Pr [hyp8];
      assume (r LEADSTO q) Pr [hyp9];
      assume (r LEADSTO q) Pr ==> X r q Pr [hyp10];
      assume (p LEADSTO q) Pr [hyp11];
      thus X p q Pr by RES_TAC, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q. (p ENSURES q) Pr ==> X p q Pr [hyp12];
      assume forall p r q.
          (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr [hyp13];
      assume forall P q.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X (LUB P) q Pr [hyp14];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp15];
      assume forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr [hyp16];
      assume (LUB P LEADSTO q) Pr [hyp17];
      thus X (LUB P) q Pr
      proof
        forall p. p In P ==> X p q Pr [fact] by MATCH_ACCEPT_TAC (UNDISCH_ALL (SPEC_ALL LEADSTO_thm34a_lemma1)), hyp16, hyp15;
      qed by RES_TAC, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17, fact;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p ENSURES r) Pr /\
            (r LEADSTO q) Pr /\
            ((r LEADSTO q) Pr ==> X r q Pr)
            ==> (p LEADSTO q) Pr
            ==> X p q Pr) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
            ==> (LUB P LEADSTO q) Pr
            ==> X (LUB P) q Pr))
  ==> (forall p q. (p ENSURES q) Pr ==> X p q Pr) /\
      (forall p r q.
           (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
      (forall P q.
           (forall p. p In P ==> (p LEADSTO q) Pr) /\
           (forall p. p In P ==> X p q Pr)
           ==> X (LUB P) q Pr) [backward]
  proof
    now [branch4]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp18];
      assume (p ENSURES q) Pr [hyp19];
      thus X p q Pr by RES_TAC, hyp18, hyp19;
    end;
    now [branch5]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp20];
      assume (p ENSURES r) Pr [hyp21];
      assume (r LEADSTO q) Pr [hyp22];
      assume X r q Pr [hyp23];
      thus X p q Pr
      proof
        (p LEADSTO q) Pr [fact2] by (IMP_RES_TAC LEADSTO_thm2 THEN FIRST_ASSUM ACCEPT_TAC), hyp20, hyp21, hyp22, hyp23;
      qed by ACCEPT_TAC
        (REWRITE_RULE
           [ASSUME `((p:'a->bool) ENSURES r)Pr`;
           ASSUME `((r:'a->bool) LEADSTO q)Pr`;
           ASSUME
             `(X:('a->bool)->('a->bool)->('a->'a)list->bool) r q Pr`;
           ASSUME `((p:'a->bool) LEADSTO q)Pr`]
           (SPEC_ALL
              (CONJUNCT1
                 (CONJUNCT2
                    (SPEC_ALL
                       (ASSUME
                          `!(p:'a->bool) q.
              ((p ENSURES q)Pr ==> X p q Pr) /\
              (!r.
                (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)
                   ==> (p LEADSTO q)Pr ==> X p q Pr) /\
              (!P.
                (!p. p In P ==> (p LEADSTO q)Pr) /\
                (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr) ==>
                ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr)`)))))), hyp20, hyp21, hyp22, hyp23, fact2;
    end;
    now [branch6]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\
               (r LEADSTO q) Pr /\
               ((r LEADSTO q) Pr ==> X r q Pr)
               ==> (p LEADSTO q) Pr
               ==> X p q Pr) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr)
               ==> (LUB P LEADSTO q) Pr
               ==> X (LUB P) q Pr) [hyp24];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp25];
      assume forall p. p In P ==> X p q Pr [hyp26];
      thus X (LUB P) q Pr
      proof
        (LUB P LEADSTO q) Pr [fact3] by (IMP_RES_TAC LEADSTO_thm3a THEN FIRST_ASSUM ACCEPT_TAC), hyp24, hyp25, hyp26;
        forall p. p In P ==> (p LEADSTO q) Pr ==> X p q Pr [fact4] by MATCH_ACCEPT_TAC (UNDISCH_ALL (SPEC_ALL LEADSTO_thm34a_lemma2)), hyp25, hyp26;
      qed by ACCEPT_TAC
        (REWRITE_RULE
           [ASSUME `!p:'a->bool. p In P ==> (p LEADSTO q)Pr`;
           ASSUME
             `!p:'a->bool. p In P ==> (p LEADSTO q)Pr ==> X p q Pr`;
           ASSUME `((LUB (P:('a->bool)->bool)) LEADSTO q)Pr`]
           (SPEC_ALL
              (CONJUNCT2
                 (CONJUNCT2
                    (SPEC_ALL
                       (ASSUME
                          `!(p:'a->bool) q.
              ((p ENSURES q)Pr ==> X p q Pr) /\
              (!r.
                (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ ((r LEADSTO q)Pr ==> X r q Pr)
                   ==> (p LEADSTO q)Pr ==> X p q Pr) /\
              (!P.
                (!p. p In P ==> (p LEADSTO q)Pr) /\
                (!p. p In P ==> (p LEADSTO q)Pr ==> X p q Pr) ==>
                ((LUB P) LEADSTO q)Pr ==> X(LUB P)q Pr)`)))))), hyp24, hyp25, hyp26, fact3, fact4;
    end;
  qed by REPEAT STRIP_TAC, branch4, branch5, branch6;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  The theorem for the tactic
*)
let LEADSTO_thm34a = prove_thm
  ("LEADSTO_thm34a",
   (`!X Pr.
    (!p q. (p ENSURES q)Pr ==> X p q Pr) /\
    (!p r q.
        (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X r q Pr
          ==> X p q Pr) /\
    (!P q.
      (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
          ==> X (LUB P) q Pr)
      ==>
        !(p:'a->bool) q. (p LEADSTO q)Pr ==> X p q Pr`),
  (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:2996:4:LEADSTO_thm34a:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q. (p ENSURES q) Pr ==> X p q Pr) /\
(forall p r q.
     (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
(forall P q.
     (forall p. p In P ==> (p LEADSTO q) Pr) /\
     (forall p. p In P ==> X p q Pr)
     ==> X (LUB P) q Pr)
==> (forall p q. (p LEADSTO q) Pr ==> X p q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  assume (forall p q. (p ENSURES q) Pr ==> X p q Pr) /\
  (forall p r q.
       (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
  (forall P q.
       (forall p. p In P ==> (p LEADSTO q) Pr) /\
       (forall p. p In P ==> X p q Pr)
       ==> X (LUB P) q Pr) [hyp];
  forall p q. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q.
      (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall P q.
      (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q Pr)
      ==> X (LUB P) q Pr [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
qed by ACCEPT_TAC
  (REWRITE_RULE
     [ASSUME `!(p:'a->bool) q. (p ENSURES q)Pr ==> X p q Pr`;
     ASSUME
       `!(p:'a->bool) r q.
        (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X r q Pr ==> X p q Pr`;
     ASSUME
       `!P (q:'a->bool).
        (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr) ==>
        X(LUB P)q Pr`]
     (REWRITE_RULE [SYM (SPEC_ALL LEADSTO_thm34a_lemma3)]
        (SPEC_ALL LEADSTO_thm33))), part, part2, part3;
|miz})));;

let LEADSTO_thm34b = prove_thm
  ("LEADSTO_thm34b",
   (`!X:('a->bool)->('a->bool)->('a->'a)list->bool.
    (!p q st Pr. (p ENSURES q)(CONS st Pr) ==> X p q (CONS st Pr)) /\
    (!p r q st Pr.
        (p ENSURES r)(CONS st Pr) /\ (r LEADSTO q)(CONS st Pr) /\
         X r q (CONS st Pr)
          ==> X p q (CONS st Pr)) /\
    (!P q st Pr.
      (!p. p In P ==> (p LEADSTO q)(CONS st Pr)) /\
      (!p. p In P ==> X p q (CONS st Pr))
          ==> X (LUB P) q (CONS st Pr))
      ==>
        !p q st Pr. (p LEADSTO q)(CONS st Pr) ==> X p q (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3021:4:LEADSTO_thm34b:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool). ((forall p q st Pr. (p ENSURES q) (CONS st Pr) ==> X p q (CONS st Pr)) /\
(forall p r q st Pr.
     (p ENSURES r) (CONS st Pr) /\
     (r LEADSTO q) (CONS st Pr) /\
     X r q (CONS st Pr)
     ==> X p q (CONS st Pr)) /\
(forall P q st Pr.
     (forall p. p In P ==> (p LEADSTO q) (CONS st Pr)) /\
     (forall p. p In P ==> X p q (CONS st Pr))
     ==> X (LUB P) q (CONS st Pr))
==> (forall p q st Pr.
         (p LEADSTO q) (CONS st Pr) ==> X p q (CONS st Pr)))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall p q st Pr. (p ENSURES q) (CONS st Pr) ==> X p q (CONS st Pr)) /\
  (forall p r q st Pr.
       (p ENSURES r) (CONS st Pr) /\
       (r LEADSTO q) (CONS st Pr) /\
       X r q (CONS st Pr)
       ==> X p q (CONS st Pr)) /\
  (forall P q st Pr.
       (forall p. p In P ==> (p LEADSTO q) (CONS st Pr)) /\
       (forall p. p In P ==> X p q (CONS st Pr))
       ==> X (LUB P) q (CONS st Pr)) [hyp];
  forall p q st Pr. (p ENSURES q) (CONS st Pr) ==> X p q (CONS st Pr) [part] by MESON_TAC, hyp;
  forall p r q st Pr.
      (p ENSURES r) (CONS st Pr) /\
      (r LEADSTO q) (CONS st Pr) /\
      X r q (CONS st Pr)
      ==> X p q (CONS st Pr) [part2] by MESON_TAC, hyp;
  forall P q st Pr.
      (forall p. p In P ==> (p LEADSTO q) (CONS st Pr)) /\
      (forall p. p In P ==> X p q (CONS st Pr))
      ==> X (LUB P) q (CONS st Pr) [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) (CONS st Pr) [hyp2];
qed by ACCEPT_TAC
  (REWRITE_RULE [ASSUME `((p:'a->bool) LEADSTO q)(CONS st Pr)`]
     (SPEC_ALL
        (REWRITE_RULE
           [ASSUME
              `!(p:'a->bool) q st Pr. (p ENSURES q)(CONS st Pr) ==> X p q(CONS st Pr)`;
           ASSUME
             `!(p:'a->bool) r q st Pr.
        (p ENSURES r)(CONS st Pr) /\ (r LEADSTO q)(CONS st Pr) /\
        X r q(CONS st Pr) ==> X p q(CONS st Pr)`;
           ASSUME
             `!P (q:'a->bool) st Pr.
        (!p. p In P ==> (p LEADSTO q)(CONS st Pr)) /\
        (!p. p In P ==> X p q(CONS st Pr)) ==> X(LUB P)q(CONS st Pr)`]
           (SPECL
              [`X:('a->bool)->('a->bool)->('a->'a)list->bool`;
              `CONS (st:'a->'a) Pr`] LEADSTO_thm34a)))), part, part2, part3, hyp2;
|miz})));;

(*
  Now we may introduce some tactics for supporting structural induction
  of leadsto relations:
*)
(* use"leadsto_induct0.sml";; *)
(*
|- !X st Pr.
    (!p q.   (p ENSURES q)(CONS st Pr) ==> X p q(CONS st Pr)) /\
    (!p r q. (p ENSURES r)(CONS st Pr) /\
             (r LEADSTO q)(CONS st Pr) /\ X r q(CONS st Pr)
                                       ==> X p q(CONS st Pr)) /\
    (!P q.   (!p. p In P ==> (p LEADSTO q)(CONS st Pr)) /\
             (!p. p In P ==> X p q(CONS st Pr))
                                       ==> X (LUB P) q (CONS st Pr))

    ==> (!p q. (p LEADSTO q)(CONS st Pr) ==> X p q(CONS st Pr))
*)

let LEADSTO_thm34a_lemma00 = TAC_PROOF
  (([],
    `!(p:'a->bool) q Pr X.
       (!p q. (p ENSURES q) Pr ==> X p q Pr) /\
       (!p r q.
            (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
       (!P q.
            (!p. p In P ==> (p LEADSTO q) Pr) /\ (!p. p In P ==> X p q Pr)
            ==> X (LUB P) q Pr)
       ==> ((p LEADSTO q) Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3067:4:LEADSTO_thm34a_lemma00:0", {miz|!(p:'a->bool) q Pr X. ((forall p q. (p ENSURES q) Pr ==> X p q Pr) /\
(forall p r q.
     (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
(forall P q.
     (forall p. p In P ==> (p LEADSTO q) Pr) /\
     (forall p. p In P ==> X p q Pr)
     ==> X (LUB P) q Pr)
==> (p LEADSTO q) Pr
==> X p q Pr)
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall p q. (p ENSURES q) Pr ==> X p q Pr) /\
  (forall p r q.
       (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
  (forall P q.
       (forall p. p In P ==> (p LEADSTO q) Pr) /\
       (forall p. p In P ==> X p q Pr)
       ==> X (LUB P) q Pr) [hyp];
  forall p q. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q.
      (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall P q.
      (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q Pr)
      ==> X (LUB P) q Pr [part3] by MESON_TAC, hyp;
  assume (p LEADSTO q) Pr [hyp2];
qed by IMP_RES_TAC (SPEC_ALL LEADSTO_thm34a), part, part2, part3, hyp2;
|miz})));;

let LEADSTO_thm34a_lemma01 = (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:3080:4:LEADSTO_thm34a_lemma01:0" {miz|!(p:'a->bool) q st Pr X. ((forall p q. (p ENSURES q) (CONS st Pr) ==> X p q (CONS st Pr)) /\
(forall p r q.
     (p ENSURES r) (CONS st Pr) /\
     (r LEADSTO q) (CONS st Pr) /\
     X r q (CONS st Pr)
     ==> X p q (CONS st Pr)) /\
(forall P q.
     (forall p. p In P ==> (p LEADSTO q) (CONS st Pr)) /\
     (forall p. p In P ==> X p q (CONS st Pr))
     ==> X (LUB P) q (CONS st Pr))
==> (p LEADSTO q) (CONS st Pr)
==> X p q (CONS st Pr)) by GENL
  [`p:'a->bool`;
  `q:'a->bool`;
  `st:'a->'a`;
  `Pr:('a->'a)list`;
  `X:('a->bool)->('a->bool)->('a->'a)list->bool`]
  (SPECL
     [`p:'a->bool`;
     `q:'a->bool`;
     `(CONS st Pr):('a->'a)list`;
     `X:('a->bool)->('a->bool)->('a->'a)list->bool`]
     LEADSTO_thm34a_lemma00);
|miz});;

(*
 Prove:
  |- !p q st Pr.
       (p ENSURES q)(CONS st Pr) /\ (p' LEADSTO q')(CONS st Pr) /\
       (q UNLESS r)(CONS st Pr) /\ (q' UNLESS r)(CONS st Pr)
          ==> ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr)
*)
let LEADSTO_thm35_lemma00 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q r st Pr.
     (p ENSURES q)(CONS st Pr) /\ (p' LEADSTO q')(CONS st Pr) /\
     (q UNLESS r)(CONS st Pr) /\ (q' UNLESS r)(CONS st Pr)
         ==> ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3093:4:LEADSTO_thm35_lemma00:0", {miz|parameter p' q' be 'a->bool;
forall p q r st Pr.
    (p ENSURES q) (CONS st Pr) /\
    (p' LEADSTO q') (CONS st Pr) /\
    (q UNLESS r) (CONS st Pr) /\
    (q' UNLESS r) (CONS st Pr)
    ==> (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr)
proof
  let p q r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p ENSURES q) (CONS st Pr) /\
  (p' LEADSTO q') (CONS st Pr) /\
  (q UNLESS r) (CONS st Pr) /\
  (q' UNLESS r) (CONS st Pr) [hyp];
  (p ENSURES q) (CONS st Pr) [part] by MESON_TAC, hyp;
  (p' LEADSTO q') (CONS st Pr) [part2] by MESON_TAC, hyp;
  (q UNLESS r) (CONS st Pr) [part3] by MESON_TAC, hyp;
  (q' UNLESS r) (CONS st Pr) [part4] by MESON_TAC, hyp;
  (p UNLESS q) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (MP
       (SPECL
          [`p:'a->bool`;
          `q:'a->bool`;
          `(CONS st Pr):('a->'a)list`] ENSURES_cor2)
       (ASSUME `((p:'a->bool) ENSURES q)(CONS st Pr)`)), part;
  (p \/* q UNLESS r) (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (MP
       (SPECL
          [`p:'a->bool`;
          `q:'a->bool`;
          `r:'a->bool`;
          `(CONS st Pr):('a->'a)list`] UNLESS_thm8)
       (CONJ
          (MP
             (SPECL
                [`p:'a->bool`;
                `q:'a->bool`;
                `(CONS st Pr):('a->'a)list`] ENSURES_cor2)
             (ASSUME `((p:'a->bool) ENSURES q)(CONS st Pr)`))
          (ASSUME `((q:'a->bool) UNLESS r)(CONS st Pr)`))), part, part3;
  (p' /\* (p \/* q) LEADSTO q' /\* (p \/* q) \/* r) (CONS st Pr) [fact3] by MATCH_ACCEPT_TAC (MP
       (SPECL
          [`p':'a->bool`;
          `q':'a->bool`;
          `(p:'a->bool) \/* q`;
          `r:'a->bool`;
          `st:'a->'a`;
          `Pr:('a->'a)list`] LEADSTO_thm29)
       (CONJ (ASSUME `((p':'a->bool) LEADSTO q')(CONS st Pr)`)
          (ASSUME `(((p:'a->bool) \/* q) UNLESS r)(CONS st Pr)`))), part2, fact2;
  forall s. (p /\* p') s ==> ((p \/* q) /\* p') s [fact4] by MATCH_ACCEPT_TAC (MP
       (SPECL
          [`p:'a->bool`;
          `(p:'a->bool) \/* q`;
          `p':'a->bool`] IMPLY_WEAK_AND_lemma)
       (SPECL [`p:'a->bool`; `q:'a->bool`]
          OR_IMPLY_WEAK_lemma));
  (p /\* p' LEADSTO p' /\* (p \/* q)) (CONS st Pr) [fact5] by MATCH_ACCEPT_TAC (MP
       (SPECL
          [`(p:'a->bool) /\* p'`;
          `(p':'a->bool) /\* (p \/* q)`;
          `st:'a->'a`;
          `Pr:('a->'a)list`] LEADSTO_thm25)
       (ONCE_REWRITE_RULE
          [SPECL [`(p:'a->bool) \/* q`; `p':'a->bool`]
             AND_COMM_lemma]
          (ASSUME
             `!s:'a. (p /\* p')s ==>
                            ((p \/* q) /\* p')s`))), fact4;
  (p /\* p' LEADSTO q' /\* (p \/* q) \/* r) (CONS st Pr) [fact6] by MATCH_ACCEPT_TAC (MP
       (SPECL
          [`(p:'a->bool) /\* p'`;
          `(p':'a->bool) /\* (p \/* q)`;
          `((q':'a->bool) /\* (p \/* q)) \/* r`;
          `CONS (st:'a->'a) Pr`] LEADSTO_thm1)
       (CONJ
          (ASSUME
             `(((p:'a->bool) /\* p') LEADSTO
                      (p' /\* (p \/* q)))(CONS st Pr)`)
          (ASSUME
             `((p' /\* (p \/* q)) LEADSTO
                      ((q' /\* (p \/* q)) \/* r))
                  (CONS (st:'a->'a) Pr)`))), fact5, fact3;
  (p /\* q' LEADSTO q /\* q' \/* r) (CONS st Pr) [fact7] by MATCH_ACCEPT_TAC (MP
       (SPECL
          [`p:'a->bool`;
          `q:'a->bool`;
          `q':'a->bool`;
          `r:'a->bool`;
          `st:'a->'a`;
          `Pr:('a->'a)list`] LEADSTO_thm29)
       (CONJ
          (MP
             (SPECL
                [`p:'a->bool`;
                `q:'a->bool`;
                `CONS (st:'a->'a) Pr`] LEADSTO_thm0)
             (ASSUME `((p:'a->bool) ENSURES q)(CONS st Pr)`))
          (ASSUME `((q':'a->bool) UNLESS r)(CONS st Pr)`))), part, part4;
  (p /\* p' LEADSTO (q' /\* q \/* r) \/* p /\* q') (CONS st Pr) [fact8] by MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE
       [SPECL
          [`((q':'a->bool) /\* q) \/* r`;
          `p:'a->bool`;
          `q':'a->bool`] OR_AND_COMM_lemma]
       (ONCE_REWRITE_RULE
          [SPECL
             [`(q':'a->bool) /\* p`;
             `((q':'a->bool) /\* q) \/* r`] OR_COMM_lemma]
          (REWRITE_RULE [OR_ASSOC_lemma]
             (REWRITE_RULE [AND_OR_DISTR_lemma]
                (ASSUME
                   `(((p:'a->bool) /\* p') LEADSTO
             ((q' /\* (p \/* q)) \/* r))(CONS st Pr)`))))), fact6;
qed by ACCEPT_TAC
  (ONCE_REWRITE_RULE [OR_COMM_lemma]
     (REWRITE_RULE [OR_OR_lemma]
        (REWRITE_RULE [OR_ASSOC_lemma]
           (ONCE_REWRITE_RULE [OR_AND_COMM_lemma]
              (REWRITE_RULE [OR_OR_lemma]
                 (REWRITE_RULE [SYM (SPEC_ALL OR_ASSOC_lemma)]
                    (ONCE_REWRITE_RULE [OR_COMM_lemma]
                       (REWRITE_RULE [OR_ASSOC_lemma]
                          (ONCE_REWRITE_RULE [OR_OR_COMM_lemma]
                             (MP
                                (SPECL
                                   [`(p:'a->bool) /\* p'`;
                                   `((q':'a->bool) /\* q) \/* r`;
                                   `(p:'a->bool) /\* q'`;
                                   `((q:'a->bool) /\* q') \/* r`;
                                   `st:'a->'a`;
                                   `Pr:('a->'a)list`]
                                   LEADSTO_thm28)
                                (CONJ
                                   (ASSUME
                                      `((p /\* p') LEADSTO
                    (((q' /\* q) \/* r) \/* (p /\* q')))
                   (CONS (st:'a->'a) Pr)`)
                                   (ASSUME
                                      `((p /\* q') LEADSTO ((q /\* q') \/* r))
                   (CONS (st:'a->'a) Pr)`)))))))))))), part, part2, part3, part4, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8;
|miz})));;


let LEADSTO_thm35_lemma01_1 = TAC_PROOF
  (([],
   (`!(q:'a->bool) (q':'a->bool) r'' p r s.
        ((((q /\* q') \/* r'') \/* (p /\* r)) \/* ((q' /\* q) \/* r''))s =
        (((q /\* q') \/* r'') \/* (p /\* r))s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3174:4:LEADSTO_thm35_lemma01_1:0", {miz|!(q:'a->bool) q' r'' p r s. ((((q /\* q' \/* r'') \/* p /\* r) \/* q' /\* q \/* r'') s <=>
((q /\* q' \/* r'') \/* p /\* r) s)
proof
  forall (q :'a->bool) q' r'' p r s.
      (((q :'a->bool) s /\ q' s \/ r'' s) \/ p s /\ r s) \/
      q' s /\ (q :'a->bool) s \/
      r'' s <=>
      ((q :'a->bool) s /\ q' s \/ r'' s) \/ p s /\ r s [sufficient]
  proof
    let q q' r'' p r be 'a->bool;
    let s be 'a;
    ((q s /\ q' s \/ r'' s) \/ p s /\ r s) \/ q' s /\ q s \/ r'' s
    ==> (q s /\ q' s \/ r'' s) \/ p s /\ r s [forward]
    proof
      now [branch]
        assume q s [hyp];
        assume q' s [hyp2];
        thus (q s /\ q' s \/ r'' s) \/ p s /\ r s by ASM_REWRITE_TAC [], hyp, hyp2;
      end;
      now [branch2]
        assume r'' s [hyp3];
        thus (q s /\ q' s \/ r'' s) \/ p s /\ r s by ASM_REWRITE_TAC [], hyp3;
      end;
      now [branch3]
        assume p s [hyp4];
        assume r s [hyp5];
        thus (q s /\ q' s \/ r'' s) \/ p s /\ r s by ASM_REWRITE_TAC [], hyp4, hyp5;
      end;
      now [branch4]
        assume q' s [hyp6];
        assume q s [hyp7];
        thus (q s /\ q' s \/ r'' s) \/ p s /\ r s by ASM_REWRITE_TAC [], hyp6, hyp7;
      end;
      now [branch5]
        assume r'' s [hyp8];
        thus (q s /\ q' s \/ r'' s) \/ p s /\ r s by ASM_REWRITE_TAC [], hyp8;
      end;
    qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5;
    (q s /\ q' s \/ r'' s) \/ p s /\ r s
    ==> ((q s /\ q' s \/ r'' s) \/ p s /\ r s) \/ q' s /\ q s \/ r'' s [backward]
    proof
      now [branch6]
        assume q s [hyp9];
        assume q' s [hyp10];
        thus ((q s /\ q' s \/ r'' s) \/ p s /\ r s) \/ q' s /\ q s \/ r'' s by ASM_REWRITE_TAC [], hyp9, hyp10;
      end;
      now [branch7]
        assume r'' s [hyp11];
        thus ((q s /\ q' s \/ r'' s) \/ p s /\ r s) \/ q' s /\ q s \/ r'' s by ASM_REWRITE_TAC [], hyp11;
      end;
      now [branch8]
        assume p s [hyp12];
        assume r s [hyp13];
        thus ((q s /\ q' s \/ r'' s) \/ p s /\ r s) \/ q' s /\ q s \/ r'' s by ASM_REWRITE_TAC [], hyp12, hyp13;
      end;
    qed by REPEAT STRIP_TAC, branch6, branch7, branch8;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [OR_def; AND_def], sufficient;
|miz})));;

let LEADSTO_thm35_lemma01_2 =
    (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:3184:4:LEADSTO_thm35_lemma01_2:0" {miz|!(q:'a->bool) q' r'' p r. (((q /\* q' \/* r'') \/* p /\* r) \/* q' /\* q \/* r'' =
(q /\* q' \/* r'') \/* p /\* r) by GEN_ALL
  (REWRITE_RULE [ETA_AX]
     (MK_ABS (GEN `s:'a` (SPEC_ALL LEADSTO_thm35_lemma01_1))));
|miz});;

let LEADSTO_thm35_lemma01_3 = TAC_PROOF
  (([],
   (`(!p:'a->bool. p In P ==>
        (!p'' q r r'.
          (r LEADSTO q)(CONS st Pr) ==>
          (p'' ENSURES r)(CONS st Pr) ==>
          (q' UNLESS r')(CONS st Pr) ==>
          (q UNLESS r')(CONS st Pr) ==>
          (!p' q' r''.
            (p' LEADSTO q')(CONS st Pr) ==>
            (q UNLESS r'')(CONS st Pr) ==>
            (q' UNLESS r'')(CONS st Pr) ==>
            ((r /\* p') LEADSTO ((q /\* q') \/* r''))(CONS st Pr)) ==>
          ((p'' /\* p) LEADSTO ((q /\* q') \/* r'))(CONS st Pr)))
      ==>
      (!p'' q r r'.
          (r LEADSTO q)(CONS st Pr) ==>
          (p'' ENSURES r)(CONS st Pr) ==>
          (q' UNLESS r')(CONS st Pr) ==>
          (q UNLESS r')(CONS st Pr) ==>
          (!p' q' r''.
            (p' LEADSTO q')(CONS st Pr) ==>
            (q UNLESS r'')(CONS st Pr) ==>
            (q' UNLESS r'')(CONS st Pr) ==>
            ((r /\* p') LEADSTO ((q /\* q') \/* r''))(CONS st Pr)) ==>
          (!p. p In P ==>
                 ((p'' /\* p) LEADSTO ((q /\* q') \/* r'))(CONS st Pr)))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3188:4:LEADSTO_thm35_lemma01_3:0", {miz|parameter P be ('a->bool)->bool;
parameter q' be 'a->bool;
parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
(forall p.
     p In P
     ==> (forall p'' q r r'.
              (r LEADSTO q) (CONS st Pr)
              ==> (p'' ENSURES r) (CONS st Pr)
              ==> (q' UNLESS r') (CONS st Pr)
              ==> (q UNLESS r') (CONS st Pr)
              ==> (forall p' q' r''.
                       (p' LEADSTO q') (CONS st Pr)
                       ==> (q UNLESS r'') (CONS st Pr)
                       ==> (q' UNLESS r'') (CONS st Pr)
                       ==> (r /\* p' LEADSTO q /\* q' \/* r'')
                           (CONS st Pr))
              ==> (p'' /\* p LEADSTO q /\* q' \/* r') (CONS st Pr)))
==> (forall p'' q r r'.
         (r LEADSTO q) (CONS st Pr)
         ==> (p'' ENSURES r) (CONS st Pr)
         ==> (q' UNLESS r') (CONS st Pr)
         ==> (q UNLESS r') (CONS st Pr)
         ==> (forall p' q' r''.
                  (p' LEADSTO q') (CONS st Pr)
                  ==> (q UNLESS r'') (CONS st Pr)
                  ==> (q' UNLESS r'') (CONS st Pr)
                  ==> (r /\* p' LEADSTO q /\* q' \/* r'') (CONS st Pr))
         ==> (forall p.
                  p In P
                  ==> (p'' /\* p LEADSTO q /\* q' \/* r') (CONS st Pr)))
proof
  assume forall p.
      p In P
      ==> (forall p'' q r r'.
               (r LEADSTO q) (CONS st Pr)
               ==> (p'' ENSURES r) (CONS st Pr)
               ==> (q' UNLESS r') (CONS st Pr)
               ==> (q UNLESS r') (CONS st Pr)
               ==> (forall p' q' r''.
                        (p' LEADSTO q') (CONS st Pr)
                        ==> (q UNLESS r'') (CONS st Pr)
                        ==> (q' UNLESS r'') (CONS st Pr)
                        ==> (r /\* p' LEADSTO q /\* q' \/* r'')
                            (CONS st Pr))
               ==> (p'' /\* p LEADSTO q /\* q' \/* r') (CONS st Pr)) [hyp];
  let p'' q r r' be 'a->bool;
  assume (r LEADSTO q) (CONS st Pr) [hyp2];
  assume (p'' ENSURES r) (CONS st Pr) [hyp3];
  assume (q' UNLESS r') (CONS st Pr) [hyp4];
  assume (q UNLESS r') (CONS st Pr) [hyp5];
  assume forall p' q' r''.
      (p' LEADSTO q') (CONS st Pr)
      ==> (q UNLESS r'') (CONS st Pr)
      ==> (q' UNLESS r'') (CONS st Pr)
      ==> (r /\* p' LEADSTO q /\* q' \/* r'') (CONS st Pr) [hyp6];
  let p be 'a->bool;
  assume p In P [hyp7];
qed by RES_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
|miz})));;

let LEADSTO_thm35_lemma01_4 = TAC_PROOF
  (([],
   (`!(P:('a->bool)->bool) r q st Pr.
    (!p. p In P ==> ((p /\* r) LEADSTO q)(CONS st Pr)) ==>
    (!p. p In P ==> (p LEADSTO q)(CONS st Pr)) ==>
    (((LUB P) /\* r) LEADSTO q)(CONS st Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3218:4:LEADSTO_thm35_lemma01_4:0", {miz|!(P:('a->bool)->bool) r q st Pr. ((forall p. p In P ==> (p /\* r LEADSTO q) (CONS st Pr))
==> (forall p. p In P ==> (p LEADSTO q) (CONS st Pr))
==> (LUB P /\* r LEADSTO q) (CONS st Pr))
proof
  let P be ('a->bool)->bool;
  let r q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume forall p. p In P ==> (p /\* r LEADSTO q) (CONS st Pr) [hyp];
  assume forall p. p In P ==> (p LEADSTO q) (CONS st Pr) [hyp2];
  (LUB P LEADSTO q) (CONS st Pr) [fact] by (IMP_RES_TAC LEADSTO_thm3a THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2;
  forall s. (LUB P /\* r) s ==> LUB P s [fact2] by MATCH_ACCEPT_TAC, SYM_AND_IMPLY_WEAK_lemma;
  now [sufficient]
    assume (LUB P /\* r ENSURES LUB P) (CONS st Pr) [hyp3];
    assume (LUB P /\* r LEADSTO LUB P) (CONS st Pr) [hyp4];
    thus (LUB P /\* r LEADSTO q) (CONS st Pr) by IMP_RES_TAC LEADSTO_thm1, hyp, hyp2, fact, fact2, hyp3, hyp4;
  end;
qed by then_
  (ASSUME_TAC
     (UNDISCH
        (SPEC_ALL
           (SPECL
              [`(LUB P) /\* (r:'a->bool)`;
              `(LUB P):'a->bool`] ENSURES_cor1))))
  (IMP_RES_TAC LEADSTO_thm0), hyp, hyp2, fact, fact2, sufficient;
|miz})));;

let LEADSTO_thm35_lemma01_5 = TAC_PROOF
  (([],
   (`!(p':'a->bool) P p (p'':'a->bool).
      p' In (\p''. ?p'''. p''' In P /\ (p'' = p /\* p'''))
     =
      (?p'''. p''' In P /\ (p' = p /\* p'''))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3233:4:LEADSTO_thm35_lemma01_5:0", {miz|!(p':'a->bool) P p (p'':'a->bool). (p' In (\p''. exists p'''. p''' In P /\ (p'' = p /\* p''')) <=>
(exists p'''. p''' In P /\ (p' = p /\* p'''))) by REWRITE_TAC [IN];
|miz})));;

let LEADSTO_thm35_lemma01_6 = TAC_PROOF
  (([],
   (`!s:'a.
      (p /\* (LUB P))s =
      (LUB(\p''. ?p'. p' In P /\ (p'' = p /\* p')))s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3243:4:LEADSTO_thm35_lemma01_6:0", {miz|parameter P be ('a->bool)->bool;
parameter p be 'a->bool;
!s. ((p /\* LUB P) s <=>
LUB (\p''. exists p'. p' In P /\ (p'' = p /\* p')) s)
proof
  let s be 'a;
  p s /\ (exists p. P p /\ p s)
  ==> (exists p'.
           (exists p''. p'' In P /\ (p' = (\s. p s /\ p'' s))) /\ p' s) [forward]
  proof
    now [sufficient2]
      let p' be 'a->bool;
      assume p s [hyp];
      assume P p' [hyp2];
      assume p' s [hyp3];
      thus exists p'. (exists p''. p'' In P /\ (p' = (\s. p s /\ p'' s))) /\ p' s
      proof
        take \s. p s /\ p' s;
        exists p''. p'' In P /\ ((\s. p s /\ p' s) = (\s. p s /\ p'' s)) [sufficient4]
        proof
          take p';
        qed by ASM_REWRITE_TAC [IN], hyp2;
        (exists p''. p'' In P /\ ((\s. p s /\ p' s) = (\s. p s /\ p'' s))) /\
        p s /\
        p' s [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient4;
      qed by BETA_TAC, hyp, hyp2, hyp3, sufficient3;
    end;
  qed by REPEAT STRIP_TAC, sufficient2;
  (exists p'.
       (exists p''. p'' In P /\ (p' = (\s. p s /\ p'' s))) /\ p' s)
  ==> p s /\ (exists p. P p /\ p s) [backward]
  proof
    now [first]
      let p' p'' be 'a->bool;
      assume p'' In P [hyp4];
      assume p' = (\s. p s /\ p'' s) [hyp5];
      assume p' s [hyp6];
      thus p s by STRIP_ASSUME_TAC
        (BETA_RULE
           (SUBS [ASSUME `p' = (\s:'a. p s /\ p'' s)`]
              (ASSUME `(p':'a->bool) s`))), hyp4, hyp5, hyp6;
    end;
    now [second]
      let p' p'' be 'a->bool;
      assume p'' In P [hyp7];
      assume p' = (\s. p s /\ p'' s) [hyp8];
      assume p' s [hyp9];
      thus exists p. P p /\ p s
      proof
        take p'';
        p'' s [sufficient5] by STRIP_ASSUME_TAC
          (BETA_RULE
             (SUBS [ASSUME `p' = (\s:'a. p s /\ p'' s)`]
                (ASSUME `(p':'a->bool) s`))), hyp7, hyp8, hyp9;
      qed by REWRITE_TAC [REWRITE_RULE [IN] (ASSUME `(p'':'a->bool) In P`)], sufficient5;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  p s /\ (exists p. P p /\ p s) <=>
  (exists p'.
       (exists p''. p'' In P /\ (p' = (\s. p s /\ p'' s))) /\ p' s) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [LUB; AND_def], sufficient;
|miz})));;

let LEADSTO_thm35_lemma01_7 = TAC_PROOF
  (([],
   (`!(P:('a->bool)->bool) r' q q' st Pr.
    (!p'. p' In P ==> ((p /\* p') LEADSTO ((q /\* q') \/* r'))(CONS st Pr))
      ==>
        (!p'. (?p'''. p''' In P /\ (p' = p /\* p''')) ==>
                             (p' LEADSTO ((q /\* q') \/* r'))(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3271:4:LEADSTO_thm35_lemma01_7:0", {miz|parameter p be 'a->bool;
forall P r' q q' st Pr.
    (forall p'.
         p' In P ==> (p /\* p' LEADSTO q /\* q' \/* r') (CONS st Pr))
    ==> (forall p'.
             (exists p'''. p''' In P /\ (p' = p /\* p'''))
             ==> (p' LEADSTO q /\* q' \/* r') (CONS st Pr))
proof
  now [sufficient]
    let p''' p' q q' r' be 'a->bool;
    let P be ('a->bool)->bool;
    let st be 'a->'a;
    let Pr be ('a->'a)list;
    assume forall p'. p' In P ==> (p /\* p' LEADSTO q /\* q' \/* r') (CONS st Pr) [hyp];
    assume p''' In P [hyp2];
    assume p' = p /\* p''' [hyp3];
    thus (p' LEADSTO q /\* q' \/* r') (CONS st Pr)
    proof
      (p /\* p''' LEADSTO q /\* q' \/* r') (CONS st Pr) [fact] by MATCH_MP_TAC, hyp, hyp2;
    qed by ASM_REWRITE_TAC [], hyp3, fact;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz})));;

let LEADSTO_thm35_lemma01_8 = TAC_PROOF
  (([],
   (`!(P:('a->bool)->bool) r' q q' st Pr.
       (!p'.
        p' In P ==> ((p /\* p') LEADSTO ((q /\* q') \/* r'))(CONS st Pr))
          ==> (((p /\* (LUB P)) LEADSTO ((q /\* q') \/* r'))(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3282:4:LEADSTO_thm35_lemma01_8:0", {miz|parameter p be 'a->bool;
forall P r' q q' st Pr.
    (forall p'.
         p' In P ==> (p /\* p' LEADSTO q /\* q' \/* r') (CONS st Pr))
    ==> (p /\* LUB P LEADSTO q /\* q' \/* r') (CONS st Pr)
proof
  let P be ('a->bool)->bool;
  let r' q q' be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume forall p'. p' In P ==> (p /\* p' LEADSTO q /\* q' \/* r') (CONS st Pr) [hyp];
  (forall p'.
       (exists p''. p'' In P /\ (p' = p /\* p''))
       ==> (p' LEADSTO q /\* q' \/* r') (CONS st Pr))
  ==> (LUB (\p''. exists p'. p' In P /\ (p'' = p /\* p')) LEADSTO
       q /\* q' \/* r')
      (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm35_lemma01_5]
       (SPECL
          [`\p'':'a->bool. ?p'. p' In P /\ (p'' = (p /\* p'))`;
          `(q /\* q') \/* (r':'a->bool)`;
          `CONS (st:'a->'a) Pr`] LEADSTO_thm3a));
  (LUB (\p''. exists p'. p' In P /\ (p'' = p /\* p')) LEADSTO
   q /\* q' \/* r')
  (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (REWRITE_RULE [UNDISCH (SPEC_ALL LEADSTO_thm35_lemma01_7)]
       (ASSUME
          `(!p':'a->bool.
           (?p'''. p''' In P /\ (p' = p /\* p''')) ==>
           (p' LEADSTO ((q /\* q') \/* r'))(CONS st Pr)) ==>
         ((LUB(\p''. ?p'. p' In P /\ (p'' = p /\* p'))) LEADSTO
          ((q /\* q') \/* r'))
         (CONS st Pr)`)), hyp, fact;
qed by ASM_REWRITE_TAC [REWRITE_RULE [ETA_AX] (MK_ABS LEADSTO_thm35_lemma01_6)], fact2;
|miz})));;

let LEADSTO_thm35_lemma01_9 = TAC_PROOF
  (([],
   (`(!p:'a->bool.
        p In P ==>
        (!p' q' r.
          (p' LEADSTO q')(CONS st Pr) ==>
          (q UNLESS r)(CONS st Pr) ==>
          (q' UNLESS r)(CONS st Pr) ==>
          ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr)))
     ==>
     ((!p' q' r.
          (p' LEADSTO q')(CONS st Pr) ==>
          (q UNLESS r)(CONS st Pr) ==>
          (q' UNLESS r)(CONS st Pr) ==>
       (!p. p In P ==>
          ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr))))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3302:4:LEADSTO_thm35_lemma01_9:0", {miz|parameter P be ('a->bool)->bool;
parameter q be 'a->bool;
parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
(forall p.
     p In P
     ==> (forall p' q' r.
              (p' LEADSTO q') (CONS st Pr)
              ==> (q UNLESS r) (CONS st Pr)
              ==> (q' UNLESS r) (CONS st Pr)
              ==> (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr)))
==> (forall p' q' r.
         (p' LEADSTO q') (CONS st Pr)
         ==> (q UNLESS r) (CONS st Pr)
         ==> (q' UNLESS r) (CONS st Pr)
         ==> (forall p.
                  p In P
                  ==> (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr)))
proof
  assume forall p.
      p In P
      ==> (forall p' q' r.
               (p' LEADSTO q') (CONS st Pr)
               ==> (q UNLESS r) (CONS st Pr)
               ==> (q' UNLESS r) (CONS st Pr)
               ==> (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr)) [hyp];
  let p' q' r be 'a->bool;
  assume (p' LEADSTO q') (CONS st Pr) [hyp2];
  assume (q UNLESS r) (CONS st Pr) [hyp3];
  assume (q' UNLESS r) (CONS st Pr) [hyp4];
  let p be 'a->bool;
  assume p In P [hyp5];
qed by RES_TAC, hyp, hyp2, hyp3, hyp4, hyp5;
|miz})));;

let LEADSTO_thm35_lemma01_10 = TAC_PROOF
  (([],
  (`(!p:'a->bool. p In P ==> ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr))
      ==>
    (!p. p In P ==> ((p' /\* p) LEADSTO ((q /\* q') \/* r))(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3321:4:LEADSTO_thm35_lemma01_10:0", {miz|parameter P be ('a->bool)->bool;
parameter p' q q' r be 'a->bool;
parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
(forall p. p In P ==> (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr))
==> (forall p.
         p In P ==> (p' /\* p LEADSTO q /\* q' \/* r) (CONS st Pr))
proof
  assume forall p. p In P ==> (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr) [hyp];
  let p be 'a->bool;
  assume p In P [hyp2];
  (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr) [fact] by MATCH_MP_TAC, hyp, hyp2;
  (p /\* p' LEADSTO q' /\* q \/* r) (CONS st Pr) [sufficient] by (ONCE_REWRITE_TAC [AND_COMM_OR_lemma] THEN ASM_REWRITE_TAC []), hyp, hyp2, fact;
qed by ONCE_REWRITE_TAC
  [SPECL [`p':'a->bool`; `p:'a->bool`] AND_COMM_lemma], sufficient;
|miz})));;

let LEADSTO_thm35_lemma01a = TAC_PROOF
  (([],
   (`(!(p:'a->bool) q r'' r'.
        (r'' LEADSTO q)(CONS st Pr) ==>
        (p ENSURES r'')(CONS st Pr) ==>
        (q' UNLESS r')(CONS st Pr) ==>
        (q UNLESS r')(CONS st Pr) ==>
        (!p' q' r'.
          (p' LEADSTO q')(CONS st Pr) ==>
          (q UNLESS r')(CONS st Pr) ==>
          (q' UNLESS r')(CONS st Pr) ==>
          ((r'' /\* p') LEADSTO ((q /\* q') \/* r'))(CONS st Pr)) ==>
        ((p /\* r) LEADSTO ((q /\* q') \/* r'))(CONS st Pr))
       ==>
        (!(p:'a->bool) q r' r''.
        (r' LEADSTO q)(CONS st Pr) ==>
        (p ENSURES r')(CONS st Pr) ==>
        (q' UNLESS r'')(CONS st Pr) ==>
        (q UNLESS r'')(CONS st Pr) ==>
        (!p' q' r''.
          (p' LEADSTO q')(CONS st Pr) ==>
          (q UNLESS r'')(CONS st Pr) ==>
          (q' UNLESS r'')(CONS st Pr) ==>
          ((r' /\* p') LEADSTO ((q /\* q') \/* r''))(CONS st Pr)) ==>
        ((p /\* r) LEADSTO ((q /\* q') \/* r''))(CONS st Pr))`)),

  (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3332:4:LEADSTO_thm35_lemma01a:0", {miz|parameter r q' be 'a->bool;
parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
(forall p q r'' r'.
     (r'' LEADSTO q) (CONS st Pr)
     ==> (p ENSURES r'') (CONS st Pr)
     ==> (q' UNLESS r') (CONS st Pr)
     ==> (q UNLESS r') (CONS st Pr)
     ==> (forall p' q' r'.
              (p' LEADSTO q') (CONS st Pr)
              ==> (q UNLESS r') (CONS st Pr)
              ==> (q' UNLESS r') (CONS st Pr)
              ==> (r'' /\* p' LEADSTO q /\* q' \/* r') (CONS st Pr))
     ==> (p /\* r LEADSTO q /\* q' \/* r') (CONS st Pr))
==> (forall p q r' r''.
         (r' LEADSTO q) (CONS st Pr)
         ==> (p ENSURES r') (CONS st Pr)
         ==> (q' UNLESS r'') (CONS st Pr)
         ==> (q UNLESS r'') (CONS st Pr)
         ==> (forall p' q' r''.
                  (p' LEADSTO q') (CONS st Pr)
                  ==> (q UNLESS r'') (CONS st Pr)
                  ==> (q' UNLESS r'') (CONS st Pr)
                  ==> (r' /\* p' LEADSTO q /\* q' \/* r'') (CONS st Pr))
         ==> (p /\* r LEADSTO q /\* q' \/* r'') (CONS st Pr)) by REPEAT STRIP_TAC;
|miz}))
);;

(*
   Now we define a tactic that given one of the LEADSTO induction
   theorems can be used as a tactic to prove properties that require
   structural induction to prove the required propertie
*)
let LEADSTO_INDUCT0_TAC : tactic =
(
  try
    MATCH_MP_TAC LEADSTO_thm34b THEN REPEAT CONJ_TAC
  with Failure _ -> failwith "LEADSTO_INDUCT0_TAC Failed"
);;

let LEADSTO_thm35_lemma01 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q st Pr.
     (p LEADSTO q)(CONS st Pr) ==>
       !p' q' r. (p' LEADSTO q')(CONS st Pr)
           ==> (q UNLESS r)(CONS st Pr) ==> (q' UNLESS r)(CONS st Pr)
                  ==> ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3375:4:LEADSTO_thm35_lemma01:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))
         (((!) :(('a->bool)->bool)->bool)
          (\(p' :'a->bool).
           (((!) :(('a->bool)->bool)->bool)
            (\(q' :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(r :'a->bool).
               ((((==>) :bool->bool->bool)
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (q' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (q :'a->bool)) (r :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (q' :'a->bool)) (r :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))) (r :'a->bool)))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(r :'a->bool).
            (((!) :(('a->'a)->bool)->bool)
             (\(st :'a->'a).
              (((!) :(('a->'a)list->bool)->bool)
               (\(Pr :('a->'a)list).
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (q' :'a->bool)) (r :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (q :'a->bool)) (r :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  ((((==>) :bool->bool->bool)
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p' :'a->bool)) (q' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (p' :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool)))
                       (r :'a->bool)))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))) [2]
  proof
    let p p' q q' r be 'a->bool;
    let st be 'a->'a;
    let Pr be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q' :'a->bool)) (r :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [3];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (r :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [4];
    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [5];
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [6];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (IMP_RES_TAC LEADSTO_thm35_lemma00),6,5,4,3;
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)->bool)->bool)
       (\(st :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr :('a->'a)list))))
           (((!) :(('a->bool)->bool)->bool)
            (\(p' :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(q' :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(r :'a->bool).
                 ((((==>) :bool->bool->bool)
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (q :'a->bool)) (r :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (q' :'a->bool)) (r :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (p' :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool)))
                       (r :'a->bool)))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (((!) :(('a->bool)->bool)->bool)
   (\(r :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p' :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(q' :'a->bool).
            (((!) :(('a->bool)->bool)->bool)
             (\(r' :'a->bool).
              (((!) :(('a->'a)->bool)->bool)
               (\(st :'a->'a).
                (((!) :(('a->'a)list->bool)->bool)
                 (\(Pr :('a->'a)list).
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (q' :'a->bool)) (r' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (q :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p' :'a->bool)) (q' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((!) :(('a->bool)->bool)->bool)
                        (\(p' :'a->bool).
                         (((!) :(('a->bool)->bool)->bool)
                          (\(q' :'a->bool).
                           (((!) :(('a->bool)->bool)->bool)
                            (\(r' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p' :'a->bool)) (q' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q :'a->bool)) (r' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               ((((==>) :bool->bool->bool)
                                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (q' :'a->bool)) (r' :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (r :'a->bool)) (p' :'a->bool)))
                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (q :'a->bool)) (q' :'a->bool)))
                                   (r' :'a->bool)))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                      ((((==>) :bool->bool->bool)
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (r :'a->bool)) (q :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (p :'a->bool)) (r :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (p' :'a->bool)))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (q :'a->bool)) (q' :'a->bool)))
                           (r' :'a->bool)))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))))) [8]
  proof
    let r p p' q q' r' be 'a->bool;
    let st be 'a->'a;
    let Pr be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q' :'a->bool)) (r' :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [9];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (r' :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [10];
    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [11];
    assume (((!) :(('a->bool)->bool)->bool)
            (\(p' :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(q' :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(r' :'a->bool).
                 ((((==>) :bool->bool->bool)
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (q :'a->bool)) (r' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (q' :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (r :'a->bool)) (p' :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool)))
                       (r' :'a->bool)))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list)))))))))))) [12];
    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (r :'a->bool)) (q :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [13];
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (r :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [14];
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(p' :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(q :'a->bool).
            (((!) :(('a->bool)->bool)->bool)
             (\(q' :'a->bool).
              (((!) :(('a->bool)->bool)->bool)
               (\(r' :'a->bool).
                (((!) :(('a->'a)->bool)->bool)
                 (\(st :'a->'a).
                  (((!) :(('a->'a)list->bool)->bool)
                   (\(Pr :('a->'a)list).
                    ((((==>) :bool->bool->bool)
                      (((!) :(('a->bool)->bool)->bool)
                       (\(p' :'a->bool).
                        (((!) :(('a->bool)->bool)->bool)
                         (\(q' :'a->bool).
                          (((!) :(('a->bool)->bool)->bool)
                           (\(r' :'a->bool).
                            ((((==>) :bool->bool->bool)
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (p' :'a->bool)) (q' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q :'a->bool)) (r' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q' :'a->bool)) (r' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (r :'a->bool)) (p' :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (q :'a->bool)) (q' :'a->bool)))
                                  (r' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q :'a->bool)) (r' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (q' :'a->bool)) (r' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (p :'a->bool)) (r :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (r :'a->bool)) (q :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (p' :'a->bool)) (q' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (p' :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (q' :'a->bool)))
                             (r' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))))) [15]
    proof
      let r p p' q q' r' be 'a->bool;
      let st be 'a->'a;
      let Pr be ('a->'a)list;
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p' :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q' :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (q' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q :'a->bool)) (r' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q' :'a->bool)) (r' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool)) (p' :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (q' :'a->bool)))
                         (r' :'a->bool)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list)))))))))))) [16];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (q :'a->bool)) (r' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [17];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (q' :'a->bool)) (r' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [18];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [19];
      assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (r :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [20];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [21];
      ((((==>) :bool->bool->bool)
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (q' :'a->bool)) (q :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr :('a->'a)list))))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list)))))))
       ((((==>) :bool->bool->bool)
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list))))
        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (p' :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool))) (r' :'a->bool)))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))) [22]
      proof
        assume (((!) :(('a->bool)->bool)->bool)
                (\(q :'a->bool).
                 ((((==>) :bool->bool->bool)
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (q' :'a->bool)) (q :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p' :'a->bool)) (q :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list)))))) [23];
        assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))) [24];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->bool)->bool)->bool)
           (\(p' :'a->bool).
            ((((==>) :bool->bool->bool)
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list))))
             (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               ((((==>) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q' :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))))))))
         ((((==>) :bool->bool->bool)
           (((!) :(('a->bool)->bool)->bool)
            (\(p' :'a->bool).
             ((((==>) :bool->bool->bool)
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p' :'a->bool)) (q' :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))))
              (((!) :(('a->bool)->bool)->bool)
               (\(p :'a->bool).
                ((((==>) :bool->bool->bool)
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (p' :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))))))))
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(p :'a->bool).
              ((((==>) :bool->bool->bool)
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q :'a->bool))) (r' :'a->bool)))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list)))))))
           ((((==>) :bool->bool->bool)
             (((!) :(('a->bool)->bool)->bool)
              (\(p' :'a->bool).
               ((((==>) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p' :'a->bool)) (p :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q :'a->bool))) (r' :'a->bool)))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list)))))))
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (r :'a->bool)) (r' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               (((!) :(('a->bool)->bool)->bool)
                (\(p' :'a->bool).
                 ((((==>) :bool->bool->bool)
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (r :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))))))
             ((((==>) :bool->bool->bool)
               ((((==>) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (r :'a->bool)) (r' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                (((!) :(('a->bool)->bool)->bool)
                 (\(p' :'a->bool).
                  ((((==>) :bool->bool->bool)
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p' :'a->bool)) (q :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (p' :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (r :'a->bool)) (q :'a->bool))) (r' :'a->bool)))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))))))
              ((((==>) :bool->bool->bool)
                (((!) :(('a->bool)->bool)->bool)
                 (\(p'' :'a->bool).
                  ((((==>) :bool->bool->bool)
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p'' :'a->bool)) (q' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p' :'a->bool)) (p'' :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (q' :'a->bool)) (q' :'a->bool)))
                      (r' :'a->bool)))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list)))))))
               ((((==>) :bool->bool->bool)
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (r :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((!) :(('a->bool)->bool)->bool)
                     (\(q' :'a->bool).
                      ((((==>) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (q' :'a->bool)) (r' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       (((!) :(('a->bool)->bool)->bool)
                        (\(p' :'a->bool).
                         ((((==>) :bool->bool->bool)
                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (p' :'a->bool)) (q' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (p' :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r :'a->bool)) (q' :'a->bool)))
                             (r' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                ((((==>) :bool->bool->bool)
                  (((!) :(('a->bool)->bool)->bool)
                   (\(r :'a->bool).
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (q' :'a->bool)) (q :'a->bool)))
                          (r' :'a->bool))) (r :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q' :'a->bool)) (r :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p' :'a->bool)) (p :'a->bool))))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q' :'a->bool))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (q' :'a->bool)) (q :'a->bool)))
                            (r' :'a->bool)))) (r :'a->bool)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))))))
                 ((((==>) :bool->bool->bool)
                   (((!) :(('a->bool)->bool)->bool)
                    (\(r'' :'a->bool).
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (q' :'a->bool)) (q :'a->bool)))
                           (r' :'a->bool))) (r'' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (q' :'a->bool)) (r'' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p' :'a->bool))
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p' :'a->bool)) (r :'a->bool))))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (q' :'a->bool))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q' :'a->bool)) (q :'a->bool)))
                             (r' :'a->bool)))) (r'' :'a->bool)))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))))))
                  ((((==>) :bool->bool->bool)
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (r :'a->bool)) (r' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool)) (q :'a->bool)))
                        (r' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list)))))
                   ((((==>) :bool->bool->bool)
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (r :'a->bool)) (r' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (p :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (r :'a->bool)) (q :'a->bool)))
                         (r' :'a->bool)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list)))))
                    ((((==>) :bool->bool->bool)
                      (((!) :(('a->bool)->bool)->bool)
                       (\(r'' :'a->bool).
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q' :'a->bool)) (q :'a->bool)))
                              (r' :'a->bool))) (r'' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (r :'a->bool)) (r'' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool))
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (p' :'a->bool)) (p :'a->bool))))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r :'a->bool))
                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (q' :'a->bool)) (q :'a->bool)))
                                (r' :'a->bool)))) (r'' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))))))
                     ((((==>) :bool->bool->bool)
                       (((!) :(('a->bool)->bool)->bool)
                        (\(r'' :'a->bool).
                         ((((==>) :bool->bool->bool)
                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (q' :'a->bool)) (q :'a->bool)))
                               (r' :'a->bool))) (r'' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (r :'a->bool)) (r'' :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (p :'a->bool))
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (p' :'a->bool)) (r :'a->bool))))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (r :'a->bool))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (q' :'a->bool)) (q :'a->bool)))
                                 (r' :'a->bool)))) (r'' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))))))
                      ((((==>) :bool->bool->bool)
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p' :'a->bool)) (r :'a->bool)))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (q' :'a->bool)) (q :'a->bool)))
                           (r' :'a->bool)))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (p' :'a->bool)) (p :'a->bool)))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (q' :'a->bool)) (q :'a->bool)))
                            (r' :'a->bool)))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((!) :(('a->bool)->bool)->bool)
                           (\(r' :'a->bool).
                            ((((==>) :bool->bool->bool)
                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (r :'a->bool)) (r' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q :'a->bool)) (r' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (p :'a->bool)) (r :'a->bool)))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (r :'a->bool)) (q :'a->bool)))
                                 (r' :'a->bool)))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))))))
                         ((((==>) :bool->bool->bool)
                           (((!) :(('a->bool)->bool)->bool)
                            (\(r' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (r :'a->bool)) (r' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q :'a->bool)) (r' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (p :'a->bool)) (p :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (r :'a->bool)) (q :'a->bool)))
                                  (r' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (p' :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (q' :'a->bool)))
                             (r' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))) [25]
        proof
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(p' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (q' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((!) :(('a->bool)->bool)->bool)
                     (\(p :'a->bool).
                      ((((==>) :bool->bool->bool)
                        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (q' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (p' :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (q' :'a->bool)) (q' :'a->bool)))
                          (r' :'a->bool)))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))))))) [26];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(p' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (q' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((!) :(('a->bool)->bool)->bool)
                     (\(p :'a->bool).
                      ((((==>) :bool->bool->bool)
                        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (q :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (p' :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (q :'a->bool)) (q' :'a->bool)))
                          (r' :'a->bool)))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))))))) [27];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(p :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (r :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q :'a->bool)))
                       (r' :'a->bool)))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list)))))) [28];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(p' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (q :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (p :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q :'a->bool)))
                       (r' :'a->bool)))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list)))))) [29];
          assume ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (r :'a->bool)) (r' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((!) :(('a->bool)->bool)->bool)
                   (\(p' :'a->bool).
                    ((((==>) :bool->bool->bool)
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p' :'a->bool)) (q' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool)) (q' :'a->bool)))
                        (r' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))))) [30];
          assume ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (r :'a->bool)) (r' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((!) :(('a->bool)->bool)->bool)
                   (\(p' :'a->bool).
                    ((((==>) :bool->bool->bool)
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p' :'a->bool)) (q :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool)) (q :'a->bool)))
                        (r' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))))) [31];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(p'' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p'' :'a->bool)) (q' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (p'' :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q' :'a->bool)) (q' :'a->bool)))
                       (r' :'a->bool)))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list)))))) [32];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (r :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((!) :(('a->bool)->bool)->bool)
                     (\(q' :'a->bool).
                      ((((==>) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (q' :'a->bool)) (r' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       (((!) :(('a->bool)->bool)->bool)
                        (\(p' :'a->bool).
                         ((((==>) :bool->bool->bool)
                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (p' :'a->bool)) (q' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (p' :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r :'a->bool)) (q' :'a->bool)))
                             (r' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list)))))))))))) [33];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(r :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q' :'a->bool)) (q :'a->bool)))
                         (r' :'a->bool))) (r :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q' :'a->bool)) (r :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p' :'a->bool))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool)) (p :'a->bool))))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q' :'a->bool))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (q' :'a->bool)) (q :'a->bool)))
                           (r' :'a->bool)))) (r :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))))) [34];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(r'' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q' :'a->bool)) (q :'a->bool)))
                         (r' :'a->bool))) (r'' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q' :'a->bool)) (r'' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p' :'a->bool))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool)) (r :'a->bool))))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q' :'a->bool))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (q' :'a->bool)) (q :'a->bool)))
                           (r' :'a->bool)))) (r'' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))))) [35];
          assume ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (r :'a->bool)) (r' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (r :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (r :'a->bool)) (q :'a->bool))) (r' :'a->bool)))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list)))) [36];
          assume ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (r :'a->bool)) (r' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (r :'a->bool)) (q :'a->bool))) (r' :'a->bool)))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list)))) [37];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(r'' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q' :'a->bool)) (q :'a->bool)))
                         (r' :'a->bool))) (r'' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (r :'a->bool)) (r'' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool)) (p :'a->bool))))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (q' :'a->bool)) (q :'a->bool)))
                           (r' :'a->bool)))) (r'' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))))) [38];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(r'' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q' :'a->bool)) (q :'a->bool)))
                         (r' :'a->bool))) (r'' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (r :'a->bool)) (r'' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool)) (r :'a->bool))))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (q' :'a->bool)) (q :'a->bool)))
                           (r' :'a->bool)))) (r'' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))))) [39];
          assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (r :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q' :'a->bool)) (q :'a->bool))) (r' :'a->bool)))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))) [40];
          assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (p :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q' :'a->bool)) (q :'a->bool))) (r' :'a->bool)))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))) [41];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (r :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q :'a->bool)) (r' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool)) (q :'a->bool)))
                        (r' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))))) [42];
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (r :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q :'a->bool)) (r' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool)) (q :'a->bool)))
                        (r' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))))) [43];
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AND_COMM_lemma]),21,20,19,18,17,16,24,23,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,41;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm35_lemma00),21,20,19,18,17,16,24,23,25;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm2),21,20,19,18,17,16,22;
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(st :'a->'a).
          (((!) :(('a->'a)list->bool)->bool)
           (\(Pr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list))))
             (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r :'a->bool).
                   (((!) :(('a->bool)->bool)->bool)
                    (\(r' :'a->bool).
                     ((((==>) :bool->bool->bool)
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (r :'a->bool)) (q :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (r :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (q' :'a->bool)) (r' :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q :'a->bool)) (r' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((!) :(('a->bool)->bool)->bool)
                            (\(p' :'a->bool).
                             (((!) :(('a->bool)->bool)->bool)
                              (\(q' :'a->bool).
                               (((!) :(('a->bool)->bool)->bool)
                                (\(r' :'a->bool).
                                 ((((==>) :bool->bool->bool)
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (p' :'a->bool)) (q' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       (q :'a->bool)) (r' :'a->bool))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list))))
                                   ((((==>) :bool->bool->bool)
                                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        (q' :'a->bool)) (r' :'a->bool))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list))))
                                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (r :'a->bool)) (p' :'a->bool)))
                                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                          (q :'a->bool))
                                         (q' :'a->bool)))
                                       (r' :'a->bool)))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list)))))))))))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (p' :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (q' :'a->bool)))
                             (r' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))))) [44]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),15;
    (((!) :(('a->bool)->bool)->bool)
     (\(r' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(p :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(p' :'a->bool).
            (((!) :(('a->bool)->bool)->bool)
             (\(q :'a->bool).
              (((!) :(('a->bool)->bool)->bool)
               (\(q' :'a->bool).
                (((!) :(('a->bool)->bool)->bool)
                 (\(r'' :'a->bool).
                  (((!) :(('a->'a)->bool)->bool)
                   (\(st :'a->'a).
                    (((!) :(('a->'a)list->bool)->bool)
                     (\(Pr :('a->'a)list).
                      ((((==>) :bool->bool->bool)
                        (((!) :(('a->bool)->bool)->bool)
                         (\(p' :'a->bool).
                          (((!) :(('a->bool)->bool)->bool)
                           (\(q' :'a->bool).
                            (((!) :(('a->bool)->bool)->bool)
                             (\(r'' :'a->bool).
                              ((((==>) :bool->bool->bool)
                                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (p' :'a->bool)) (q' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               ((((==>) :bool->bool->bool)
                                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (q :'a->bool)) (r'' :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (q' :'a->bool)) (r'' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (r' :'a->bool)) (p' :'a->bool)))
                                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (q :'a->bool)) (q' :'a->bool)))
                                    (r'' :'a->bool)))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                       ((((==>) :bool->bool->bool)
                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (q :'a->bool)) (r'' :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q' :'a->bool)) (r'' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (p :'a->bool)) (r' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (r' :'a->bool)) (q :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           ((((==>) :bool->bool->bool)
                             (((!) :(('a->bool)->bool)->bool)
                              (\(p :'a->bool).
                               (((!) :(('a->bool)->bool)->bool)
                                (\(q :'a->bool).
                                 (((!) :(('a->bool)->bool)->bool)
                                  (\(r' :'a->bool).
                                   (((!) :(('a->bool)->bool)->bool)
                                    (\(r'' :'a->bool).
                                     ((((==>) :bool->bool->bool)
                                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                          (r' :'a->bool))
                                         (q :'a->bool))
                                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                          (st :'a->'a))
                                         (Pr :('a->'a)list))))
                                      ((((==>) :bool->bool->bool)
                                        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                           (p :'a->bool))
                                          (r' :'a->bool))
                                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                           (st :'a->'a))
                                          (Pr :('a->'a)list))))
                                       ((((==>) :bool->bool->bool)
                                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            (q' :'a->bool))
                                           (r'' :'a->bool))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list))))
                                        ((((==>) :bool->bool->bool)
                                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q :'a->bool))
                                            (r'' :'a->bool))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list))))
                                         ((((==>) :bool->bool->bool)
                                           (((!) :(('a->bool)->bool)->bool)
                                            (\(p' :'a->bool).
                                             (((!) :(('a->bool)->bool)->bool)
                                             (\(q' :'a->bool).
                                             (((!) :(('a->bool)->bool)->bool)
                                             (\(r'' :'a->bool).
                                             ((((==>) :bool->bool->bool)
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (p' :'a->bool))
                                             (q' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                             ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q :'a->bool))
                                             (r'' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                             ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q' :'a->bool))
                                             (r'' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (r' :'a->bool))
                                             (p' :'a->bool)))
                                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (q :'a->bool))
                                             (q' :'a->bool)))
                                             (r'' :'a->bool)))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list)))))))))))))
                                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (p :'a->bool))
                                             (r :'a->bool)))
                                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (q :'a->bool))
                                             (q' :'a->bool)))
                                             (r'' :'a->bool)))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list)))))))))))))))))
                            ((((==>) :bool->bool->bool)
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (r :'a->bool)) (q' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p' :'a->bool)) (r :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (p :'a->bool)) (p' :'a->bool)))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (q :'a->bool)) (q' :'a->bool)))
                                 (r'' :'a->bool)))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))))))))) [45]
    proof
      let r' r p p' q q' r'' be 'a->bool;
      let st be 'a->'a;
      let Pr be ('a->'a)list;
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p' :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q' :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r'' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (q' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q :'a->bool)) (r'' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q' :'a->bool)) (r'' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r' :'a->bool)) (p' :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (q' :'a->bool)))
                         (r'' :'a->bool)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list)))))))))))) [46];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (q :'a->bool)) (r'' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [47];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (q' :'a->bool)) (r'' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [48];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [49];
      assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (r' :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [50];
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   (((!) :(('a->bool)->bool)->bool)
                    (\(r'' :'a->bool).
                     ((((==>) :bool->bool->bool)
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (r' :'a->bool)) (q :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (r' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (q' :'a->bool)) (r'' :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q :'a->bool)) (r'' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((!) :(('a->bool)->bool)->bool)
                            (\(p' :'a->bool).
                             (((!) :(('a->bool)->bool)->bool)
                              (\(q' :'a->bool).
                               (((!) :(('a->bool)->bool)->bool)
                                (\(r'' :'a->bool).
                                 ((((==>) :bool->bool->bool)
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (p' :'a->bool)) (q' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       (q :'a->bool)) (r'' :'a->bool))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list))))
                                   ((((==>) :bool->bool->bool)
                                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        (q' :'a->bool))
                                       (r'' :'a->bool))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list))))
                                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (r' :'a->bool))
                                        (p' :'a->bool)))
                                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                          (q :'a->bool))
                                         (q' :'a->bool)))
                                       (r'' :'a->bool)))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list)))))))))))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (r :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (q' :'a->bool)))
                             (r'' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))) [51];
      assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (r :'a->bool)) (q' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [52];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (r :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [53];
      ((((==>) :bool->bool->bool)
        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p' :'a->bool)) (q' :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))
       ((((==>) :bool->bool->bool)
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list))))
        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (p' :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool))) (r'' :'a->bool)))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))) [54]
      proof
        assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p' :'a->bool)) (q' :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))) [55];
        assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))) [56];
        ((((==>) :bool->bool->bool)
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p' :'a->bool)) (r :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (r' :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))))
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (p' :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool))) (r'' :'a->bool)))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))) [57]
        proof
          assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (r :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))) [58];
          assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (r' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))) [59];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r' :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr :('a->'a)list))))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (q' :'a->bool))) (r'' :'a->bool)))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list)))) [60]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (r' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))) [61];
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (r :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list))))
             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool))) (r'' :'a->bool)))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list)))) [62]
            proof
              assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (r :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))) [63];
              ((((==>) :bool->bool->bool)
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (r :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (r' :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (r' :'a->bool)) (r :'a->bool))))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))) (r'' :'a->bool)))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list)))) [64]
              proof
                assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (p' :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (r :'a->bool)))
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (p' :'a->bool)) (r' :'a->bool))))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (r' :'a->bool)) (r :'a->bool))))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))) [65];
                ((((==>) :bool->bool->bool)
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (r' :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (r' :'a->bool)) (r :'a->bool))))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (p' :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))) (r'' :'a->bool)))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list)))) [66]
                proof
                  assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (p :'a->bool)) (p' :'a->bool)))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (p :'a->bool)) (r :'a->bool)))
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (p' :'a->bool)) (r' :'a->bool))))
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (r' :'a->bool)) (r :'a->bool))))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))) [67];
                  ((((==>) :bool->bool->bool)
                    ((((==>) :bool->bool->bool)
                      (((!) :(('a->bool)->bool)->bool)
                       (\(p' :'a->bool).
                        (((!) :(('a->bool)->bool)->bool)
                         (\(q'' :'a->bool).
                          (((!) :(('a->bool)->bool)->bool)
                           (\(r'' :'a->bool).
                            ((((==>) :bool->bool->bool)
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (p' :'a->bool)) (q'' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q' :'a->bool)) (r'' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q'' :'a->bool)) (r'' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (r :'a->bool)) (p' :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (q' :'a->bool)) (q'' :'a->bool)))
                                  (r'' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p' :'a->bool)) (r :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q' :'a->bool)) (q' :'a->bool)))
                        (r'' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list)))))
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (q' :'a->bool)))
                        (r'' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((!) :(('a->bool)->bool)->bool)
                       (\(p' :'a->bool).
                        ((((==>) :bool->bool->bool)
                          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (p' :'a->bool)) (p :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         (((!) :(('a->bool)->bool)->bool)
                          (\(r'' :'a->bool).
                           ((((==>) :bool->bool->bool)
                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (q' :'a->bool)) (r'' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            ((((==>) :bool->bool->bool)
                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (q :'a->bool)) (r'' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((!) :(('a->bool)->bool)->bool)
                                (\(p' :'a->bool).
                                 (((!) :(('a->bool)->bool)->bool)
                                  (\(q' :'a->bool).
                                   (((!) :(('a->bool)->bool)->bool)
                                    (\(r'' :'a->bool).
                                     ((((==>) :bool->bool->bool)
                                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                          (p' :'a->bool))
                                         (q' :'a->bool))
                                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                          (st :'a->'a))
                                         (Pr :('a->'a)list))))
                                      ((((==>) :bool->bool->bool)
                                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                           (q :'a->bool))
                                          (r'' :'a->bool))
                                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                           (st :'a->'a))
                                          (Pr :('a->'a)list))))
                                       ((((==>) :bool->bool->bool)
                                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            (q' :'a->bool))
                                           (r'' :'a->bool))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list))))
                                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (p :'a->bool))
                                            (p' :'a->bool)))
                                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                              (q :'a->bool))
                                             (q' :'a->bool)))
                                           (r'' :'a->bool)))
                                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                           (st :'a->'a))
                                          (Pr :('a->'a)list)))))))))))))
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (p' :'a->bool)) (r :'a->bool)))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (q :'a->bool)) (q' :'a->bool)))
                                 (r'' :'a->bool)))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))))))))))
                     ((((==>) :bool->bool->bool)
                       (((!) :(('a->bool)->bool)->bool)
                        (\(p :'a->bool).
                         ((((==>) :bool->bool->bool)
                           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (p :'a->bool)) (p' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          (((!) :(('a->bool)->bool)->bool)
                           (\(r'' :'a->bool).
                            ((((==>) :bool->bool->bool)
                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (q' :'a->bool)) (r'' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q' :'a->bool)) (r'' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((!) :(('a->bool)->bool)->bool)
                                 (\(p'' :'a->bool).
                                  (((!) :(('a->bool)->bool)->bool)
                                   (\(q'' :'a->bool).
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(r'' :'a->bool).
                                      ((((==>) :bool->bool->bool)
                                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                           (p'' :'a->bool))
                                          (q'' :'a->bool))
                                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                           (st :'a->'a))
                                          (Pr :('a->'a)list))))
                                       ((((==>) :bool->bool->bool)
                                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            (q' :'a->bool))
                                           (r'' :'a->bool))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list))))
                                        ((((==>) :bool->bool->bool)
                                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q'' :'a->bool))
                                            (r'' :'a->bool))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list))))
                                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                              (p' :'a->bool))
                                             (p'' :'a->bool)))
                                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                               (q' :'a->bool))
                                              (q'' :'a->bool)))
                                            (r'' :'a->bool)))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list)))))))))))))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (p :'a->bool)) (r :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (q' :'a->bool)) (q' :'a->bool)))
                                  (r'' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))))))))))
                      ((((==>) :bool->bool->bool)
                        (((!) :(('a->bool)->bool)->bool)
                         (\(p' :'a->bool).
                          ((((==>) :bool->bool->bool)
                            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (p' :'a->bool)) (p :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           (((!) :(('a->bool)->bool)->bool)
                            (\(r'' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q' :'a->bool)) (r'' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (r' :'a->bool)) (r'' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               ((((==>) :bool->bool->bool)
                                 (((!) :(('a->bool)->bool)->bool)
                                  (\(p' :'a->bool).
                                   (((!) :(('a->bool)->bool)->bool)
                                    (\(q' :'a->bool).
                                     (((!) :(('a->bool)->bool)->bool)
                                      (\(r'' :'a->bool).
                                       ((((==>) :bool->bool->bool)
                                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            (p' :'a->bool))
                                           (q' :'a->bool))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list))))
                                        ((((==>) :bool->bool->bool)
                                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (r' :'a->bool))
                                            (r'' :'a->bool))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list))))
                                         ((((==>) :bool->bool->bool)
                                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                              (q' :'a->bool))
                                             (r'' :'a->bool))
                                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                              (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                               (p :'a->bool))
                                              (p' :'a->bool)))
                                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                (r' :'a->bool))
                                               (q' :'a->bool)))
                                             (r'' :'a->bool)))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list)))))))))))))
                                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (p' :'a->bool)) (r :'a->bool)))
                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (r' :'a->bool)) (q' :'a->bool)))
                                   (r'' :'a->bool)))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))))))))))
                       ((((==>) :bool->bool->bool)
                         (((!) :(('a->bool)->bool)->bool)
                          (\(p :'a->bool).
                           ((((==>) :bool->bool->bool)
                             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (p :'a->bool)) (p' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            (((!) :(('a->bool)->bool)->bool)
                             (\(r'' :'a->bool).
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q' :'a->bool)) (r'' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               ((((==>) :bool->bool->bool)
                                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (r :'a->bool)) (r'' :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                ((((==>) :bool->bool->bool)
                                  (((!) :(('a->bool)->bool)->bool)
                                   (\(p'' :'a->bool).
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(q' :'a->bool).
                                      (((!) :(('a->bool)->bool)->bool)
                                       (\(r'' :'a->bool).
                                        ((((==>) :bool->bool->bool)
                                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (p'' :'a->bool))
                                            (q' :'a->bool))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list))))
                                         ((((==>) :bool->bool->bool)
                                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                              (r :'a->bool))
                                             (r'' :'a->bool))
                                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                              (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                          ((((==>) :bool->bool->bool)
                                            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                               (q' :'a->bool))
                                              (r'' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                               (st :'a->'a))
                                              (Pr :('a->'a)list))))
                                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                (p' :'a->bool))
                                               (p'' :'a->bool)))
                                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                 (r :'a->bool))
                                                (q' :'a->bool)))
                                              (r'' :'a->bool)))
                                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                              (st :'a->'a))
                                             (Pr :('a->'a)list)))))))))))))
                                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (p :'a->bool)) (r :'a->bool)))
                                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (r :'a->bool)) (q' :'a->bool)))
                                    (r'' :'a->bool)))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))))))))))
                        ((((==>) :bool->bool->bool)
                          (((!) :(('a->bool)->bool)->bool)
                           (\(p'' :'a->bool).
                            ((((==>) :bool->bool->bool)
                              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (p'' :'a->bool))
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (p' :'a->bool)))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             (((!) :(('a->bool)->bool)->bool)
                              (\(r'' :'a->bool).
                               ((((==>) :bool->bool->bool)
                                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (q' :'a->bool)) (r'' :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                           (p :'a->bool))
                                          (r :'a->bool)))
                                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                          (p' :'a->bool))
                                         (r' :'a->bool))))
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (r' :'a->bool)) (r :'a->bool))))
                                    (r'' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 ((((==>) :bool->bool->bool)
                                   (((!) :(('a->bool)->bool)->bool)
                                    (\(p'' :'a->bool).
                                     (((!) :(('a->bool)->bool)->bool)
                                      (\(q' :'a->bool).
                                       (((!) :(('a->bool)->bool)->bool)
                                        (\(r'' :'a->bool).
                                         ((((==>) :bool->bool->bool)
                                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                              (p'' :'a->bool))
                                             (q' :'a->bool))
                                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                              (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                          ((((==>) :bool->bool->bool)
                                            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                     (p :'a->bool))
                                                    (r :'a->bool)))
                                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                    (p' :'a->bool))
                                                   (r' :'a->bool))))
                                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                  (r' :'a->bool))
                                                 (r :'a->bool))))
                                              (r'' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                               (st :'a->'a))
                                              (Pr :('a->'a)list))))
                                           ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                (q' :'a->bool))
                                               (r'' :'a->bool))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list))))
                                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                   (p :'a->bool))
                                                  (p' :'a->bool)))
                                                (p'' :'a->bool)))
                                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                        (p :'a->bool))
                                                       (r :'a->bool)))
                                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                       (p' :'a->bool))
                                                      (r' :'a->bool))))
                                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                     (r' :'a->bool))
                                                    (r :'a->bool))))
                                                 (q' :'a->bool)))
                                               (r'' :'a->bool)))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                               (st :'a->'a))
                                              (Pr :('a->'a)list)))))))))))))
                                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (p'' :'a->bool)) (r :'a->bool)))
                                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                              (p :'a->bool))
                                             (r :'a->bool)))
                                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (p' :'a->bool))
                                            (r' :'a->bool))))
                                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                           (r' :'a->bool))
                                          (r :'a->bool))))
                                       (q' :'a->bool)))
                                     (r'' :'a->bool)))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))))))))))
                         ((((==>) :bool->bool->bool)
                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r' :'a->bool)) (r :'a->bool)))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q' :'a->bool)))
                              (r'' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (r' :'a->bool)) (r' :'a->bool)))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (q :'a->bool)) (q :'a->bool)))
                               (r'' :'a->bool)))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           ((((==>) :bool->bool->bool)
                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (r' :'a->bool)) (p :'a->bool)))
                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (q :'a->bool)) (q :'a->bool)))
                                (r'' :'a->bool)))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            ((((==>) :bool->bool->bool)
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (r' :'a->bool)) (p' :'a->bool)))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (q :'a->bool)) (q' :'a->bool)))
                                 (r'' :'a->bool)))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               ((((==>) :bool->bool->bool)
                                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (r' :'a->bool)) (r'' :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (r' :'a->bool)) (p :'a->bool)))
                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (q :'a->bool)) (r' :'a->bool)))
                                   (r'' :'a->bool)))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list)))))
                              ((((==>) :bool->bool->bool)
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (r :'a->bool)) (r'' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (r' :'a->bool)) (p' :'a->bool)))
                                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (q :'a->bool)) (r :'a->bool)))
                                    (r'' :'a->bool)))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list)))))
                               ((((==>) :bool->bool->bool)
                                 ((((==>) :bool->bool->bool)
                                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                            (p :'a->bool))
                                           (r :'a->bool)))
                                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                           (p' :'a->bool))
                                          (r' :'a->bool))))
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (r' :'a->bool)) (r :'a->bool))))
                                     (r'' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (r' :'a->bool))
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (p :'a->bool)) (p' :'a->bool))))
                                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (q :'a->bool))
                                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (p :'a->bool))
                                            (r :'a->bool)))
                                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                            (p' :'a->bool))
                                           (r' :'a->bool))))
                                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                          (r' :'a->bool))
                                         (r :'a->bool)))))
                                     (r'' :'a->bool)))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list)))))
                                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (p :'a->bool)) (p' :'a->bool)))
                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (q :'a->bool)) (q' :'a->bool)))
                                   (r'' :'a->bool)))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))) [68]
                  proof
                    assume ((((==>) :bool->bool->bool)
                             (((!) :(('a->bool)->bool)->bool)
                              (\(p' :'a->bool).
                               (((!) :(('a->bool)->bool)->bool)
                                (\(q'' :'a->bool).
                                 (((!) :(('a->bool)->bool)->bool)
                                  (\(r'' :'a->bool).
                                   ((((==>) :bool->bool->bool)
                                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        (p' :'a->bool))
                                       (q'' :'a->bool))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list))))
                                    ((((==>) :bool->bool->bool)
                                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                         (q' :'a->bool))
                                        (r'' :'a->bool))
                                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                         (st :'a->'a))
                                        (Pr :('a->'a)list))))
                                     ((((==>) :bool->bool->bool)
                                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                          (q'' :'a->bool))
                                         (r'' :'a->bool))
                                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                          (st :'a->'a))
                                         (Pr :('a->'a)list))))
                                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                           (r :'a->bool))
                                          (p' :'a->bool)))
                                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                            (q' :'a->bool))
                                           (q'' :'a->bool)))
                                         (r'' :'a->bool)))
                                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                         (st :'a->'a))
                                        (Pr :('a->'a)list)))))))))))))
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (p' :'a->bool)) (r :'a->bool)))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (q' :'a->bool)) (q' :'a->bool)))
                               (r'' :'a->bool)))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list)))) [69];
                    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (p :'a->bool)) (r :'a->bool)))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q' :'a->bool)))
                              (r'' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))) [70];
                    assume (((!) :(('a->bool)->bool)->bool)
                            (\(p' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p' :'a->bool)) (p :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              (((!) :(('a->bool)->bool)->bool)
                               (\(r'' :'a->bool).
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (q' :'a->bool)) (r'' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 ((((==>) :bool->bool->bool)
                                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (q :'a->bool)) (r'' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(p' :'a->bool).
                                      (((!) :(('a->bool)->bool)->bool)
                                       (\(q' :'a->bool).
                                        (((!) :(('a->bool)->bool)->bool)
                                         (\(r'' :'a->bool).
                                          ((((==>) :bool->bool->bool)
                                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                               (p' :'a->bool))
                                              (q' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                               (st :'a->'a))
                                              (Pr :('a->'a)list))))
                                           ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                (q :'a->bool))
                                               (r'' :'a->bool))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list))))
                                            ((((==>) :bool->bool->bool)
                                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                 (q' :'a->bool))
                                                (r'' :'a->bool))
                                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                 (st :'a->'a))
                                                (Pr :('a->'a)list))))
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                  (p :'a->bool))
                                                 (p' :'a->bool)))
                                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                   (q :'a->bool))
                                                  (q' :'a->bool)))
                                                (r'' :'a->bool)))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list)))))))))))))
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (p' :'a->bool)) (r :'a->bool)))
                                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (q :'a->bool)) (q' :'a->bool)))
                                      (r'' :'a->bool)))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))))))))) [71];
                    assume (((!) :(('a->bool)->bool)->bool)
                            (\(p :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p :'a->bool)) (p' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              (((!) :(('a->bool)->bool)->bool)
                               (\(r'' :'a->bool).
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (q' :'a->bool)) (r'' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 ((((==>) :bool->bool->bool)
                                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (q' :'a->bool)) (r'' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(p'' :'a->bool).
                                      (((!) :(('a->bool)->bool)->bool)
                                       (\(q'' :'a->bool).
                                        (((!) :(('a->bool)->bool)->bool)
                                         (\(r'' :'a->bool).
                                          ((((==>) :bool->bool->bool)
                                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                               (p'' :'a->bool))
                                              (q'' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                               (st :'a->'a))
                                              (Pr :('a->'a)list))))
                                           ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                (q' :'a->bool))
                                               (r'' :'a->bool))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list))))
                                            ((((==>) :bool->bool->bool)
                                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                 (q'' :'a->bool))
                                                (r'' :'a->bool))
                                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                 (st :'a->'a))
                                                (Pr :('a->'a)list))))
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                  (p' :'a->bool))
                                                 (p'' :'a->bool)))
                                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                   (q' :'a->bool))
                                                  (q'' :'a->bool)))
                                                (r'' :'a->bool)))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list)))))))))))))
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (p :'a->bool)) (r :'a->bool)))
                                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (q' :'a->bool))
                                        (q' :'a->bool)))
                                      (r'' :'a->bool)))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))))))))) [72];
                    assume (((!) :(('a->bool)->bool)->bool)
                            (\(p' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p' :'a->bool)) (p :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              (((!) :(('a->bool)->bool)->bool)
                               (\(r'' :'a->bool).
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (q' :'a->bool)) (r'' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 ((((==>) :bool->bool->bool)
                                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (r' :'a->bool)) (r'' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(p' :'a->bool).
                                      (((!) :(('a->bool)->bool)->bool)
                                       (\(q' :'a->bool).
                                        (((!) :(('a->bool)->bool)->bool)
                                         (\(r'' :'a->bool).
                                          ((((==>) :bool->bool->bool)
                                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                               (p' :'a->bool))
                                              (q' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                               (st :'a->'a))
                                              (Pr :('a->'a)list))))
                                           ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                (r' :'a->bool))
                                               (r'' :'a->bool))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list))))
                                            ((((==>) :bool->bool->bool)
                                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                 (q' :'a->bool))
                                                (r'' :'a->bool))
                                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                 (st :'a->'a))
                                                (Pr :('a->'a)list))))
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                  (p :'a->bool))
                                                 (p' :'a->bool)))
                                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                   (r' :'a->bool))
                                                  (q' :'a->bool)))
                                                (r'' :'a->bool)))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list)))))))))))))
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (p' :'a->bool)) (r :'a->bool)))
                                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (r' :'a->bool))
                                        (q' :'a->bool)))
                                      (r'' :'a->bool)))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))))))))) [73];
                    assume (((!) :(('a->bool)->bool)->bool)
                            (\(p :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p :'a->bool)) (p' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              (((!) :(('a->bool)->bool)->bool)
                               (\(r'' :'a->bool).
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (q' :'a->bool)) (r'' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 ((((==>) :bool->bool->bool)
                                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (r :'a->bool)) (r'' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(p'' :'a->bool).
                                      (((!) :(('a->bool)->bool)->bool)
                                       (\(q' :'a->bool).
                                        (((!) :(('a->bool)->bool)->bool)
                                         (\(r'' :'a->bool).
                                          ((((==>) :bool->bool->bool)
                                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                               (p'' :'a->bool))
                                              (q' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                               (st :'a->'a))
                                              (Pr :('a->'a)list))))
                                           ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                (r :'a->bool))
                                               (r'' :'a->bool))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list))))
                                            ((((==>) :bool->bool->bool)
                                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                 (q' :'a->bool))
                                                (r'' :'a->bool))
                                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                 (st :'a->'a))
                                                (Pr :('a->'a)list))))
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                  (p' :'a->bool))
                                                 (p'' :'a->bool)))
                                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                   (r :'a->bool))
                                                  (q' :'a->bool)))
                                                (r'' :'a->bool)))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list)))))))))))))
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (p :'a->bool)) (r :'a->bool)))
                                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (r :'a->bool)) (q' :'a->bool)))
                                      (r'' :'a->bool)))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))))))))) [74];
                    assume (((!) :(('a->bool)->bool)->bool)
                            (\(p'' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p'' :'a->bool))
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (p :'a->bool)) (p' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              (((!) :(('a->bool)->bool)->bool)
                               (\(r'' :'a->bool).
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (q' :'a->bool)) (r'' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 ((((==>) :bool->bool->bool)
                                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                            (p :'a->bool))
                                           (r :'a->bool)))
                                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                           (p' :'a->bool))
                                          (r' :'a->bool))))
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (r' :'a->bool)) (r :'a->bool))))
                                     (r'' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(p'' :'a->bool).
                                      (((!) :(('a->bool)->bool)->bool)
                                       (\(q' :'a->bool).
                                        (((!) :(('a->bool)->bool)->bool)
                                         (\(r'' :'a->bool).
                                          ((((==>) :bool->bool->bool)
                                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                               (p'' :'a->bool))
                                              (q' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                               (st :'a->'a))
                                              (Pr :('a->'a)list))))
                                           ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                      (p :'a->bool))
                                                     (r :'a->bool)))
                                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                     (p' :'a->bool))
                                                    (r' :'a->bool))))
                                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                   (r' :'a->bool))
                                                  (r :'a->bool))))
                                               (r'' :'a->bool))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list))))
                                            ((((==>) :bool->bool->bool)
                                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                 (q' :'a->bool))
                                                (r'' :'a->bool))
                                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                 (st :'a->'a))
                                                (Pr :('a->'a)list))))
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                    (p :'a->bool))
                                                   (p' :'a->bool)))
                                                 (p'' :'a->bool)))
                                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                         (p :'a->bool))
                                                        (r :'a->bool)))
                                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                        (p' :'a->bool))
                                                       (r' :'a->bool))))
                                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                                      (r' :'a->bool))
                                                     (r :'a->bool))))
                                                  (q' :'a->bool)))
                                                (r'' :'a->bool)))
                                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                                (st :'a->'a))
                                               (Pr :('a->'a)list)))))))))))))
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (p'' :'a->bool)) (r :'a->bool)))
                                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                               (p :'a->bool))
                                              (r :'a->bool)))
                                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                              (p' :'a->bool))
                                             (r' :'a->bool))))
                                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                            (r' :'a->bool))
                                           (r :'a->bool))))
                                        (q' :'a->bool)))
                                      (r'' :'a->bool)))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))))))))) [75];
                    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r' :'a->bool)) (r :'a->bool)))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q' :'a->bool)))
                              (r'' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))) [76];
                    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r' :'a->bool)) (r' :'a->bool)))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q :'a->bool)))
                              (r'' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))) [77];
                    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r' :'a->bool)) (p :'a->bool)))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q :'a->bool)))
                              (r'' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))) [78];
                    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r' :'a->bool)) (p' :'a->bool)))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q' :'a->bool)))
                              (r'' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))) [79];
                    assume ((((==>) :bool->bool->bool)
                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (r' :'a->bool)) (r'' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (r' :'a->bool)) (p :'a->bool)))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (q :'a->bool)) (r' :'a->bool)))
                               (r'' :'a->bool)))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list)))) [80];
                    assume ((((==>) :bool->bool->bool)
                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (r :'a->bool)) (r'' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (r' :'a->bool)) (p' :'a->bool)))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (q :'a->bool)) (r :'a->bool)))
                               (r'' :'a->bool)))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list)))) [81];
                    assume ((((==>) :bool->bool->bool)
                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (p :'a->bool)) (r :'a->bool)))
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (p' :'a->bool)) (r' :'a->bool))))
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (r' :'a->bool)) (r :'a->bool))))
                               (r'' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (r' :'a->bool))
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (p' :'a->bool))))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (q :'a->bool))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (p :'a->bool)) (r :'a->bool)))
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (p' :'a->bool)) (r' :'a->bool))))
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (r' :'a->bool)) (r :'a->bool)))))
                               (r'' :'a->bool)))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list)))) [82];
                    ((((==>) :bool->bool->bool)
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (p' :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (q' :'a->bool)))
                             (r'' :'a->bool)))
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (r :'a->bool))))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool)) (r' :'a->bool))))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (q' :'a->bool)))
                        (r'' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list)))) [83]
                    proof
                      assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (p' :'a->bool)))
                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (q :'a->bool)) (q' :'a->bool)))
                                    (r'' :'a->bool)))
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (p :'a->bool)) (r :'a->bool))))
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (p' :'a->bool)) (r' :'a->bool))))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))) [84];
                      ((((==>) :bool->bool->bool)
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (p' :'a->bool)))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (q' :'a->bool)))
                             (r'' :'a->bool)))
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (r :'a->bool))))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (p' :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (q :'a->bool)) (q' :'a->bool)))
                          (r'' :'a->bool)))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list)))) [85]
                      proof
                        assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (p' :'a->bool)))
                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (q :'a->bool)) (q' :'a->bool)))
                                  (r'' :'a->bool)))
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (r :'a->bool))))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))) [86];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [REWRITE_RULE [OR_OR_lemma]
     (REWRITE_RULE
        [ASSUME
           (parse_term
              "(((p:'a->bool) /\\* r) LEADSTO ((q /\\* q') \\/* r''))(CONS st Pr)");
        ASSUME
          (parse_term
             "(((p:'a->bool) /\\* p') LEADSTO\n                  (((q /\\* q') \\/* r'') \\/* (p /\\* r)))(CONS st Pr)")]
        (SPECL
           [parse_term "(p:'a->bool) /\\* p'";
           parse_term "((q:'a->bool) /\\* q') \\/* r''";
           parse_term "(p:'a->bool) /\\* r";
           parse_term "((q:'a->bool) /\\* q') \\/* r''";
           parse_term "st:'a->'a";
           parse_term "Pr:('a->'a)list"] LEADSTO_thm28))]),53,52,51,50,49,48,47,46,56,55,59,58,61,63,65,67,82,81,80,79,78,77,76,75,74,73,72,71,70,69,84,86;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (REWRITE_RULE [LEADSTO_thm35_lemma01_2]
     (REWRITE_RULE
        [ONCE_REWRITE_RULE
           [SPECL [parse_term "r':'a->bool"; parse_term "p':'a->bool"]
              AND_COMM_lemma]
           (ASSUME
              (parse_term
                 "(((r':'a->bool) /\\* p') LEADSTO ((q /\\* q') \\/* r''))\n                 (CONS st Pr)"));
        ASSUME
          (parse_term
             "(((p:'a->bool) /\\* p') LEADSTO\n         ((((q /\\* q') \\/* r'') \\/* (p /\\* r)) \\/* (p' /\\* r')))\n                  (CONS st Pr)")]
        (SPECL
           [parse_term "(p:'a->bool) /\\* p'";
           parse_term "(((q:'a->bool) /\\* q') \\/* r'') \\/* (p /\\* r)";
           parse_term "(p':'a->bool) /\\* r'";
           parse_term "((q':'a->bool) /\\* q) \\/* r''";
           parse_term "st:'a->'a";
           parse_term "Pr:('a->'a)list"] LEADSTO_thm28)))),53,52,51,50,49,48,47,46,56,55,59,58,61,63,65,67,82,81,80,79,78,77,76,75,74,73,72,71,70,69,84,85;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (REWRITE_RULE [SYM (SPEC_ALL OR_ASSOC_lemma)]
     (ONCE_REWRITE_RULE [OR_COMM_lemma]
        (REWRITE_RULE
           [ASSUME
              (parse_term
                 "(((r':'a->bool) /\\* r) LEADSTO ((q /\\* q') \\/* r''))\n                  (CONS st Pr)");
           ASSUME
             (parse_term
                "(((p:'a->bool) /\\* p') LEADSTO\n            (((p /\\* r) \\/* (p' /\\* r')) \\/* (r' /\\* r)))\n                (CONS st Pr)")]
           (SPECL
              [parse_term "(p:'a->bool) /\\* p'";
              parse_term "((p:'a->bool) /\\* r) \\/* (p' /\\* r')";
              parse_term "(r':'a->bool) /\\* r";
              parse_term "((q:'a->bool) /\\* q') \\/* r''";
              parse_term "st:'a->'a";
              parse_term "Pr:('a->'a)list"] LEADSTO_thm28))))),53,52,51,50,49,48,47,46,56,55,59,58,61,63,65,67,82,81,80,79,78,77,76,75,74,73,72,71,70,69,83;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RES_TAC),53,52,51,50,49,48,47,46,56,55,59,58,61,63,65,67,68;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm0),53,52,51,50,49,48,47,46,56,55,59,58,61,63,65,66;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (REWRITE_RULE
     [ASSUME (parse_term "((p:'a->bool)UNLESS r')(CONS st Pr)");
     ASSUME (parse_term "((p':'a->bool)ENSURES r)(CONS st Pr)")]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "r':'a->bool";
        parse_term "p':'a->bool";
        parse_term "r:'a->bool";
        parse_term "CONS (st:'a->'a) Pr"] ENSURES_thm4))),53,52,51,50,49,48,47,46,56,55,59,58,61,63,64;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH
     (SPECL
        [parse_term "p':'a->bool";
        parse_term "r:'a->bool";
        parse_term "CONS (st:'a->'a) Pr"] ENSURES_cor2))),53,52,51,50,49,48,47,46,56,55,59,58,61,62;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "r':'a->bool";
        parse_term "CONS (st:'a->'a) Pr"] ENSURES_cor2))),53,52,51,50,49,48,47,46,56,55,59,58,60;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm0),53,52,51,50,49,48,47,46,56,55,57;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm2),53,52,51,50,49,48,47,46,54;
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
          (((!) :(('a->'a)->bool)->bool)
           (\(st :'a->'a).
            (((!) :(('a->'a)list->bool)->bool)
             (\(Pr :('a->'a)list).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p' :'a->bool)) (r :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 ((((/\) :bool->bool->bool)
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (r :'a->bool)) (q' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((!) :(('a->bool)->bool)->bool)
                   (\(p :'a->bool).
                    (((!) :(('a->bool)->bool)->bool)
                     (\(q :'a->bool).
                      (((!) :(('a->bool)->bool)->bool)
                       (\(r' :'a->bool).
                        (((!) :(('a->bool)->bool)->bool)
                         (\(r'' :'a->bool).
                          ((((==>) :bool->bool->bool)
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (r' :'a->bool)) (q :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           ((((==>) :bool->bool->bool)
                             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (p :'a->bool)) (r' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            ((((==>) :bool->bool->bool)
                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (q' :'a->bool)) (r'' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q :'a->bool)) (r'' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((!) :(('a->bool)->bool)->bool)
                                 (\(p' :'a->bool).
                                  (((!) :(('a->bool)->bool)->bool)
                                   (\(q' :'a->bool).
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(r'' :'a->bool).
                                      ((((==>) :bool->bool->bool)
                                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                           (p' :'a->bool))
                                          (q' :'a->bool))
                                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                           (st :'a->'a))
                                          (Pr :('a->'a)list))))
                                       ((((==>) :bool->bool->bool)
                                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            (q :'a->bool))
                                           (r'' :'a->bool))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list))))
                                        ((((==>) :bool->bool->bool)
                                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q' :'a->bool))
                                            (r'' :'a->bool))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list))))
                                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (r' :'a->bool))
                                             (p' :'a->bool)))
                                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (q :'a->bool))
                                             (q' :'a->bool)))
                                            (r'' :'a->bool)))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list)))))))))))))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (p :'a->bool)) (r :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (q :'a->bool)) (q' :'a->bool)))
                                  (r'' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))))))
               (((!) :(('a->bool)->bool)->bool)
                (\(p :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(q :'a->bool).
                   (((!) :(('a->bool)->bool)->bool)
                    (\(r :'a->bool).
                     (((!) :(('a->bool)->bool)->bool)
                      (\(r' :'a->bool).
                       ((((==>) :bool->bool->bool)
                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (r :'a->bool)) (q :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (p :'a->bool)) (r :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (q' :'a->bool)) (r' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (q :'a->bool)) (r' :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           ((((==>) :bool->bool->bool)
                             (((!) :(('a->bool)->bool)->bool)
                              (\(p' :'a->bool).
                               (((!) :(('a->bool)->bool)->bool)
                                (\(q' :'a->bool).
                                 (((!) :(('a->bool)->bool)->bool)
                                  (\(r' :'a->bool).
                                   ((((==>) :bool->bool->bool)
                                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        (p' :'a->bool)) (q' :'a->bool))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list))))
                                    ((((==>) :bool->bool->bool)
                                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                         (q :'a->bool)) (r' :'a->bool))
                                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                         (st :'a->'a))
                                        (Pr :('a->'a)list))))
                                     ((((==>) :bool->bool->bool)
                                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                          (q' :'a->bool))
                                         (r' :'a->bool))
                                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                          (st :'a->'a))
                                         (Pr :('a->'a)list))))
                                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                           (r :'a->bool))
                                          (p' :'a->bool)))
                                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                            (q :'a->bool))
                                           (q' :'a->bool)))
                                         (r' :'a->bool)))
                                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                         (st :'a->'a))
                                        (Pr :('a->'a)list)))))))))))))
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (p :'a->bool)) (p' :'a->bool)))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (q :'a->bool)) (q' :'a->bool)))
                               (r' :'a->bool)))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))))))) [87]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),45;
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(q' :'a->bool).
            (((!) :(('a->bool)->bool)->bool)
             (\(r' :'a->bool).
              (((!) :((('a->bool)->bool)->bool)->bool)
               (\(P :('a->bool)->bool).
                (((!) :(('a->'a)->bool)->bool)
                 (\(st :'a->'a).
                  (((!) :(('a->'a)list->bool)->bool)
                   (\(Pr :('a->'a)list).
                    ((((==>) :bool->bool->bool)
                      (((!) :(('a->bool)->bool)->bool)
                       (\(p' :'a->bool).
                        (((!) :(('a->bool)->bool)->bool)
                         (\(q' :'a->bool).
                          (((!) :(('a->bool)->bool)->bool)
                           (\(r' :'a->bool).
                            ((((==>) :bool->bool->bool)
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (p' :'a->bool)) (q' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q :'a->bool)) (r' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q' :'a->bool)) (r' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (r :'a->bool)) (p' :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (q :'a->bool)) (q' :'a->bool)))
                                  (r' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q :'a->bool)) (r' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (q' :'a->bool)) (r' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (p :'a->bool)) (r :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (r :'a->bool)) (q :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((!) :(('a->bool)->bool)->bool)
                            (\(p' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                                 (p' :'a->bool)) (P :('a->bool)->bool)))
                              (((!) :(('a->bool)->bool)->bool)
                               (\(p :'a->bool).
                                (((!) :(('a->bool)->bool)->bool)
                                 (\(q :'a->bool).
                                  (((!) :(('a->bool)->bool)->bool)
                                   (\(r :'a->bool).
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(r' :'a->bool).
                                      ((((==>) :bool->bool->bool)
                                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                           (r :'a->bool))
                                          (q :'a->bool))
                                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                           (st :'a->'a))
                                          (Pr :('a->'a)list))))
                                       ((((==>) :bool->bool->bool)
                                         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            (p :'a->bool))
                                           (r :'a->bool))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list))))
                                        ((((==>) :bool->bool->bool)
                                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q' :'a->bool))
                                            (r' :'a->bool))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list))))
                                         ((((==>) :bool->bool->bool)
                                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q :'a->bool))
                                             (r' :'a->bool))
                                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                          ((((==>) :bool->bool->bool)
                                            (((!) :(('a->bool)->bool)->bool)
                                             (\(p' :'a->bool).
                                             (((!) :(('a->bool)->bool)->bool)
                                             (\(q' :'a->bool).
                                             (((!) :(('a->bool)->bool)->bool)
                                             (\(r' :'a->bool).
                                             ((((==>) :bool->bool->bool)
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (p' :'a->bool))
                                             (q' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                             ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q :'a->bool))
                                             (r' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                             ((((==>) :bool->bool->bool)
                                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q' :'a->bool))
                                             (r' :'a->bool))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list))))
                                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (r :'a->bool))
                                             (p' :'a->bool)))
                                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (q :'a->bool))
                                             (q' :'a->bool)))
                                             (r' :'a->bool)))
                                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list)))))))))))))
                                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (p :'a->bool))
                                             (p' :'a->bool)))
                                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (q :'a->bool))
                                             (q' :'a->bool)))
                                             (r' :'a->bool)))
                                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                             (Pr :('a->'a)list))))))))))))))))))))
                          ((((==>) :bool->bool->bool)
                            (((!) :(('a->bool)->bool)->bool)
                             (\(p' :'a->bool).
                              ((((==>) :bool->bool->bool)
                                ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                                  (p' :'a->bool))
                                 (P :('a->bool)->bool)))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p' :'a->bool)) (q' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list)))))))
                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (p :'a->bool))
                               ((LUB :(('a->bool)->bool)->'a->bool)
                                (P :('a->bool)->bool))))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q' :'a->bool)))
                              (r' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))))))))))))) [88]
    proof
      let r p q q' r' be 'a->bool;
      let P be ('a->bool)->bool;
      let st be 'a->'a;
      let Pr be ('a->'a)list;
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p' :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q' :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (q' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q :'a->bool)) (r' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q' :'a->bool)) (r' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool)) (p' :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (q' :'a->bool)))
                         (r' :'a->bool)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list)))))))))))) [89];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (q :'a->bool)) (r' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [90];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (q' :'a->bool)) (r' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [91];
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [92];
      assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (r :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [93];
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p' :'a->bool).
               ((((==>) :bool->bool->bool)
                 ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                   (p' :'a->bool)) (P :('a->bool)->bool)))
                (((!) :(('a->bool)->bool)->bool)
                 (\(p :'a->bool).
                  (((!) :(('a->bool)->bool)->bool)
                   (\(q :'a->bool).
                    (((!) :(('a->bool)->bool)->bool)
                     (\(r :'a->bool).
                      (((!) :(('a->bool)->bool)->bool)
                       (\(r' :'a->bool).
                        ((((==>) :bool->bool->bool)
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (r :'a->bool)) (q :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (p :'a->bool)) (r :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (q' :'a->bool)) (r' :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           ((((==>) :bool->bool->bool)
                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (q :'a->bool)) (r' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            ((((==>) :bool->bool->bool)
                              (((!) :(('a->bool)->bool)->bool)
                               (\(p' :'a->bool).
                                (((!) :(('a->bool)->bool)->bool)
                                 (\(q' :'a->bool).
                                  (((!) :(('a->bool)->bool)->bool)
                                   (\(r' :'a->bool).
                                    ((((==>) :bool->bool->bool)
                                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                         (p' :'a->bool))
                                        (q' :'a->bool))
                                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                         (st :'a->'a))
                                        (Pr :('a->'a)list))))
                                     ((((==>) :bool->bool->bool)
                                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                          (q :'a->bool))
                                         (r' :'a->bool))
                                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                          (st :'a->'a))
                                         (Pr :('a->'a)list))))
                                      ((((==>) :bool->bool->bool)
                                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                           (q' :'a->bool))
                                          (r' :'a->bool))
                                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                           (st :'a->'a))
                                          (Pr :('a->'a)list))))
                                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                            (r :'a->bool))
                                           (p' :'a->bool)))
                                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (q :'a->bool))
                                            (q' :'a->bool)))
                                          (r' :'a->bool)))
                                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                          (st :'a->'a))
                                         (Pr :('a->'a)list)))))))))))))
                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (p' :'a->bool)))
                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (q :'a->bool)) (q' :'a->bool)))
                                (r' :'a->bool)))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))) [94];
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p' :'a->bool).
               ((((==>) :bool->bool->bool)
                 ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                   (p' :'a->bool)) (P :('a->bool)->bool)))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p' :'a->bool)) (q' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list)))))) [95];
      ((((==>) :bool->bool->bool)
        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (r :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))
       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           ((LUB :(('a->bool)->bool)->'a->bool) (P :('a->bool)->bool))))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (q' :'a->bool))) (r' :'a->bool)))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
         (Pr :('a->'a)list)))) [96]
      proof
        assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (r :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))) [97];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->bool)->bool)->bool)
           (\(p' :'a->bool).
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (p :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list))))
             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (r :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list)))))))
         ((((==>) :bool->bool->bool)
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))))
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              ((LUB :(('a->bool)->bool)->'a->bool)
               (P :('a->bool)->bool))))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))) [98]
        proof
          assume (((!) :(('a->bool)->bool)->bool)
                  (\(p' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (p :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p' :'a->bool)) (r :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list)))))) [99];
          assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))) [100];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(p' :'a->bool).
              ((((==>) :bool->bool->bool)
                ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                  (p' :'a->bool)) (P :('a->bool)->bool)))
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list)))))))
           ((((==>) :bool->bool->bool)
             (((!) :(('a->bool)->bool)->bool)
              (\(p'' :'a->bool).
               ((((==>) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p'' :'a->bool)) (p :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                (((!) :(('a->bool)->bool)->bool)
                 (\(r' :'a->bool).
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (q' :'a->bool)) (r' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (r :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((!) :(('a->bool)->bool)->bool)
                       (\(p' :'a->bool).
                        (((!) :(('a->bool)->bool)->bool)
                         (\(q' :'a->bool).
                          (((!) :(('a->bool)->bool)->bool)
                           (\(r'' :'a->bool).
                            ((((==>) :bool->bool->bool)
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (p' :'a->bool)) (q' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (r :'a->bool)) (r'' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q' :'a->bool)) (r'' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (p :'a->bool)) (p' :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (r :'a->bool)) (q' :'a->bool)))
                                  (r'' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                     (((!) :(('a->bool)->bool)->bool)
                      (\(p :'a->bool).
                       ((((==>) :bool->bool->bool)
                         ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                           (p :'a->bool)) (P :('a->bool)->bool)))
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p'' :'a->bool)) (p :'a->bool)))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (r :'a->bool)) (q' :'a->bool)))
                           (r' :'a->bool)))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))
            ((((==>) :bool->bool->bool)
              (((!) :(('a->bool)->bool)->bool)
               (\(p'' :'a->bool).
                ((((==>) :bool->bool->bool)
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p'' :'a->bool)) (p :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (q' :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q :'a->bool)) (r' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((!) :(('a->bool)->bool)->bool)
                        (\(p' :'a->bool).
                         (((!) :(('a->bool)->bool)->bool)
                          (\(q' :'a->bool).
                           (((!) :(('a->bool)->bool)->bool)
                            (\(r'' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p' :'a->bool)) (q' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q :'a->bool)) (r'' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               ((((==>) :bool->bool->bool)
                                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (q' :'a->bool)) (r'' :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (p :'a->bool)) (p' :'a->bool)))
                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (q :'a->bool)) (q' :'a->bool)))
                                   (r'' :'a->bool)))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                      (((!) :(('a->bool)->bool)->bool)
                       (\(p :'a->bool).
                        ((((==>) :bool->bool->bool)
                          ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                            (p :'a->bool)) (P :('a->bool)->bool)))
                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (p'' :'a->bool)) (p :'a->bool)))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (q :'a->bool)) (q' :'a->bool)))
                            (r' :'a->bool)))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))
             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool))
                 ((LUB :(('a->bool)->bool)->'a->bool)
                  (P :('a->bool)->bool))))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list)))))) [101]
          proof
            assume (((!) :(('a->bool)->bool)->bool)
                    (\(p' :'a->bool).
                     ((((==>) :bool->bool->bool)
                       ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                         (p' :'a->bool)) (P :('a->bool)->bool)))
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (p' :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (q' :'a->bool)))
                         (r' :'a->bool)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list)))))) [102];
            assume (((!) :(('a->bool)->bool)->bool)
                    (\(p'' :'a->bool).
                     ((((==>) :bool->bool->bool)
                       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p'' :'a->bool)) (p :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      (((!) :(('a->bool)->bool)->bool)
                       (\(r' :'a->bool).
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q' :'a->bool)) (r' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (r :'a->bool)) (r' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((!) :(('a->bool)->bool)->bool)
                             (\(p' :'a->bool).
                              (((!) :(('a->bool)->bool)->bool)
                               (\(q' :'a->bool).
                                (((!) :(('a->bool)->bool)->bool)
                                 (\(r'' :'a->bool).
                                  ((((==>) :bool->bool->bool)
                                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       (p' :'a->bool)) (q' :'a->bool))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list))))
                                   ((((==>) :bool->bool->bool)
                                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        (r :'a->bool)) (r'' :'a->bool))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list))))
                                    ((((==>) :bool->bool->bool)
                                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                         (q' :'a->bool))
                                        (r'' :'a->bool))
                                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                         (st :'a->'a))
                                        (Pr :('a->'a)list))))
                                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                          (p :'a->bool))
                                         (p' :'a->bool)))
                                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                           (r :'a->bool))
                                          (q' :'a->bool)))
                                        (r'' :'a->bool)))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list)))))))))))))
                           (((!) :(('a->bool)->bool)->bool)
                            (\(p :'a->bool).
                             ((((==>) :bool->bool->bool)
                               ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                                 (p :'a->bool)) (P :('a->bool)->bool)))
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (p'' :'a->bool)) (p :'a->bool)))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (r :'a->bool)) (q' :'a->bool)))
                                 (r' :'a->bool)))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list)))))))))))))) [103];
            assume (((!) :(('a->bool)->bool)->bool)
                    (\(p'' :'a->bool).
                     ((((==>) :bool->bool->bool)
                       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p'' :'a->bool)) (p :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      (((!) :(('a->bool)->bool)->bool)
                       (\(r' :'a->bool).
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q' :'a->bool)) (r' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (q :'a->bool)) (r' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((!) :(('a->bool)->bool)->bool)
                             (\(p' :'a->bool).
                              (((!) :(('a->bool)->bool)->bool)
                               (\(q' :'a->bool).
                                (((!) :(('a->bool)->bool)->bool)
                                 (\(r'' :'a->bool).
                                  ((((==>) :bool->bool->bool)
                                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       (p' :'a->bool)) (q' :'a->bool))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list))))
                                   ((((==>) :bool->bool->bool)
                                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        (q :'a->bool)) (r'' :'a->bool))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list))))
                                    ((((==>) :bool->bool->bool)
                                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                         (q' :'a->bool))
                                        (r'' :'a->bool))
                                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                         (st :'a->'a))
                                        (Pr :('a->'a)list))))
                                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                          (p :'a->bool))
                                         (p' :'a->bool)))
                                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                           (q :'a->bool))
                                          (q' :'a->bool)))
                                        (r'' :'a->bool)))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list)))))))))))))
                           (((!) :(('a->bool)->bool)->bool)
                            (\(p :'a->bool).
                             ((((==>) :bool->bool->bool)
                               ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                                 (p :'a->bool)) (P :('a->bool)->bool)))
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (p'' :'a->bool)) (p :'a->bool)))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (q :'a->bool)) (q' :'a->bool)))
                                 (r' :'a->bool)))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list)))))))))))))) [104];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (IMP_RES_TAC LEADSTO_thm35_lemma01_8),95,94,93,92,91,90,89,97,100,99,104,103,102;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm35_lemma01_3),95,94,93,92,91,90,89,97,100,99,101;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm2),95,94,93,92,91,90,89,97,98;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm0),95,94,93,92,91,90,89,96;
    (((!) :((('a->bool)->bool)->bool)->bool)
     (\(P :('a->bool)->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(st :'a->'a).
          (((!) :(('a->'a)list->bool)->bool)
           (\(Pr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :(('a->bool)->bool)->bool)
                 (\(p' :'a->bool).
                  ((((==>) :bool->bool->bool)
                    ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                      (p' :'a->bool)) (P :('a->bool)->bool)))
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list)))))))
               (((!) :(('a->bool)->bool)->bool)
                (\(p' :'a->bool).
                 ((((==>) :bool->bool->bool)
                   ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                     (p' :'a->bool)) (P :('a->bool)->bool)))
                  (((!) :(('a->bool)->bool)->bool)
                   (\(p :'a->bool).
                    (((!) :(('a->bool)->bool)->bool)
                     (\(q :'a->bool).
                      (((!) :(('a->bool)->bool)->bool)
                       (\(r :'a->bool).
                        (((!) :(('a->bool)->bool)->bool)
                         (\(r' :'a->bool).
                          ((((==>) :bool->bool->bool)
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (r :'a->bool)) (q :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           ((((==>) :bool->bool->bool)
                             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (p :'a->bool)) (r :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            ((((==>) :bool->bool->bool)
                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (q' :'a->bool)) (r' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q :'a->bool)) (r' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((!) :(('a->bool)->bool)->bool)
                                 (\(p' :'a->bool).
                                  (((!) :(('a->bool)->bool)->bool)
                                   (\(q' :'a->bool).
                                    (((!) :(('a->bool)->bool)->bool)
                                     (\(r' :'a->bool).
                                      ((((==>) :bool->bool->bool)
                                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                           (p' :'a->bool))
                                          (q' :'a->bool))
                                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                           (st :'a->'a))
                                          (Pr :('a->'a)list))))
                                       ((((==>) :bool->bool->bool)
                                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            (q :'a->bool))
                                           (r' :'a->bool))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list))))
                                        ((((==>) :bool->bool->bool)
                                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                             (q' :'a->bool))
                                            (r' :'a->bool))
                                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                             (st :'a->'a))
                                            (Pr :('a->'a)list))))
                                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (r :'a->bool))
                                             (p' :'a->bool)))
                                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                             (q :'a->bool))
                                             (q' :'a->bool)))
                                            (r' :'a->bool)))
                                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                            (st :'a->'a))
                                           (Pr :('a->'a)list)))))))))))))
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (p :'a->bool)) (p' :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (q :'a->bool)) (q' :'a->bool)))
                                  (r' :'a->bool)))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))))))))
             (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r :'a->bool).
                   (((!) :(('a->bool)->bool)->bool)
                    (\(r' :'a->bool).
                     ((((==>) :bool->bool->bool)
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (r :'a->bool)) (q :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (r :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (q' :'a->bool)) (r' :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q :'a->bool)) (r' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((!) :(('a->bool)->bool)->bool)
                            (\(p' :'a->bool).
                             (((!) :(('a->bool)->bool)->bool)
                              (\(q' :'a->bool).
                               (((!) :(('a->bool)->bool)->bool)
                                (\(r' :'a->bool).
                                 ((((==>) :bool->bool->bool)
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (p' :'a->bool)) (q' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       (q :'a->bool)) (r' :'a->bool))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list))))
                                   ((((==>) :bool->bool->bool)
                                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        (q' :'a->bool)) (r' :'a->bool))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list))))
                                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (r :'a->bool)) (p' :'a->bool)))
                                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                          (q :'a->bool))
                                         (q' :'a->bool)))
                                       (r' :'a->bool)))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list)))))))))))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool))
                              ((LUB :(('a->bool)->bool)->'a->bool)
                               (P :('a->bool)->bool))))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (q' :'a->bool)))
                             (r' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))))) [105]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),88;
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(st :'a->'a).
          (((!) :(('a->'a)list->bool)->bool)
           (\(Pr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list))))
             (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r :'a->bool).
                   (((!) :(('a->bool)->bool)->bool)
                    (\(r' :'a->bool).
                     ((((==>) :bool->bool->bool)
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (r :'a->bool)) (q :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p :'a->bool)) (r :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (q' :'a->bool)) (r' :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q :'a->bool)) (r' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((!) :(('a->bool)->bool)->bool)
                            (\(p' :'a->bool).
                             (((!) :(('a->bool)->bool)->bool)
                              (\(q' :'a->bool).
                               (((!) :(('a->bool)->bool)->bool)
                                (\(r' :'a->bool).
                                 ((((==>) :bool->bool->bool)
                                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (p' :'a->bool)) (q' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  ((((==>) :bool->bool->bool)
                                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       (q :'a->bool)) (r' :'a->bool))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list))))
                                   ((((==>) :bool->bool->bool)
                                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                        (q' :'a->bool)) (r' :'a->bool))
                                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                        (st :'a->'a))
                                       (Pr :('a->'a)list))))
                                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                         (r :'a->bool)) (p' :'a->bool)))
                                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                          (q :'a->bool))
                                         (q' :'a->bool)))
                                       (r' :'a->bool)))
                                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                       (st :'a->'a))
                                      (Pr :('a->'a)list)))))))))))))
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (p' :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (q' :'a->bool)))
                             (r' :'a->bool)))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))))) [106]
      by MIZ3_HOL_BRANCHES [] 3 (LEADSTO_INDUCT0_TAC),44,87,105;
    (((!) :(('a->bool)->bool)->bool)
     (\(q' :'a->bool).
      (((!) :(('a->'a)->bool)->bool)
       (\(st :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p' :'a->bool)) (q' :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr :('a->'a)list))))
           (((!) :(('a->bool)->bool)->bool)
            (\(p :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(q :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(r :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r' :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (r :'a->bool)) (q :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p :'a->bool)) (r :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q' :'a->bool)) (r' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (q :'a->bool)) (r' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((!) :(('a->bool)->bool)->bool)
                          (\(p' :'a->bool).
                           (((!) :(('a->bool)->bool)->bool)
                            (\(q' :'a->bool).
                             (((!) :(('a->bool)->bool)->bool)
                              (\(r' :'a->bool).
                               ((((==>) :bool->bool->bool)
                                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (p' :'a->bool)) (q' :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (q :'a->bool)) (r' :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 ((((==>) :bool->bool->bool)
                                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                      (q' :'a->bool)) (r' :'a->bool))
                                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                      (st :'a->'a)) (Pr :('a->'a)list))))
                                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (r :'a->bool)) (p' :'a->bool)))
                                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                        (q :'a->bool)) (q' :'a->bool)))
                                     (r' :'a->bool)))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (p' :'a->bool)))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (q :'a->bool)) (q' :'a->bool)))
                           (r' :'a->bool)))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))) [107]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p':'a->bool"), (parse_term "p':'a->bool"))),106;
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p' :'a->bool)) (q' :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))
         (((!) :(('a->bool)->bool)->bool)
          (\(p :'a->bool).
           (((!) :(('a->bool)->bool)->bool)
            (\(q :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(r :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(r' :'a->bool).
                 ((((==>) :bool->bool->bool)
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (r :'a->bool)) (q :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  ((((==>) :bool->bool->bool)
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (r :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (q' :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q :'a->bool)) (r' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((!) :(('a->bool)->bool)->bool)
                        (\(p' :'a->bool).
                         (((!) :(('a->bool)->bool)->bool)
                          (\(q' :'a->bool).
                           (((!) :(('a->bool)->bool)->bool)
                            (\(r' :'a->bool).
                             ((((==>) :bool->bool->bool)
                               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (p' :'a->bool)) (q' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              ((((==>) :bool->bool->bool)
                                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (q :'a->bool)) (r' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               ((((==>) :bool->bool->bool)
                                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (q' :'a->bool)) (r' :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                     (r :'a->bool)) (p' :'a->bool)))
                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (q :'a->bool)) (q' :'a->bool)))
                                   (r' :'a->bool)))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (p' :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (q' :'a->bool)))
                         (r' :'a->bool)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))) [108]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "q':'a->bool"), (parse_term "q':'a->bool"))),107;
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p' :'a->bool)) (q' :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))
       (((!) :(('a->bool)->bool)->bool)
        (\(p :'a->bool).
         (((!) :(('a->bool)->bool)->bool)
          (\(q :'a->bool).
           (((!) :(('a->bool)->bool)->bool)
            (\(r :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(r' :'a->bool).
               ((((==>) :bool->bool->bool)
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (r :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                ((((==>) :bool->bool->bool)
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (r :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (q' :'a->bool)) (r' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (q :'a->bool)) (r' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((!) :(('a->bool)->bool)->bool)
                      (\(p' :'a->bool).
                       (((!) :(('a->bool)->bool)->bool)
                        (\(q' :'a->bool).
                         (((!) :(('a->bool)->bool)->bool)
                          (\(r' :'a->bool).
                           ((((==>) :bool->bool->bool)
                             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (p' :'a->bool)) (q' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            ((((==>) :bool->bool->bool)
                              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 (q :'a->bool)) (r' :'a->bool))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list))))
                             ((((==>) :bool->bool->bool)
                               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                  (q' :'a->bool)) (r' :'a->bool))
                                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                  (st :'a->'a)) (Pr :('a->'a)list))))
                              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                   (r :'a->bool)) (p' :'a->bool)))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                    (q :'a->bool)) (q' :'a->bool)))
                                 (r' :'a->bool)))
                               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                 (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (p' :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool)))
                       (r' :'a->bool)))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))) [109]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "st:'a->'a"), (parse_term "st:'a->'a"))),108;
    ((((==>) :bool->bool->bool)
      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p' :'a->bool)) (q' :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))
     (((!) :(('a->bool)->bool)->bool)
      (\(p :'a->bool).
       (((!) :(('a->bool)->bool)->bool)
        (\(q :'a->bool).
         (((!) :(('a->bool)->bool)->bool)
          (\(r :'a->bool).
           (((!) :(('a->bool)->bool)->bool)
            (\(r' :'a->bool).
             ((((==>) :bool->bool->bool)
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (r :'a->bool)) (q :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))))
              ((((==>) :bool->bool->bool)
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (r :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               ((((==>) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (q' :'a->bool)) (r' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (q :'a->bool)) (r' :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 ((((==>) :bool->bool->bool)
                   (((!) :(('a->bool)->bool)->bool)
                    (\(p' :'a->bool).
                     (((!) :(('a->bool)->bool)->bool)
                      (\(q' :'a->bool).
                       (((!) :(('a->bool)->bool)->bool)
                        (\(r' :'a->bool).
                         ((((==>) :bool->bool->bool)
                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (p' :'a->bool)) (q' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (q :'a->bool)) (r' :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           ((((==>) :bool->bool->bool)
                             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                (q' :'a->bool)) (r' :'a->bool))
                              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                (st :'a->'a)) (Pr :('a->'a)list))))
                            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (r :'a->bool)) (p' :'a->bool)))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (q :'a->bool)) (q' :'a->bool)))
                               (r' :'a->bool)))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))) [110]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "Pr:('a->'a)list"), (parse_term "Pr:('a->'a)list"))),109;
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(r :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(r' :'a->bool).
            ((((==>) :bool->bool->bool)
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (r :'a->bool)) (q :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list))))
             ((((==>) :bool->bool->bool)
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (r :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))))
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (q' :'a->bool)) (r' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               ((((==>) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (q :'a->bool)) (r' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                ((((==>) :bool->bool->bool)
                  (((!) :(('a->bool)->bool)->bool)
                   (\(p' :'a->bool).
                    (((!) :(('a->bool)->bool)->bool)
                     (\(q' :'a->bool).
                      (((!) :(('a->bool)->bool)->bool)
                       (\(r' :'a->bool).
                        ((((==>) :bool->bool->bool)
                          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (p' :'a->bool)) (q' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         ((((==>) :bool->bool->bool)
                           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              (q :'a->bool)) (r' :'a->bool))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list))))
                          ((((==>) :bool->bool->bool)
                            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                               (q' :'a->bool)) (r' :'a->bool))
                             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                               (st :'a->'a)) (Pr :('a->'a)list))))
                           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (r :'a->bool)) (p' :'a->bool)))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q' :'a->bool)))
                              (r' :'a->bool)))
                            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                              (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (p' :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))) [111]
      by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "((p':'a->bool) LEADSTO q')(CONS st Pr)")),11,110;
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(r' :'a->bool).
          ((((==>) :bool->bool->bool)
            (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (r :'a->bool)) (q :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr :('a->'a)list))))
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))))
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (q' :'a->bool)) (r' :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list))))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (q :'a->bool)) (r' :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))))
              ((((==>) :bool->bool->bool)
                (((!) :(('a->bool)->bool)->bool)
                 (\(p' :'a->bool).
                  (((!) :(('a->bool)->bool)->bool)
                   (\(q' :'a->bool).
                    (((!) :(('a->bool)->bool)->bool)
                     (\(r' :'a->bool).
                      ((((==>) :bool->bool->bool)
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p' :'a->bool)) (q' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (q :'a->bool)) (r' :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q' :'a->bool)) (r' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (r :'a->bool)) (p' :'a->bool)))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (q :'a->bool)) (q' :'a->bool)))
                            (r' :'a->bool)))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list)))))))))))))) [112]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "p:'a->bool"), (parse_term "p:'a->bool"))),11,111;
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r' :'a->bool).
        ((((==>) :bool->bool->bool)
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (r :'a->bool)) (q :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (r :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))))
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (q' :'a->bool)) (r' :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr :('a->'a)list))))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (q :'a->bool)) (r' :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))))
            ((((==>) :bool->bool->bool)
              (((!) :(('a->bool)->bool)->bool)
               (\(p' :'a->bool).
                (((!) :(('a->bool)->bool)->bool)
                 (\(q' :'a->bool).
                  (((!) :(('a->bool)->bool)->bool)
                   (\(r' :'a->bool).
                    ((((==>) :bool->bool->bool)
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p' :'a->bool)) (q' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q :'a->bool)) (r' :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (q' :'a->bool)) (r' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (r :'a->bool)) (p' :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (q :'a->bool)) (q' :'a->bool)))
                          (r' :'a->bool)))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
             (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list)))))))))))) [113]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "q:'a->bool"), (parse_term "q:'a->bool"))),11,112;
    (((!) :(('a->bool)->bool)->bool)
     (\(r' :'a->bool).
      ((((==>) :bool->bool->bool)
        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (r :'a->bool)) (q :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))
       ((((==>) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (r :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list))))
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (q' :'a->bool)) (r' :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (r' :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))))
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(p' :'a->bool).
              (((!) :(('a->bool)->bool)->bool)
               (\(q' :'a->bool).
                (((!) :(('a->bool)->bool)->bool)
                 (\(r' :'a->bool).
                  ((((==>) :bool->bool->bool)
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p' :'a->bool)) (q' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (q :'a->bool)) (r' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q' :'a->bool)) (r' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (r :'a->bool)) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (q' :'a->bool)))
                        (r' :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list)))))))))) [114]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "r:'a->bool"), (parse_term "r:'a->bool"))),11,113;
    ((((==>) :bool->bool->bool)
      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (r :'a->bool)) (q :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))
     ((((==>) :bool->bool->bool)
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (r :'a->bool))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
         (Pr :('a->'a)list))))
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (q' :'a->bool)) (r' :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))
       ((((==>) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (q :'a->bool)) (r' :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list))))
        ((((==>) :bool->bool->bool)
          (((!) :(('a->bool)->bool)->bool)
           (\(p' :'a->bool).
            (((!) :(('a->bool)->bool)->bool)
             (\(q' :'a->bool).
              (((!) :(('a->bool)->bool)->bool)
               (\(r' :'a->bool).
                ((((==>) :bool->bool->bool)
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p' :'a->bool)) (q' :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (q :'a->bool)) (r' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (q' :'a->bool)) (r' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (r :'a->bool)) (p' :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (q' :'a->bool)))
                      (r' :'a->bool)))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (p' :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (q' :'a->bool))) (r' :'a->bool)))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))))))) [115]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "r':'a->bool"), (parse_term "r':'a->bool"))),11,114;
    ((((==>) :bool->bool->bool)
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (r :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (q' :'a->bool)) (r' :'a->bool))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
         (Pr :('a->'a)list))))
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (q :'a->bool)) (r' :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))
       ((((==>) :bool->bool->bool)
         (((!) :(('a->bool)->bool)->bool)
          (\(p' :'a->bool).
           (((!) :(('a->bool)->bool)->bool)
            (\(q' :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(r' :'a->bool).
               ((((==>) :bool->bool->bool)
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (q' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (q :'a->bool)) (r' :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (q' :'a->bool)) (r' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (r :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (p' :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool))) (r' :'a->bool)))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (Pr :('a->'a)list))))))) [116]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "((r:'a->bool) LEADSTO q)(CONS st Pr)")),13,11,115;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (q' :'a->bool)) (r' :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (q :'a->bool)) (r' :'a->bool))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
         (Pr :('a->'a)list))))
      ((((==>) :bool->bool->bool)
        (((!) :(('a->bool)->bool)->bool)
         (\(p' :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(q' :'a->bool).
            (((!) :(('a->bool)->bool)->bool)
             (\(r' :'a->bool).
              ((((==>) :bool->bool->bool)
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p' :'a->bool)) (q' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               ((((==>) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (q :'a->bool)) (r' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (q' :'a->bool)) (r' :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (r :'a->bool)) (p' :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (p' :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (q' :'a->bool))) (r' :'a->bool)))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
         (Pr :('a->'a)list)))))) [117]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) ENSURES r)(CONS st Pr)")),14,13,11,116;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (q :'a->bool)) (r' :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))
     ((((==>) :bool->bool->bool)
       (((!) :(('a->bool)->bool)->bool)
        (\(p' :'a->bool).
         (((!) :(('a->bool)->bool)->bool)
          (\(q' :'a->bool).
           (((!) :(('a->bool)->bool)->bool)
            (\(r' :'a->bool).
             ((((==>) :bool->bool->bool)
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p' :'a->bool)) (q' :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))))
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (q :'a->bool)) (r' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               ((((==>) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (q' :'a->bool)) (r' :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (r :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (p' :'a->bool)))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
           (q' :'a->bool))) (r' :'a->bool)))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))) [118]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "((q':'a->bool) UNLESS r')(CONS st Pr)")),14,13,11,9,117;
    ((((==>) :bool->bool->bool)
      (((!) :(('a->bool)->bool)->bool)
       (\(p' :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(r' :'a->bool).
            ((((==>) :bool->bool->bool)
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list))))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (q :'a->bool)) (r' :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list))))
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (q' :'a->bool)) (r' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (r :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))) (r' :'a->bool)))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr :('a->'a)list)))))))))))))
     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (p' :'a->bool)))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (q' :'a->bool))) (r' :'a->bool)))
      (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
       (Pr :('a->'a)list)))) [119]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "((q:'a->bool) UNLESS r')(CONS st Pr)")),14,13,11,10,9,118;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!(p':'a->bool) q' r'.\n        (p' LEADSTO q')(CONS st Pr) ==>\n        (q UNLESS r')(CONS st Pr) ==>\n        (q' UNLESS r')(CONS st Pr) ==>\n        ((r /\\* p') LEADSTO ((q /\\* q') \\/* r'))(CONS st Pr)")),14,13,12,11,10,9,119;
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(st :'a->'a).
          (((!) :(('a->'a)list->bool)->bool)
           (\(Pr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (r :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list))))
               ((((/\) :bool->bool->bool)
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (r :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                (((!) :(('a->bool)->bool)->bool)
                 (\(p' :'a->bool).
                  (((!) :(('a->bool)->bool)->bool)
                   (\(q' :'a->bool).
                    (((!) :(('a->bool)->bool)->bool)
                     (\(r' :'a->bool).
                      ((((==>) :bool->bool->bool)
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p' :'a->bool)) (q' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (q :'a->bool)) (r' :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q' :'a->bool)) (r' :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (r :'a->bool)) (p' :'a->bool)))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (q :'a->bool)) (q' :'a->bool)))
                            (r' :'a->bool)))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))
             (((!) :(('a->bool)->bool)->bool)
              (\(p' :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q' :'a->bool).
                 (((!) :(('a->bool)->bool)->bool)
                  (\(r :'a->bool).
                   ((((==>) :bool->bool->bool)
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p' :'a->bool)) (q' :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    ((((==>) :bool->bool->bool)
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (q :'a->bool)) (r :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q' :'a->bool)) (r :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (p' :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (q' :'a->bool)))
                         (r :'a->bool)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))))) [120]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),8;
  (((!) :((('a->bool)->bool)->bool)->bool)
   (\(P :('a->bool)->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(r :'a->bool).
            (((!) :(('a->'a)->bool)->bool)
             (\(st :'a->'a).
              (((!) :(('a->'a)list->bool)->bool)
               (\(Pr :('a->'a)list).
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (q' :'a->bool)) (r :'a->bool))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list))))
                 ((((==>) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (q :'a->bool)) (r :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  ((((==>) :bool->bool->bool)
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p' :'a->bool)) (q' :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((!) :(('a->bool)->bool)->bool)
                      (\(p :'a->bool).
                       ((((==>) :bool->bool->bool)
                         ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                           (p :'a->bool)) (P :('a->bool)->bool)))
                        (((!) :(('a->bool)->bool)->bool)
                         (\(p' :'a->bool).
                          (((!) :(('a->bool)->bool)->bool)
                           (\(q' :'a->bool).
                            (((!) :(('a->bool)->bool)->bool)
                             (\(r :'a->bool).
                              ((((==>) :bool->bool->bool)
                                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                   (p' :'a->bool)) (q' :'a->bool))
                                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                   (st :'a->'a)) (Pr :('a->'a)list))))
                               ((((==>) :bool->bool->bool)
                                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    (q :'a->bool)) (r :'a->bool))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))
                                ((((==>) :bool->bool->bool)
                                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                     (q' :'a->bool)) (r :'a->bool))
                                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                     (st :'a->'a)) (Pr :('a->'a)list))))
                                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                      (p :'a->bool)) (p' :'a->bool)))
                                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                       (q :'a->bool)) (q' :'a->bool)))
                                    (r :'a->bool)))
                                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                                    (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))
                    ((((==>) :bool->bool->bool)
                      (((!) :(('a->bool)->bool)->bool)
                       (\(p :'a->bool).
                        ((((==>) :bool->bool->bool)
                          ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                            (p :'a->bool)) (P :('a->bool)->bool)))
                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (p :'a->bool)) (q :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list)))))))
                     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((LUB :(('a->bool)->bool)->'a->bool)
                           (P :('a->bool)->bool))) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (q' :'a->bool)))
                        (r :'a->bool)))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))))))))) [121]
  proof
    let P be ('a->bool)->bool;
    let p' q q' r be 'a->bool;
    let st be 'a->'a;
    let Pr be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q' :'a->bool)) (r :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [122];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (r :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [123];
    assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list))) [124];
    assume (((!) :(('a->bool)->bool)->bool)
            (\(p :'a->bool).
             ((((==>) :bool->bool->bool)
               ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                 (p :'a->bool)) (P :('a->bool)->bool)))
              (((!) :(('a->bool)->bool)->bool)
               (\(p' :'a->bool).
                (((!) :(('a->bool)->bool)->bool)
                 (\(q' :'a->bool).
                  (((!) :(('a->bool)->bool)->bool)
                   (\(r :'a->bool).
                    ((((==>) :bool->bool->bool)
                      (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         (p' :'a->bool)) (q' :'a->bool))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr :('a->'a)list))))
                     ((((==>) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (q :'a->bool)) (r :'a->bool))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))
                      ((((==>) :bool->bool->bool)
                        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (q' :'a->bool)) (r :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (p' :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (q :'a->bool)) (q' :'a->bool)))
                          (r :'a->bool)))
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (st :'a->'a)) (Pr :('a->'a)list))))))))))))))) [125];
    assume (((!) :(('a->bool)->bool)->bool)
            (\(p :'a->bool).
             ((((==>) :bool->bool->bool)
               ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                 (p :'a->bool)) (P :('a->bool)->bool)))
              (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (Pr :('a->'a)list)))))) [126];
    ((((==>) :bool->bool->bool)
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        ((((==>) :bool->bool->bool)
          ((((In) :('a->bool)->(('a->bool)->bool)->bool) (p :'a->bool))
           (P :('a->bool)->bool)))
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (p' :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (q' :'a->bool))) (r :'a->bool)))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))))))
     (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
          ((LUB :(('a->bool)->bool)->'a->bool) (P :('a->bool)->bool)))
         (p' :'a->bool)))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (q' :'a->bool))) (r :'a->bool)))
      (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
       (Pr :('a->'a)list)))) [127]
    proof
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               ((((==>) :bool->bool->bool)
                 ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                   (p :'a->bool)) (P :('a->bool)->bool)))
                (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool))) (r :'a->bool)))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr :('a->'a)list)))))) [128];
      ((((==>) :bool->bool->bool)
        (((!) :(('a->bool)->bool)->bool)
         (\(p :'a->bool).
          ((((==>) :bool->bool->bool)
            ((((In) :('a->bool)->(('a->bool)->bool)->bool)
              (p :'a->bool)) (P :('a->bool)->bool)))
           (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p' :'a->bool)) (p :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (q' :'a->bool))) (r :'a->bool)))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (Pr :('a->'a)list)))))))
       (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
            ((LUB :(('a->bool)->bool)->'a->bool) (P :('a->bool)->bool)))
           (p' :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (q' :'a->bool))) (r :'a->bool)))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
         (Pr :('a->'a)list)))) [129]
      proof
        assume (((!) :(('a->bool)->bool)->bool)
                (\(p :'a->bool).
                 ((((==>) :bool->bool->bool)
                   ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                     (p :'a->bool)) (P :('a->bool)->bool)))
                  (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (p :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))) (r :'a->bool)))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (Pr :('a->'a)list)))))) [130];
        ((((==>) :bool->bool->bool)
          (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               (p' :'a->bool))
              ((LUB :(('a->bool)->bool)->'a->bool)
               (P :('a->bool)->bool))))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool))) (r :'a->bool)))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))
         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
              ((LUB :(('a->bool)->bool)->'a->bool)
               (P :('a->bool)->bool))) (p' :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (q' :'a->bool))) (r :'a->bool)))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))) [131]
        proof
          assume (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool))
                     ((LUB :(('a->bool)->bool)->'a->bool)
                      (P :('a->bool)->bool))))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))) (r :'a->bool)))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))) [132];
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SPECL [parse_term "LUB (P:('a->bool)->bool)"; parse_term "p':'a->bool"]
     AND_COMM_lemma]),126,125,124,123,122,128,130,132,132;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm35_lemma01_8),126,125,124,123,122,128,130,131;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm35_lemma01_10),126,125,124,123,122,128,129;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (IMP_RES_TAC LEADSTO_thm35_lemma01_9),126,125,124,123,122,127;
  (((!) :((('a->bool)->bool)->bool)->bool)
   (\(P :('a->bool)->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)->bool)->bool)
       (\(st :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(('a->bool)->bool)->bool)
               (\(p :'a->bool).
                ((((==>) :bool->bool->bool)
                  ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                    (p :'a->bool)) (P :('a->bool)->bool)))
                 (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list)))))))
             (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               ((((==>) :bool->bool->bool)
                 ((((In) :('a->bool)->(('a->bool)->bool)->bool)
                   (p :'a->bool)) (P :('a->bool)->bool)))
                (((!) :(('a->bool)->bool)->bool)
                 (\(p' :'a->bool).
                  (((!) :(('a->bool)->bool)->bool)
                   (\(q' :'a->bool).
                    (((!) :(('a->bool)->bool)->bool)
                     (\(r :'a->bool).
                      ((((==>) :bool->bool->bool)
                        (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                           (p' :'a->bool)) (q' :'a->bool))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr :('a->'a)list))))
                       ((((==>) :bool->bool->bool)
                         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (q :'a->bool)) (r :'a->bool))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list))))
                        ((((==>) :bool->bool->bool)
                          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                             (q' :'a->bool)) (r :'a->bool))
                           (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                             (st :'a->'a)) (Pr :('a->'a)list))))
                         (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (p :'a->bool)) (p' :'a->bool)))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (q :'a->bool)) (q' :'a->bool)))
                            (r :'a->bool)))
                          (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                            (st :'a->'a)) (Pr :('a->'a)list)))))))))))))))))
           (((!) :(('a->bool)->bool)->bool)
            (\(p' :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(q' :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(r :'a->bool).
                 ((((==>) :bool->bool->bool)
                   (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr :('a->'a)list))))
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (q :'a->bool)) (r :'a->bool))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))
                   ((((==>) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (q' :'a->bool)) (r :'a->bool))
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (Pr :('a->'a)list))))
                    (((((LEADSTO) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((LUB :(('a->bool)->bool)->'a->bool)
                          (P :('a->bool)->bool))) (p' :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool)))
                       (r :'a->bool)))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (Pr :('a->'a)list))))))))))))))))))))) [133]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),121;
qed by MIZ3_HOL_BRANCHES [] 3 (LEADSTO_INDUCT0_TAC),7,120,133;
|miz})));;

(*
  Now prove the completion theorem:

  |- !p q p' q' r st Pr.
      (p LEADSTO q)(CONS st Pr) /\ (p' LEADSTO q')(CONS st Pr) /\
      (q UNLESS r)(CONS st Pr) /\ (q' UNLESS r)(CONS st Pr)
         ==> ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr)
*)
let LEADSTO_thm35 = prove_thm
  ("LEADSTO_thm35",
   (`!(p:'a->bool) q p' q' r st Pr.
     (p LEADSTO q)(CONS st Pr) /\ (p' LEADSTO q')(CONS st Pr) /\
     (q UNLESS r)(CONS st Pr) /\ (q' UNLESS r)(CONS st Pr)
        ==> ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3494:4:LEADSTO_thm35:0", {miz|!(p:'a->bool) q p' q' r st Pr. ((p LEADSTO q) (CONS st Pr) /\
(p' LEADSTO q') (CONS st Pr) /\
(q UNLESS r) (CONS st Pr) /\
(q' UNLESS r) (CONS st Pr)
==> (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr))
proof
  let p q p' q' r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) (CONS st Pr) /\
  (p' LEADSTO q') (CONS st Pr) /\
  (q UNLESS r) (CONS st Pr) /\
  (q' UNLESS r) (CONS st Pr) [hyp];
  (p LEADSTO q) (CONS st Pr) [part] by MESON_TAC, hyp;
  (p' LEADSTO q') (CONS st Pr) [part2] by MESON_TAC, hyp;
  (q UNLESS r) (CONS st Pr) [part3] by MESON_TAC, hyp;
  (q' UNLESS r) (CONS st Pr) [part4] by MESON_TAC, hyp;
qed by IMP_RES_TAC LEADSTO_thm35_lemma01, part, part2, part3, part4;
|miz})));;

(*
       We now prove the theorem valid for proving bounds of progress.
 *)

(*
  We need to define the metric predicates EQmetric and LESSmetric
*)

(*
        EQmetric is the state abstracted predicate expressing that the metric
        function M must have the value m in the state s.
*)
let EQmetric = new_infix_definition
  ("EQmetric", "<=>",
  (`EQmetric (M:'a->num) m = \s. M s = m`), TL_FIX);;

(*
        LESSmetric is the state abstracted predicate expressing that the metric
        function M must have a value less than m in the state s.
*)
let LESSmetric = new_infix_definition
  ("LESSmetric", "<=>",
  (`LESSmetric (M:'a->num) m = \s. M s < m`), TL_FIX);;

(*---------------------------------------------------------------------------*)
(*
  Lemmas
*)
(*---------------------------------------------------------------------------*)

let LEADSTO_thm36_lemma00 = (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:3533:4:LEADSTO_thm36_lemma00:0" {miz|parameter p q be 'a->bool;
parameter M be 'a->num;
parameter st be 'a->'a;
parameter Pr be ('a->'a)list;
(forall m.
     (forall n.
          n < m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr))
     ==> (p /\* (M EQmetric m) LEADSTO q) (CONS st Pr))
==> (forall m. (p /\* (M EQmetric m) LEADSTO q) (CONS st Pr)) by BETA_RULE
  (SPEC
     `\n. (((p:'a->bool) /\* (M EQmetric n)) LEADSTO q)(CONS st Pr)`
     GEN_INDUCT_thm);
|miz});;

let LEADSTO_thm36_lemma01 = TAC_PROOF
  (([],
   (`!(M:'a->num) m. (p /\* (M EQmetric m)) = ((\i. p /\* (M EQmetric i))m)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3537:4:LEADSTO_thm36_lemma01:0", {miz|parameter p be 'a->bool;
forall M m. p /\* (M EQmetric m) = (\i. p /\* (M EQmetric i)) m by (BETA_TAC THEN REWRITE_TAC []);
|miz})));;

let LEADSTO_thm36_lemma02 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q st Pr M m.
       (!n. n < (SUC m) ==> ((p /\* (M EQmetric n)) LEADSTO q)(CONS st Pr)) ==>
             (!n. n < m ==> ((p /\* (M EQmetric n)) LEADSTO q)(CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3543:4:LEADSTO_thm36_lemma02:0", {miz|!(p:'a->bool) q st Pr M m. ((forall n. n < SUC m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr))
==> (forall n. n < m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr)))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  let M be 'a->num;
  let m be num;
  assume forall n. n < SUC m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr) [hyp];
  let n be num;
  assume n < m [hyp2];
qed by STRIP_ASSUME_TAC
  (MP
     (SPEC `n:num`
        (ASSUME
           `!n. n < (SUC m) ==>
           (((p:'a->bool) /\* (M EQmetric n)) LEADSTO q)(CONS st Pr)`))
     (MP (SPECL [`n:num`; `m:num`] LESS_SUC)
        (ASSUME `n < m`))), hyp, hyp2;
|miz})));;

let LEADSTO_thm36_lemma03 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q st Pr M m.
      (!n. n < m ==> ((p /\* (M EQmetric n)) LEADSTO q) (CONS st Pr)) ==>
         (( \</*  (\i. p /\* (M EQmetric i))m) LEADSTO q) (CONS st Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3554:4:LEADSTO_thm36_lemma03:0", {miz|!(p:'a->bool) q st Pr M m. ((forall n. n < m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr))
==> (\</* (\i. p /\* (M EQmetric i)) m LEADSTO q) (CONS st Pr))
proof
  let p be 'a->bool;
  let q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  let M be 'a->num;
  (forall n. n < 0 ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr))
  ==> (\</* (\i. p /\* (M EQmetric i)) 0 LEADSTO q) (CONS st Pr) [base] by REWRITE_TAC [OR_LT_N_def; LEADSTO_cor12; LEADSTO_cor11; NOT_LESS_0];
  now [step]
    let m be num;
    assume (forall n. n < m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr))
    ==> (\</* (\i. p /\* (M EQmetric i)) m LEADSTO q) (CONS st Pr) [hyp];
    thus (forall n. n < SUC m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr))
    ==> (\</* (\i. p /\* (M EQmetric i)) (SUC m) LEADSTO q) (CONS st Pr)
    proof
      assume forall n. n < SUC m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr) [hyp2];
      forall n. n < m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (UNDISCH_ALL (SPEC_ALL LEADSTO_thm36_lemma02)), hyp2;
      (\</* (\i. p /\* (M EQmetric i)) m LEADSTO q) (CONS st Pr) [fact2] by MATCH_MP_TAC, hyp, fact;
      (p /\* (M EQmetric m) LEADSTO q) (CONS st Pr) [fact3] by MATCH_ACCEPT_TAC (REWRITE_RULE [LESS_SUC_REFL]
           (SPEC `m:num`
              (ASSUME
                 `!n. n < (SUC m) ==> ((p /\* (M EQmetric n)) LEADSTO q)
                               (CONS (st:'a->'a) Pr)`))), hyp2;
      (\</* (\i. p /\* (M EQmetric i)) m \/* p /\* (M EQmetric m) LEADSTO q)
      (CONS st Pr) [sufficient] by STRIP_ASSUME_TAC
        (MP
           (SPECL
              [` \</* (\i. (p:'a->bool) /\* (M EQmetric i))m`;
              `(p:'a->bool) /\* (M EQmetric m)`;
              `q:'a->bool`;
              `CONS (st:'a->'a) Pr`] LEADSTO_thm4)
           (CONJ
              (ASSUME
                 `(( \</* (\i. p /\* (M EQmetric i))m) LEADSTO q)
                          (CONS (st:'a->'a) Pr)`)
              (ASSUME
                 `((p /\* (M EQmetric m)) LEADSTO q)(CONS (st:'a->'a) Pr)`))), hyp, hyp2, fact, fact2, fact3;
    qed by REWRITE_TAC [OR_LT_N_def], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz})));;

let LEADSTO_thm36_lemma04 = TAC_PROOF
  (([],
   (`!M:'a->num. (!m s. (M LESSmetric m)s = ( \</*  (\i. M EQmetric i) m) s)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3586:4:LEADSTO_thm36_lemma04:0", {miz|!(M:'a->num) m s. ((M LESSmetric m) s <=> \</* (\i. M EQmetric i) m s)
proof
  let M be 'a->num;
  forall s. (M LESSmetric 0) s <=> \</* (\i. M EQmetric i) 0 s [base] by REWRITE_TAC [LESSmetric; EQmetric; OR_LT_N_def; FALSE_def; NOT_LESS_0];
  now [step]
    let m be num;
    assume forall s. (M LESSmetric m) s <=> \</* (\i. M EQmetric i) m s [hyp];
    thus forall s. (M LESSmetric SUC m) s <=> \</* (\i. M EQmetric i) (SUC m) s
    proof
      let s be 'a;
      (M s = m) \/ M s < m
      ==> \</* (\i. M EQmetric i) m s \/ (M EQmetric m) s [forward]
      proof
        now [first]
          assume M s = m [hyp2];
          thus \</* (\i. M EQmetric i) m s \/ (M EQmetric m) s
          proof
            (M EQmetric m) s [sufficient2] by REWRITE_TAC [EQmetric], hyp2;
          qed by DISJ2_TAC, hyp, hyp2, sufficient2;
        end;
        now [second]
          assume M s < m [hyp3];
          thus \</* (\i. M EQmetric i) m s \/ (M EQmetric m) s
          proof
            \</* (\i. M EQmetric i) m s [sufficient3] by ASM_REWRITE_TAC
              [SYM
                 (SPEC_ALL
                    (BETA_RULE
                       (REWRITE_RULE [LESSmetric]
                          (ASSUME
                             `!s:'a. (M LESSmetric m)s =  \</* (\i. M EQmetric i)m s`))))], hyp3;
          qed by DISJ1_TAC, hyp, hyp3, sufficient3;
        end;
      qed by STRIP_TAC, hyp, first, second;
      \</* (\i. M EQmetric i) m s \/ (M EQmetric m) s
      ==> (M s = m) \/ M s < m [backward]
      proof
        now [first2]
          assume \</* (\i. M EQmetric i) m s [hyp4];
          thus (M s = m) \/ M s < m
          proof
            M s < m [sufficient4] by ASM_REWRITE_TAC
              [SPEC_ALL
                 (BETA_RULE
                    (REWRITE_RULE [LESSmetric]
                       (ASSUME
                          `!s:'a. (M LESSmetric m)s =  \</* (\i. M EQmetric i)m s`)))], hyp4;
          qed by DISJ2_TAC, hyp, hyp4, sufficient4;
        end;
        now [second2]
          assume (M EQmetric m) s [hyp5];
          thus (M s = m) \/ M s < m by (DISJ1_TAC THEN STRIP_ASSUME_TAC
            (BETA_RULE
               (REWRITE_RULE [EQmetric] (ASSUME `(M EQmetric m)(s:'a)`)))), hyp, hyp5;
        end;
      qed by STRIP_TAC, hyp, first2, second2;
      (M s = m) \/ M s < m <=>
      \</* (\i. M EQmetric i) m s \/ (M EQmetric m) s [sufficient] by EQ_TAC, forward, backward;
    qed by REWRITE_TAC [OR_LT_N_def; OR_def; LESSmetric; LESS_THM], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz})));;

let LEADSTO_thm36_lemma05 = TAC_PROOF
  (([],
   (`!(M:'a->num) m. (M LESSmetric m) = ( \</*  (\i. M EQmetric i) m)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3624:4:LEADSTO_thm36_lemma05:0", {miz|!(M:'a->num) m. (M LESSmetric m = \</* (\i. M EQmetric i) m)
proof
  forall (M :'a->num) m.
      (\s. \</* (\i s. (M :'a->num) s = i) m s) =
      \</* (\i s. (M :'a->num) s = i) m [sufficient] by REWRITE_TAC [ETA_AX];
qed by REWRITE_TAC
  [LESSmetric;
  EQmetric;
  BETA_RULE
    (REWRITE_RULE [LESSmetric; EQmetric]
       (MK_ABS
          (SPECL [`M:'a->num`; `m:num`]
             LEADSTO_thm36_lemma04)))], sufficient;
|miz})));;

let LEADSTO_thm36_lemma06 = TAC_PROOF
  (([],
  (`!(p:'a->bool) M q Pr.
   (!m. ((p /\* (M EQmetric m)) LEADSTO ((p /\* (M LESSmetric m)) \/* q))Pr)
      ==> (!m. ((p /\* (M EQmetric m)) LEADSTO
               ((p /\* ( \</* (\i. M EQmetric i)m)) \/* q))Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3632:4:LEADSTO_thm36_lemma06:0", {miz|!(p:'a->bool) M q Pr. ((forall m.
     (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q) Pr)
==> (forall m.
         (p /\* (M EQmetric m) LEADSTO
          p /\* \</* (\i. M EQmetric i) m \/* q)
         Pr)) by REWRITE_TAC [LEADSTO_thm36_lemma05];
|miz})));;

let LEADSTO_thm36_lemma07 = TAC_PROOF
  (([],
   (`!(p:'a->bool) M m.
      ( \</* (\i. p /\* (M EQmetric i))m) = (p /\* ( \</* (\i. M EQmetric i)m))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3640:4:LEADSTO_thm36_lemma07:0", {miz|!(p:'a->bool) M m. (\</* (\i. p /\* (M EQmetric i)) m = p /\* \</* (\i. M EQmetric i) m)
proof
  let p be 'a->bool;
  let M be 'a->num;
  \</* (\i. p /\* (M EQmetric i)) 0 = p /\* \</* (\i. M EQmetric i) 0 [base] by REWRITE_TAC [OR_LT_N_def; AND_False_lemma];
  now [step]
    let m be num;
    assume \</* (\i. p /\* (M EQmetric i)) m = p /\* \</* (\i. M EQmetric i) m [hyp];
    thus \</* (\i. p /\* (M EQmetric i)) (SUC m) =
    p /\* \</* (\i. M EQmetric i) (SUC m)
    proof
      \</* (\i. p /\* (M EQmetric i)) m \/* p /\* (M EQmetric m) =
      p /\* (\</* (\i. M EQmetric i) m \/* (M EQmetric m)) [sufficient] by ASM_REWRITE_TAC [SYM (SPEC_ALL AND_OR_DISTR_lemma)], hyp;
    qed by REWRITE_TAC [OR_LT_N_def], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz})));;

let LEADSTO_thm36_lemma08 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q st Pr M.
       (!m. ((p /\* (M EQmetric m)) LEADSTO
           ((p /\* (M LESSmetric m)) \/* q)) (CONS st Pr)) ==>
       (!m. (!n. n < m ==> ((p /\* (M EQmetric n)) LEADSTO q)(CONS st Pr)) ==>
                   ((p /\* (M EQmetric m)) LEADSTO q) (CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3653:4:LEADSTO_thm36_lemma08:0", {miz|!(p:'a->bool) q st Pr M. ((forall m.
     (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q)
     (CONS st Pr))
==> (forall m.
         (forall n.
              n < m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr))
         ==> (p /\* (M EQmetric m) LEADSTO q) (CONS st Pr)))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  let M be 'a->num;
  assume forall m.
      (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q)
      (CONS st Pr) [hyp];
  let m be num;
  assume forall n. n < m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr) [hyp2];
  (p /\* \</* (\i. M EQmetric i) m LEADSTO q) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm36_lemma07]
       (MP (SPEC_ALL LEADSTO_thm36_lemma03)
          (ASSUME
             `!n. n < m ==> ((p /\* (M EQmetric n)) LEADSTO q)
                     (CONS (st:'a->'a) Pr)`))), hyp2;
  (p /\* (M EQmetric m) LEADSTO q \/* p /\* \</* (\i. M EQmetric i) m)
  (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [OR_COMM_lemma]
       (SPEC_ALL
          (UNDISCH
             (SPECL
                [`p:'a->bool`;
                `M:'a->num`;
                `q:'a->bool`;
                `CONS (st:'a->'a) Pr`] LEADSTO_thm36_lemma06)))), hyp;
qed by STRIP_ASSUME_TAC
  (REWRITE_RULE [OR_OR_lemma]
     (MP
        (SPECL
           [`(p:'a->bool) /\* (M EQmetric m)`;
           `q:'a->bool`;
           `(p:'a->bool) /\* ( \</* (\i. M EQmetric i)m)`;
           `q:'a->bool`;
           `st:'a->'a`;
           `Pr:('a->'a)list`] LEADSTO_thm28)
        (CONJ
           (ASSUME
              `(((p:'a->bool) /\* (M EQmetric m)) LEADSTO
                      (q \/* (p /\* ( \</* (\i. M EQmetric i)m)))) (CONS st Pr)`)
           (ASSUME
              `((p /\* ( \</* (\i. M EQmetric i)m)) LEADSTO q)
                        (CONS (st:'a->'a) Pr)`)))), hyp, hyp2, fact, fact2;
|miz})));;

let LEADSTO_thm36_lemma09 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q st Pr M.
       (!m. ((p /\* (M EQmetric m)) LEADSTO
            ((p /\* (M LESSmetric m)) \/* q)) (CONS st Pr)) ==>
                (!m. ((p /\* (M EQmetric m)) LEADSTO q) (CONS st Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3678:4:LEADSTO_thm36_lemma09:0", {miz|!(p:'a->bool) q st Pr M. ((forall m.
     (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q)
     (CONS st Pr))
==> (forall m. (p /\* (M EQmetric m) LEADSTO q) (CONS st Pr)))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  let M be 'a->num;
  assume forall m.
      (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q)
      (CONS st Pr) [hyp];
  let m be num;
  forall m.
      (forall n. n < m ==> (p /\* (M EQmetric n) LEADSTO q) (CONS st Pr))
      ==> (p /\* (M EQmetric m) LEADSTO q) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC (UNDISCH (SPEC_ALL LEADSTO_thm36_lemma08)), hyp;
qed by STRIP_ASSUME_TAC
  (SPEC `m:num` (UNDISCH_ALL LEADSTO_thm36_lemma00)), hyp, fact;
|miz})));;

let LEADSTO_thm36_lemma10s = TAC_PROOF
  (([],
   (`!(p:'a->bool) M s.
     (p /\* ((?*) (\n. M EQmetric n)))s = ((?*) (\i. p /\* (M EQmetric i)))s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3688:4:LEADSTO_thm36_lemma10s:0", {miz|!(p:'a->bool) M s. ((p /\* (?*n. M EQmetric n)) s <=> (?*i. p /\* (M EQmetric i)) s)
proof
  let p be 'a->bool;
  let M be 'a->num;
  let s be 'a;
  p s /\ (exists x. M s = x) ==> (exists x. p s /\ (M s = x)) [forward]
  proof
    assume p s /\ (exists x. M s = x) [given];
    p s [given_fact] by MESON_TAC, given;
    consider x such that M s = x [given_fact2] by MESON_TAC, given;
  qed by (EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC []), given_fact, given_fact2;
  (exists x. p s /\ (M s = x)) ==> p s /\ (exists x. M s = x) [backward]
  proof
    now [sufficient2]
      let x be num;
      assume p s [hyp];
      assume M s = x [hyp2];
      thus p s /\ (exists x. M s = x)
      proof
        exists x'. x = x' [sufficient3]
        proof
          take x;
        qed by ASM_REWRITE_TAC [];
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
    end;
  qed by STRIP_TAC, sufficient2;
  p s /\ (exists x. M s = x) <=> (exists x. p s /\ (M s = x)) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [AND_def; EXISTS_def; EQmetric], sufficient;
|miz})));;

(*
   |- !p M. p /\* ( ?* ) ((EQmetric) M) = (?*i. p /\* (M EQmetric i))
*)
let LEADSTO_thm36_lemma10 =
  (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:3710:4:LEADSTO_thm36_lemma10:0" {miz|!(p:'a->bool) M. (p /\* (?*n. M EQmetric n) = (?*i. p /\* (M EQmetric i))) by GENL [`p:'a->bool`; `M:'a->num`]
  (ONCE_REWRITE_RULE [ETA_AX]
     (MK_ABS
        (SPECL [`p:'a->bool`; `M:'a->num`]
           LEADSTO_thm36_lemma10s)));
|miz});;

let LEADSTO_thm36_lemma11s = TAC_PROOF
  (([],
   (`!(M:'a->num) s. ((?*)  (\n. M EQmetric n))s = True s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3714:4:LEADSTO_thm36_lemma11s:0", {miz|!(M:'a->num) s. ((?*n. M EQmetric n) s <=> True s)
proof
  forall (M :'a->num) s. exists x. (M :'a->num) s = x [sufficient]
  proof
    let M be 'a->num;
    let s be 'a;
    take M s;
  qed by REFL_TAC;
qed by REWRITE_TAC [EXISTS_def; EQmetric; TRUE_def], sufficient;
|miz})));;

(*
   |- !M. ( ?* ) ((EQmetric) M) = True
*)
let LEADSTO_thm36_lemma11 =
  (Miz3_inline.theorem "@binding:Unity/mk_leadsto.ml:3726:4:LEADSTO_thm36_lemma11:0" {miz|!(M:'a->num). ((?*n. M EQmetric n) = True) by GENL [`M:'a->num`]
  (ONCE_REWRITE_RULE [ETA_AX]
     (MK_ABS (SPECL [`M:'a->num`] LEADSTO_thm36_lemma11s)));
|miz});;

let LEADSTO_thm36_lemma12 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q st Pr M.
      (!m. ((p /\* (M EQmetric m)) LEADSTO
           ((p /\* (M LESSmetric m)) \/* q))(CONS st Pr))
             ==> ((p /\* ((?*)  (\n. M EQmetric n))) LEADSTO q)(CONS st Pr)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3730:4:LEADSTO_thm36_lemma12:0", {miz|!(p:'a->bool) q st Pr M. ((forall m.
     (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q)
     (CONS st Pr))
==> (p /\* (?*n. M EQmetric n) LEADSTO q) (CONS st Pr))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  let M be 'a->num;
  assume forall m.
      (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q)
      (CONS st Pr) [hyp];
  now [sufficient]
    assume ((?*i. p /\* (M EQmetric i)) LEADSTO q) (CONS st Pr) [hyp3];
    thus (p /\* (?*n. M EQmetric n) LEADSTO q) (CONS st Pr) by ASM_REWRITE_TAC [LEADSTO_thm36_lemma10], hyp3;
  end;
qed by then_
  (ASSUME_TAC
     (ONCE_REWRITE_RULE [LEADSTO_thm36_lemma01]
        (MP (SPEC_ALL LEADSTO_thm36_lemma09)
           (ASSUME
              `!m. ((p /\* (M EQmetric m)) LEADSTO
             ((p /\* (M LESSmetric m)) \/* q)) (CONS (st:'a->'a) Pr)`))))
  (IMP_RES_TAC
     (SPECL [`\i:num. (p:'a->bool) /\* (M EQmetric i)`]
        LEADSTO_thm3c)), hyp, sufficient;
|miz})));;

let LEADSTO_thm36 = prove_thm
  ("LEADSTO_thm36",
   (`!(p:'a->bool) q st Pr M.
      (!m. ((p /\* (M EQmetric m)) LEADSTO ((p /\* (M LESSmetric m)) \/* q))
                                           (CONS st Pr))
             ==> (p LEADSTO q)(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3745:4:LEADSTO_thm36:0", {miz|!(p:'a->bool) q st Pr M. ((forall m.
     (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q)
     (CONS st Pr))
==> (p LEADSTO q) (CONS st Pr))
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  let M be 'a->num;
  assume forall m.
      (p /\* (M EQmetric m) LEADSTO p /\* (M LESSmetric m) \/* q)
      (CONS st Pr) [hyp];
  (p /\* (?*n. M EQmetric n) LEADSTO q) (CONS st Pr) [fact] by (IMP_RES_TAC LEADSTO_thm36_lemma12 THEN FIRST_ASSUM ACCEPT_TAC), hyp;
qed by ACCEPT_TAC
  (REWRITE_RULE [LEADSTO_thm36_lemma11; AND_True_lemma]
     (ASSUME
        `(((p:'a->bool) /\* ((?*) (\n. M EQmetric n))) LEADSTO q)(CONS st Pr)`)), hyp, fact;
|miz})));;

(*
  We prove a new induction theorem:
*)
let LEADSTO_thm37_lemma00 = TAC_PROOF
  (([],
   (`((!p:'a->bool. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q)) =
    (!p'. p' In P ==> (p' LEADSTO q)Pr /\ X p' q)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3760:4:LEADSTO_thm37_lemma00:0", {miz|parameter P be ('a->bool)->bool;
parameter Pr be ('a->'a)list;
parameter X be ('a->bool)->('a->bool)->bool;
parameter q be 'a->bool;
(forall p. p In P ==> (p LEADSTO q) Pr) /\ (forall p. p In P ==> X p q) <=>
(forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
proof
  (forall p. p In P ==> (p LEADSTO q) Pr) /\ (forall p. p In P ==> X p q)
  ==> (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q) [forward]
  proof
    now [first]
      let p' be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp];
      assume forall p. p In P ==> X p q [hyp2];
      assume p' In P [hyp3];
      thus (p' LEADSTO q) Pr by RES_TAC, hyp, hyp2, hyp3;
    end;
    now [second]
      let p' be 'a->bool;
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp4];
      assume forall p. p In P ==> X p q [hyp5];
      assume p' In P [hyp6];
      thus X p' q by RES_TAC, hyp4, hyp5, hyp6;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
  ==> (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q) [backward]
  proof
    now [first2]
      let p be 'a->bool;
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q [hyp7];
      assume p In P [hyp8];
      thus (p LEADSTO q) Pr by RES_TAC, hyp7, hyp8;
    end;
    now [second2]
      let p be 'a->bool;
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q [hyp9];
      assume p In P [hyp10];
      thus X p q by RES_TAC, hyp9, hyp10;
    end;
  qed by REPEAT STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm37_lemma01 = TAC_PROOF
  (([],
   (`(!p':'a->bool. p' In P ==> (p' LEADSTO q)Pr /\ X p' q) =
    ((!p'. p' In P ==> (p' LEADSTO q)Pr) /\ (!p'. p' In P ==> X p' q))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3768:4:LEADSTO_thm37_lemma01:0", {miz|parameter Pr be ('a->'a)list;
parameter P be ('a->bool)->bool;
parameter X be ('a->bool)->('a->bool)->bool;
parameter q be 'a->bool;
(forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q) <=>
(forall p'. p' In P ==> (p' LEADSTO q) Pr) /\
(forall p'. p' In P ==> X p' q)
proof
  (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
  ==> (forall p'. p' In P ==> (p' LEADSTO q) Pr) /\
      (forall p'. p' In P ==> X p' q) [forward]
  proof
    now [first]
      let p' be 'a->bool;
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q [hyp];
      assume p' In P [hyp2];
      thus (p' LEADSTO q) Pr by RES_TAC, hyp, hyp2;
    end;
    now [second]
      let p' be 'a->bool;
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q [hyp3];
      assume p' In P [hyp4];
      thus X p' q by RES_TAC, hyp3, hyp4;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (forall p'. p' In P ==> (p' LEADSTO q) Pr) /\
  (forall p'. p' In P ==> X p' q)
  ==> (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q) [backward]
  proof
    now [first2]
      let p' be 'a->bool;
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr [hyp5];
      assume forall p'. p' In P ==> X p' q [hyp6];
      assume p' In P [hyp7];
      thus (p' LEADSTO q) Pr by RES_TAC, hyp5, hyp6, hyp7;
    end;
    now [second2]
      let p' be 'a->bool;
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr [hyp8];
      assume forall p'. p' In P ==> X p' q [hyp9];
      assume p' In P [hyp10];
      thus X p' q by RES_TAC, hyp8, hyp9, hyp10;
    end;
  qed by REPEAT STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm37_lemma02 = TAC_PROOF
  (([],
   (`!(X:('a->bool)->('a->bool)->bool) Pr.
       (!p q.
         ((p ENSURES q)Pr ==> (p LEADSTO q)Pr /\ X p q) /\
         (!r.
           (p LEADSTO r)Pr /\ X p r /\ (r LEADSTO q)Pr /\ X r q ==>
           (p LEADSTO q)Pr /\ X p q) /\
         (!P.
           (p = LUB P) /\ (!p'. p' In P ==> (p' LEADSTO q)Pr /\ X p' q) ==>
           (p LEADSTO q)Pr /\ X p q))
      =
        (!p q.
        ((p ENSURES q)Pr ==> X p q) /\
        (!r.
          (p LEADSTO r)Pr /\ X p r /\ (r LEADSTO q)Pr /\ X r q ==> X p q) /\
        (!P.
          (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q) ==>
          X(LUB P)q))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3776:4:LEADSTO_thm37_lemma02:0", {miz|!(X:('a->bool)->('a->bool)->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q) /\
     (forall r.
          (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
          ==> (p LEADSTO q) Pr /\ X p q) /\
     (forall P.
          (p = LUB P) /\
          (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
          ==> (p LEADSTO q) Pr /\ X p q)) <=>
(forall p q.
     ((p ENSURES q) Pr ==> X p q) /\
     (forall r.
          (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
          ==> X p q) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q)
          ==> X (LUB P) q)))
proof
  let X be ('a->bool)->('a->bool)->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q) /\
       (forall r.
            (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
            ==> (p LEADSTO q) Pr /\ X p q) /\
       (forall P.
            (p = LUB P) /\
            (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
            ==> (p LEADSTO q) Pr /\ X p q))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q) /\
           (forall r.
                (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
                ==> X p q) /\
           (forall P.
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> X p q)
                ==> X (LUB P) q)) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> (p LEADSTO q) Pr /\ X p q) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
               ==> (p LEADSTO q) Pr /\ X p q) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus X p q by RES_TAC, hyp, hyp2;
    end;
    now [branch2]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> (p LEADSTO q) Pr /\ X p q) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
               ==> (p LEADSTO q) Pr /\ X p q) [hyp3];
      assume (p LEADSTO r) Pr [hyp4];
      assume X p r [hyp5];
      assume (r LEADSTO q) Pr [hyp6];
      assume X r q [hyp7];
      thus X p q by RES_TAC, hyp3, hyp4, hyp5, hyp6, hyp7;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> (p LEADSTO q) Pr /\ X p q) /\
          (forall P.
               (p = LUB P) /\
               (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
               ==> (p LEADSTO q) Pr /\ X p q) [hyp8];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp9];
      assume forall p. p In P ==> X p q [hyp10];
      thus X (LUB P) q
      proof
        forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm37_lemma00]
             (CONJ (ASSUME `!p:'a->bool. p In P ==> (p LEADSTO q)Pr`)
                (ASSUME
                   `!p. p In P ==> (X:('a->bool)->('a->bool)->bool) p q`))), hyp10, hyp9;
        forall p. (p = LUB P) ==> (p LEADSTO q) Pr [fact2] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp8, hyp9, hyp10, fact;
        forall p. (p = LUB P) ==> X p q [fact3] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp8, hyp9, hyp10, fact;
      qed by ACCEPT_TAC
        (REWRITE_RULE []
           (SPEC `LUB (P:('a->bool)->bool)`
              (ASSUME
                 `!p. (p = LUB P) ==> (X:('a->bool)->('a->bool)->bool) p q`))), hyp8, hyp9, hyp10, fact, fact2, fact3;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q) /\
       (forall r.
            (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
            ==> X p q) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q)
            ==> X (LUB P) q))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> (p LEADSTO q) Pr /\ X p q) /\
           (forall r.
                (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
                ==> (p LEADSTO q) Pr /\ X p q) /\
           (forall P.
                (p = LUB P) /\
                (forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q)
                ==> (p LEADSTO q) Pr /\ X p q)) [backward]
  proof
    now [branch4]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> X p q) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp11];
      assume (p ENSURES q) Pr [hyp12];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm0, hyp11, hyp12;
    end;
    now [branch5]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> X p q) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp13];
      assume (p ENSURES q) Pr [hyp14];
      thus X p q by RES_TAC, hyp13, hyp14;
    end;
    now [branch6]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> X p q) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp15];
      assume (p LEADSTO r) Pr [hyp16];
      assume X p r [hyp17];
      assume (r LEADSTO q) Pr [hyp18];
      assume X r q [hyp19];
      thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm1, hyp15, hyp16, hyp17, hyp18, hyp19;
    end;
    now [branch7]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> X p q) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp20];
      assume (p LEADSTO r) Pr [hyp21];
      assume X p r [hyp22];
      assume (r LEADSTO q) Pr [hyp23];
      assume X r q [hyp24];
      thus X p q
      proof
        now [sufficient]
          assume forall q'. (q LEADSTO q') Pr ==> (r LEADSTO q') Pr [hyp25];
          assume (p LEADSTO q) Pr [hyp26];
          assume forall p'. (p' LEADSTO p) Pr ==> (p' LEADSTO r) Pr [hyp27];
          thus X p q by RES_TAC, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26, hyp27;
        end;
      qed by IMP_RES_TAC LEADSTO_thm1, hyp20, hyp21, hyp22, hyp23, hyp24, sufficient;
    end;
    now [branch8]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> X p q) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp28];
      assume p = LUB P [hyp29];
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q [hyp30];
      thus (p LEADSTO q) Pr
      proof
        now [sufficient2]
          assume forall p'. p' In P ==> (p' LEADSTO q) Pr [hyp31];
          assume forall p'. p' In P ==> X p' q [hyp32];
          thus (p LEADSTO q) Pr by IMP_RES_TAC LEADSTO_thm3, hyp28, hyp29, hyp30, hyp31, hyp32;
        end;
      qed by IMP_RES_TAC LEADSTO_thm37_lemma01, hyp28, hyp29, hyp30, sufficient2;
    end;
    now [branch9]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r.
               (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
               ==> X p q) /\
          (forall P.
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp33];
      assume p = LUB P [hyp34];
      assume forall p'. p' In P ==> (p' LEADSTO q) Pr /\ X p' q [hyp35];
      thus X p q
      proof
        now [sufficient3]
          assume forall p'. p' In P ==> (p' LEADSTO q) Pr [hyp36];
          assume forall p'. p' In P ==> X p' q [hyp37];
          thus X p q
          proof
            X (LUB P) q [fact4] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp33, hyp34, hyp35, hyp36, hyp37;
          qed by ASM_REWRITE_TAC [], hyp33, hyp34, hyp35, hyp36, hyp37, fact4;
        end;
      qed by IMP_RES_TAC LEADSTO_thm37_lemma01, hyp33, hyp34, hyp35, sufficient3;
    end;
  qed by REPEAT STRIP_TAC, branch4, branch5, branch6, branch7, branch8, branch9;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm37 = prove_thm
  ("LEADSTO_thm37",
   (`!X p q Pr.
      (!(p:'a->bool) q.
        ((p ENSURES q)Pr ==> X p q) /\
        (!r. (p LEADSTO r)Pr /\ X p r /\ (r LEADSTO q)Pr /\ X r q
                         ==> X p q) /\
        (!P. (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q)
                         ==> X (LUB P) q))
     ==> ((p LEADSTO q)Pr ==> X p q)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3827:4:LEADSTO_thm37:0", {miz|!(X:('a->bool)->('a->bool)->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q) /\
     (forall r.
          (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
          ==> X p q) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q)
          ==> X (LUB P) q))
==> (p LEADSTO q) Pr
==> X p q)
proof
  let X be ('a->bool)->('a->bool)->bool;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume forall p q.
      ((p ENSURES q) Pr ==> X p q) /\
      (forall r.
           (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
           ==> X p q) /\
      (forall P.
           (forall p. p In P ==> (p LEADSTO q) Pr) /\
           (forall p. p In P ==> X p q)
           ==> X (LUB P) q) [hyp];
  assume (p LEADSTO q) Pr [hyp2];
  (forall p q.
       ((p ENSURES q) Pr ==> X p q) /\
       (forall r.
            (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q
            ==> X p q) /\
       (forall P.
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q)
            ==> X (LUB P) q))
  ==> (p LEADSTO q) Pr /\ X p q [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm37_lemma02]
       (REWRITE_RULE [SYM (SPEC_ALL CONJ_ASSOC)]
          (BETA_RULE
             (SPEC
                `\ (p:'a->bool) q Pr. (p LEADSTO q)Pr /\ (X p q)`
                (REWRITE_RULE [LEADSTO; LeadstoRel]
                   (ASSUME `((p:'a->bool) LEADSTO q)Pr`)))))), hyp2;
qed by RES_TAC, hyp, hyp2, fact;
|miz})));;

(*
  The theorem useful for an induction tactic
*)
let LEADSTO_thm38 = prove_thm
  ("LEADSTO_thm38",
   (`!X.
      (!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q) /\
      (!p r q Pr. (p LEADSTO r)Pr /\ X p r /\ (r LEADSTO q)Pr /\ X r q
                                          ==> X p q) /\
      (!P q Pr. (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q)
                                          ==> X (LUB P) q)
     ==> (!p q Pr. (p LEADSTO q)Pr ==> X p q)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3848:4:LEADSTO_thm38:0", {miz|!(X:('a->bool)->('a->bool)->bool). ((forall p q Pr. (p ENSURES q) Pr ==> X p q) /\
(forall p r q Pr.
     (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q ==> X p q) /\
(forall P q Pr.
     (forall p. p In P ==> (p LEADSTO q) Pr) /\
     (forall p. p In P ==> X p q)
     ==> X (LUB P) q)
==> (forall p q Pr. (p LEADSTO q) Pr ==> X p q))
proof
  let X be ('a->bool)->('a->bool)->bool;
  assume (forall p q Pr. (p ENSURES q) Pr ==> X p q) /\
  (forall p r q Pr.
       (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q ==> X p q) /\
  (forall P q Pr.
       (forall p. p In P ==> (p LEADSTO q) Pr) /\
       (forall p. p In P ==> X p q)
       ==> X (LUB P) q) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q [part] by MESON_TAC, hyp;
  forall p r q Pr.
      (p LEADSTO r) Pr /\ X p r /\ (r LEADSTO q) Pr /\ X r q ==> X p q [part2] by MESON_TAC, hyp;
  forall P q Pr.
      (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q)
      ==> X (LUB P) q [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
qed by ACCEPT_TAC
  (REWRITE_RULE
     [ASSUME `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q`;
     ASSUME
       `!(p:'a->bool) r q Pr.
               (p LEADSTO r)Pr /\ X p r /\ (r LEADSTO q)Pr /\ X r q
                                                ==> X p q`;
     ASSUME
       `!(P:('a->bool)->bool) q Pr.
        (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q)
                                                ==> X (LUB P) q`;
     ASSUME `((p:'a->bool) LEADSTO q)Pr`]
     (SPEC_ALL LEADSTO_thm37)), part, part2, part3, hyp2;
|miz})));;


let LEADSTO_thm39_lemma00 = TAC_PROOF
  (([],
   (`!(X:('a->bool)->('a->bool)->bool) Pr.
       ((!p. p In P ==> LEADSTO2 p q Pr) /\ (!p. p In P ==> X p q)) =
        (!p. p In P ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3869:4:LEADSTO_thm39_lemma00:0", {miz|parameter P be ('a->bool)->bool;
parameter q be 'a->bool;
forall X Pr.
    (forall p. p In P ==> LEADSTO2 p q Pr) /\
    (forall p. p In P ==> X p q) <=>
    (forall p.
         p In P ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q))
proof
  let X be ('a->bool)->('a->bool)->bool;
  let Pr be ('a->'a)list;
  (forall p. p In P ==> LEADSTO2 p q Pr) /\ (forall p. p In P ==> X p q)
  ==> (forall p.
           p In P ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) [forward]
  proof
    now [first]
      let p be 'a->bool;
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp];
      assume forall p. p In P ==> X p q [hyp2];
      assume p In P [hyp3];
      thus LEADSTO2 p q Pr by RES_TAC, hyp, hyp2, hyp3;
    end;
    now [second]
      let p be 'a->bool;
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp4];
      assume forall p. p In P ==> X p q [hyp5];
      assume p In P [hyp6];
      assume LEADSTO2 p q Pr [hyp7];
      thus X p q by RES_TAC, hyp4, hyp5, hyp6, hyp7;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (forall p. p In P ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q))
  ==> (forall p. p In P ==> LEADSTO2 p q Pr) /\
      (forall p. p In P ==> X p q) [backward]
  proof
    now [first2]
      let p be 'a->bool;
      assume forall p. p In P ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q) [hyp8];
      assume p In P [hyp9];
      thus LEADSTO2 p q Pr by RES_TAC, hyp8, hyp9;
    end;
    now [second2]
      let p be 'a->bool;
      assume forall p. p In P ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q) [hyp10];
      assume p In P [hyp11];
      thus X p q by RES_TAC, hyp10, hyp11;
    end;
  qed by REPEAT STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm39_lemma01 = TAC_PROOF
  (([],
   (`!(X:('a->bool)->('a->bool)->bool) Pr.
       (!p q.
         ((p ENSURES q)Pr ==>
          LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
         (!r.
           (p ENSURES r)Pr /\
           LEADSTO2 r q Pr /\
           (LEADSTO2 r q Pr ==> X r q) ==>
           LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
         (!P.
           (!p'.
             p' In P ==>
             LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q)) ==>
           LEADSTO2(LUB P)q Pr /\ (LEADSTO2(LUB P)q Pr ==> X(LUB P)q)))
      =
      (!p q.
        ((p ENSURES q)Pr ==> X p q) /\
        (!r. (p ENSURES r)Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
        (!P.
          (!p. p In P ==> LEADSTO2 p q Pr) /\ (!p. p In P ==> X p q) ==>
          X(LUB P)q))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3879:4:LEADSTO_thm39_lemma01:0", {miz|!(X:('a->bool)->('a->bool)->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr
      ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
     (forall r.
          (p ENSURES r) Pr /\
          LEADSTO2 r q Pr /\
          (LEADSTO2 r q Pr ==> X r q)
          ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
     (forall P.
          (forall p'.
               p' In P
               ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q))
          ==> LEADSTO2 (LUB P) q Pr /\
              (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q))) <=>
(forall p q.
     ((p ENSURES q) Pr ==> X p q) /\
     (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
     (forall P.
          (forall p. p In P ==> LEADSTO2 p q Pr) /\
          (forall p. p In P ==> X p q)
          ==> X (LUB P) q)))
proof
  let X be ('a->bool)->('a->bool)->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr
        ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
       (forall r.
            (p ENSURES r) Pr /\
            LEADSTO2 r q Pr /\
            (LEADSTO2 r q Pr ==> X r q)
            ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
       (forall P.
            (forall p'.
                 p' In P
                 ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q))
            ==> LEADSTO2 (LUB P) q Pr /\
                (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q)))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q) /\
           (forall r.
                (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
           (forall P.
                (forall p. p In P ==> LEADSTO2 p q Pr) /\
                (forall p. p In P ==> X p q)
                ==> X (LUB P) q)) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q)
               ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
          (forall P.
               (forall p'.
                    p' In P
                    ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q))
               ==> LEADSTO2 (LUB P) q Pr /\
                   (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q)) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus X p q by RES_TAC, hyp, hyp2;
    end;
    now [branch2]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q)
               ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
          (forall P.
               (forall p'.
                    p' In P
                    ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q))
               ==> LEADSTO2 (LUB P) q Pr /\
                   (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q)) [hyp3];
      assume (p ENSURES r) Pr [hyp4];
      assume LEADSTO2 r q Pr [hyp5];
      assume X r q [hyp6];
      thus X p q
      proof
        LEADSTO2 p q Pr [fact] by (IMP_RES_TAC LEADSTO2_thm1 THEN FIRST_ASSUM ACCEPT_TAC), hyp3, hyp4, hyp5, hyp6;
      qed by ACCEPT_TAC
        (REWRITE_RULE
           [ASSUME `((p:'a->bool) ENSURES r)Pr`;
           ASSUME `LEADSTO2 (r:'a->bool) q Pr`;
           ASSUME `LEADSTO2 (p:'a->bool) q Pr`;
           ASSUME `(X:('a->bool)->('a->bool)->bool) r q`]
           (SPEC_ALL
              (CONJUNCT1
                 (CONJUNCT2
                    (SPEC_ALL
                       (ASSUME
                          `!(p:'a->bool) q.
              ((p ENSURES q)Pr ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
              (!r.
                (p ENSURES r)Pr /\ LEADSTO2 r q Pr /\
                (LEADSTO2 r q Pr ==> X r q) ==>
                LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
              (!P.
                (!p'. p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q))
              ==> LEADSTO2(LUB P)q Pr /\ (LEADSTO2(LUB P)q Pr ==> X(LUB P)q))`)))))), hyp3, hyp4, hyp5, hyp6, fact;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr
           ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
          (forall r.
               (p ENSURES r) Pr /\
               LEADSTO2 r q Pr /\
               (LEADSTO2 r q Pr ==> X r q)
               ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
          (forall P.
               (forall p'.
                    p' In P
                    ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q))
               ==> LEADSTO2 (LUB P) q Pr /\
                   (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q)) [hyp7];
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp8];
      assume forall p. p In P ==> X p q [hyp9];
      thus X (LUB P) q
      proof
        now [sufficient]
          assume forall p. p In P ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q) [hyp10];
          assume forall p. (p = LUB P) ==> LEADSTO2 p q Pr [hyp11];
          thus X (LUB P) q
          proof
            LEADSTO2 (LUB P) q Pr [fact2] by MATCH_ACCEPT_TAC (REWRITE_RULE []
                 (SPEC `LUB (P:('a->bool)->bool)`
                    (ASSUME `!p:'a->bool. (p = LUB P) ==> LEADSTO2 p q Pr`))), hyp11;
          qed by RES_TAC, hyp7, hyp8, hyp9, hyp10, hyp11, fact2;
        end;
      qed by then_
        (ASSUME_TAC
           (REWRITE_RULE [LEADSTO_thm39_lemma00]
              (CONJ (ASSUME `!p:'a->bool. p In P ==> LEADSTO2 p q Pr`)
                 (ASSUME
                    `!p. p In P ==> (X:('a->bool)->('a->bool)->bool) p q`))))
        (IMP_RES_TAC LEADSTO2_thm3a), hyp7, hyp8, hyp9, sufficient;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q) /\
       (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
       (forall P.
            (forall p. p In P ==> LEADSTO2 p q Pr) /\
            (forall p. p In P ==> X p q)
            ==> X (LUB P) q))
  ==> (forall p q.
           ((p ENSURES q) Pr
            ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
           (forall r.
                (p ENSURES r) Pr /\
                LEADSTO2 r q Pr /\
                (LEADSTO2 r q Pr ==> X r q)
                ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q)) /\
           (forall P.
                (forall p'.
                     p' In P
                     ==> LEADSTO2 p' q Pr /\
                         (LEADSTO2 p' q Pr ==> X p' q))
                ==> LEADSTO2 (LUB P) q Pr /\
                    (LEADSTO2 (LUB P) q Pr ==> X (LUB P) q))) [backward]
  proof
    now [branch4]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp12];
      assume (p ENSURES q) Pr [hyp13];
      thus LEADSTO2 p q Pr by IMP_RES_TAC LEADSTO2_thm0, hyp12, hyp13;
    end;
    now [branch5]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp14];
      assume (p ENSURES q) Pr [hyp15];
      assume LEADSTO2 p q Pr [hyp16];
      thus X p q by RES_TAC, hyp14, hyp15, hyp16;
    end;
    now [branch6]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp17];
      assume (p ENSURES r) Pr [hyp18];
      assume LEADSTO2 r q Pr [hyp19];
      assume LEADSTO2 r q Pr ==> X r q [hyp20];
      thus LEADSTO2 p q Pr by IMP_RES_TAC LEADSTO2_thm1, hyp17, hyp18, hyp19, hyp20;
    end;
    now [branch7]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp21];
      assume (p ENSURES r) Pr [hyp22];
      assume LEADSTO2 r q Pr [hyp23];
      assume LEADSTO2 r q Pr ==> X r q [hyp24];
      assume LEADSTO2 p q Pr [hyp25];
      thus X p q by RES_TAC, hyp21, hyp22, hyp23, hyp24, hyp25;
    end;
    now [branch8]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp26];
      assume forall p'.
          p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q) [hyp27];
      thus LEADSTO2 (LUB P) q Pr
      proof
        now [sufficient2]
          assume forall p'. p' In P ==> LEADSTO2 p' q Pr [hyp28];
          assume forall p'. p' In P ==> X p' q [hyp29];
          thus LEADSTO2 (LUB P) q Pr
          proof
            forall p. (p = LUB P) ==> LEADSTO2 p q Pr [fact3] by (IMP_RES_TAC LEADSTO2_thm3a THEN FIRST_ASSUM ACCEPT_TAC), hyp26, hyp27, hyp28, hyp29;
          qed by ACCEPT_TAC
            (REWRITE_RULE []
               (SPEC `LUB (P:('a->bool)->bool)`
                  (ASSUME `!p:'a->bool. (p = LUB P) ==> LEADSTO2 p q Pr`))), hyp26, hyp27, hyp28, hyp29, fact3;
        end;
      qed by STRIP_ASSUME_TAC
        (REWRITE_RULE [SYM (SPEC_ALL LEADSTO_thm39_lemma00)]
           (ASSUME
              `!p':'a->bool. p' In P ==> (LEADSTO2 p' q)Pr /\
                                              (LEADSTO2 p' q Pr ==> X p' q)`)), hyp26, hyp27, sufficient2;
    end;
    now [branch9]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q) /\
          (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q)
               ==> X (LUB P) q) [hyp30];
      assume forall p'.
          p' In P ==> LEADSTO2 p' q Pr /\ (LEADSTO2 p' q Pr ==> X p' q) [hyp31];
      assume LEADSTO2 (LUB P) q Pr [hyp32];
      thus X (LUB P) q
      proof
        now [sufficient3]
          assume forall p'. p' In P ==> LEADSTO2 p' q Pr [hyp33];
          assume forall p'. p' In P ==> X p' q [hyp34];
          thus X (LUB P) q by RES_TAC, hyp30, hyp31, hyp32, hyp33, hyp34;
        end;
      qed by STRIP_ASSUME_TAC
        (REWRITE_RULE [SYM (SPEC_ALL LEADSTO_thm39_lemma00)]
           (ASSUME
              `!p':'a->bool. p' In P ==> (LEADSTO2 p' q)Pr /\
                                              (LEADSTO2 p' q Pr ==> X p' q)`)), hyp30, hyp31, hyp32, sufficient3;
    end;
  qed by REPEAT STRIP_TAC, branch4, branch5, branch6, branch7, branch8, branch9;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm39 = prove_thm
  ("LEADSTO_thm39",
   (`!(X:('a->bool)->('a->bool)->bool) p q Pr.
    (!p q. ((p ENSURES q)Pr ==> X p q) /\
            (!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ (X r q) ==> X p q) /\
            (!P. (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q)
               ==> X (LUB P) q))
      ==> ((p LEADSTO q)Pr ==> X p q)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3953:4:LEADSTO_thm39:0", {miz|!(X:('a->bool)->('a->bool)->bool) p q Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q) /\
     (forall r.
          (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q ==> X p q) /\
     (forall P.
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q)
          ==> X (LUB P) q))
==> (p LEADSTO q) Pr
==> X p q)
proof
  forall X (p :'a->bool) q Pr.
      (forall (p :'a->bool) q.
           (((p :'a->bool) ENSURES q) Pr ==> X (p :'a->bool) q) /\
           (forall r.
                ((p :'a->bool) ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q
                ==> X (p :'a->bool) q) /\
           (forall P.
                (forall (p :'a->bool).
                     (p :'a->bool) In P ==> LEADSTO2 (p :'a->bool) q Pr) /\
                (forall (p :'a->bool).
                     (p :'a->bool) In P ==> X (p :'a->bool) q)
                ==> X (LUB P) q))
      ==> LEADSTO2 (p :'a->bool) q Pr
      ==> X (p :'a->bool) q [sufficient]
  proof
    let X be ('a->bool)->('a->bool)->bool;
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume forall p q.
        ((p ENSURES q) Pr ==> X p q) /\
        (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
        (forall P.
             (forall p. p In P ==> LEADSTO2 p q Pr) /\
             (forall p. p In P ==> X p q)
             ==> X (LUB P) q) [hyp];
    assume LEADSTO2 p q Pr [hyp2];
    (forall p q.
         ((p ENSURES q) Pr ==> X p q) /\
         (forall r. (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q ==> X p q) /\
         (forall P.
              (forall p. p In P ==> LEADSTO2 p q Pr) /\
              (forall p. p In P ==> X p q)
              ==> X (LUB P) q))
    ==> LEADSTO2 p q Pr /\ (LEADSTO2 p q Pr ==> X p q) [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm39_lemma01]
         (BETA_RULE
            (SPEC
               `\(p:'a->bool) q Pr. (LEADSTO2 p q Pr /\
                                  (LEADSTO2 p q Pr ==> X p q))`
               (REWRITE_RULE [LEADSTO2; LEADSTO2Fn_EQ_LEADSTO2Fam; LEADSTO2Fam]
                  (ASSUME `LEADSTO2 (p:'a->bool) q Pr`))))), hyp2;
  qed by RES_TAC, hyp, hyp2, fact;
qed by REWRITE_TAC [LEADSTO_EQ_LEADSTO2], sufficient;
|miz})));;


(*
  The theorem useful for an induction tactic
*)
let LEADSTO_thm40 = prove_thm
  ("LEADSTO_thm40",
   (`!X.
    (!p q Pr. (p ENSURES q)Pr ==> X p q) /\
    (!p r q Pr.
        (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X r q ==> X p q) /\
    (!P q Pr.
        (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q)
            ==> X (LUB P) q)
      ==>
        (!(p:'a->bool) q Pr. (p LEADSTO q)Pr ==> X p q)`),
  (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:3975:4:LEADSTO_thm40:0", {miz|!(X:('a->bool)->('a->bool)->bool). ((forall p q Pr. (p ENSURES q) Pr ==> X p q) /\
(forall p r q Pr.
     (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q ==> X p q) /\
(forall P q Pr.
     (forall p. p In P ==> (p LEADSTO q) Pr) /\
     (forall p. p In P ==> X p q)
     ==> X (LUB P) q)
==> (forall p q Pr. (p LEADSTO q) Pr ==> X p q))
proof
  let X be ('a->bool)->('a->bool)->bool;
  assume (forall p q Pr. (p ENSURES q) Pr ==> X p q) /\
  (forall p r q Pr.
       (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q ==> X p q) /\
  (forall P q Pr.
       (forall p. p In P ==> (p LEADSTO q) Pr) /\
       (forall p. p In P ==> X p q)
       ==> X (LUB P) q) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q [part] by MESON_TAC, hyp;
  forall p r q Pr.
      (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q ==> X p q [part2] by MESON_TAC, hyp;
  forall P q Pr.
      (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q)
      ==> X (LUB P) q [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
  (p LEADSTO q) Pr ==> X p q [fact] by MATCH_ACCEPT_TAC (REWRITE_RULE
       [ASSUME `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q`;
       ASSUME
         `!(p:'a->bool) r q Pr. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\
          X r q ==> X p q`;
       ASSUME
         `!P (q:'a->bool) Pr. (!p. p In P ==> (p LEADSTO q)Pr) /\
          (!p. p In P ==> X p q) ==> X (LUB P) q`]
       (SPEC_ALL LEADSTO_thm39)), part2, part, part3;
qed by RES_TAC, part, part2, part3, hyp2, fact;
|miz})));;

(*
  Finally let us present the most compact form of the two induction principles
  used in [CM88]
*)

(*
  The first induction principle (actually a weakening of LEADSTO_thm23):
*)
let LEADSTO_thm41 = prove_thm
 ("LEADSTO_thm41",
  (`!X.
        (!p q Pr. (p ENSURES q)Pr ==> X p q Pr) /\
        (!p r q Pr. (p LEADSTO r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr
                        ==> X p q Pr) /\
        (!p P q Pr. (p = LUB P) /\
                  (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
                        ==> X p q Pr)
     ==> (!(p:'a->bool) q Pr. (p LEADSTO q) Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4004:4:LEADSTO_thm41:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool). ((forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
(forall p r q Pr.
     (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
     ==> X p q Pr) /\
(forall p P q Pr.
     (p = LUB P) /\
     (forall p. p In P ==> (p LEADSTO q) Pr) /\
     (forall p. p In P ==> X p q Pr)
     ==> X p q Pr)
==> (forall p q Pr. (p LEADSTO q) Pr ==> X p q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
  (forall p r q Pr.
       (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
       ==> X p q Pr) /\
  (forall p P q Pr.
       (p = LUB P) /\
       (forall p. p In P ==> (p LEADSTO q) Pr) /\
       (forall p. p In P ==> X p q Pr)
       ==> X p q Pr) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q Pr.
      (p LEADSTO r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
      ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall p P q Pr.
      (p = LUB P) /\
      (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q Pr)
      ==> X p q Pr [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
qed by ACCEPT_TAC
  (UNDISCH
     (SPEC_ALL
        (REWRITE_RULE
           [ASSUME
              `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr`;
           ASSUME
             `!(p:'a->bool) r q Pr.
      (p LEADSTO r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr ==> X p q Pr`;
           ASSUME
             `!(p:'a->bool) P q Pr. (p = LUB P) /\
                (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
                         ==> X p q Pr`;
           ASSUME `((p:'a->bool) LEADSTO q)Pr`]
           (SPEC_ALL LEADSTO_thm23)))), part, part2, part3, hyp2;
|miz})));;

(*
  Now prove the second induction principle:
*)
let LEADSTO_thm42_lemma00 = TAC_PROOF
  (([],
   (`!X Pr.
       (!p:'a->bool. p In P ==> LEADSTO2 p q Pr /\ X p q Pr) =
      ((!p. p In P ==> LEADSTO2 p q Pr) /\ (!p. p In P ==> X p q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4027:4:LEADSTO_thm42_lemma00:0", {miz|parameter P be ('a->bool)->bool;
parameter q be 'a->bool;
forall X Pr.
    (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr) <=>
    (forall p. p In P ==> LEADSTO2 p q Pr) /\
    (forall p. p In P ==> X p q Pr)
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
  ==> (forall p. p In P ==> LEADSTO2 p q Pr) /\
      (forall p. p In P ==> X p q Pr) [forward]
  proof
    now [first]
      let p be 'a->bool;
      assume forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr [hyp];
      assume p In P [hyp2];
      thus LEADSTO2 p q Pr by RES_TAC, hyp, hyp2;
    end;
    now [second]
      let p be 'a->bool;
      assume forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr [hyp3];
      assume p In P [hyp4];
      thus X p q Pr by RES_TAC, hyp3, hyp4;
    end;
  qed by REPEAT STRIP_TAC, first, second;
  (forall p. p In P ==> LEADSTO2 p q Pr) /\
  (forall p. p In P ==> X p q Pr)
  ==> (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr) [backward]
  proof
    now [first2]
      let p be 'a->bool;
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp5];
      assume forall p. p In P ==> X p q Pr [hyp6];
      assume p In P [hyp7];
      thus LEADSTO2 p q Pr by RES_TAC, hyp5, hyp6, hyp7;
    end;
    now [second2]
      let p be 'a->bool;
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp8];
      assume forall p. p In P ==> X p q Pr [hyp9];
      assume p In P [hyp10];
      thus X p q Pr by RES_TAC, hyp8, hyp9, hyp10;
    end;
  qed by REPEAT STRIP_TAC, first2, second2;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm42_lemma01 = TAC_PROOF
  (([],
   (`!X Pr.
      (!(p:'a->bool) q.
       ((p ENSURES q)Pr ==> X p q Pr) /\
       (!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr
            ==> X p q Pr) /\
       (!P. (p = (LUB P)) /\
            (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
            ==> X p q Pr))
      =
      (!p q.
       ((p ENSURES q)Pr ==> X p q Pr) /\
       (!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X r q Pr ==> X p q Pr) /\
       (!P. (p = (LUB P)) /\
            (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
            ==> X p q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4037:4:LEADSTO_thm42_lemma01:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
          ==> X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X p q Pr)) <=>
(forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X p q Pr)))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
            ==> X p q Pr) /\
       (forall P.
            (p = LUB P) /\
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> X p q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr
                ==> X p q Pr) /\
           (forall P.
                (p = LUB P) /\
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> X p q Pr)
                ==> X p q Pr)) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus X p q Pr by RES_TAC, hyp, hyp2;
    end;
    now [branch2]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp3];
      assume (p ENSURES r) Pr [hyp4];
      assume (r LEADSTO q) Pr [hyp5];
      assume X r q Pr [hyp6];
      thus X p q Pr by RES_TAC, hyp3, hyp4, hyp5, hyp6;
    end;
    now [branch3]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
               ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp7];
      assume p = LUB P [hyp8];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp9];
      assume forall p. p In P ==> X p q Pr [hyp10];
      thus X p q Pr by RES_TAC, hyp7, hyp8, hyp9, hyp10;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
       (forall P.
            (p = LUB P) /\
            (forall p. p In P ==> (p LEADSTO q) Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> X p q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p ENSURES r) Pr /\
                (r LEADSTO q) Pr /\
                X p r Pr /\
                X r q Pr
                ==> X p q Pr) /\
           (forall P.
                (p = LUB P) /\
                (forall p. p In P ==> (p LEADSTO q) Pr) /\
                (forall p. p In P ==> X p q Pr)
                ==> X p q Pr)) [backward]
  proof
    now [branch4]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp11];
      assume (p ENSURES q) Pr [hyp12];
      thus X p q Pr by RES_TAC, hyp11, hyp12;
    end;
    now [branch5]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp13];
      assume (p ENSURES r) Pr [hyp14];
      assume (r LEADSTO q) Pr [hyp15];
      assume X p r Pr [hyp16];
      assume X r q Pr [hyp17];
      thus X p q Pr by RES_TAC, hyp13, hyp14, hyp15, hyp16, hyp17;
    end;
    now [branch6]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> (p LEADSTO q) Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp18];
      assume p = LUB P [hyp19];
      assume forall p. p In P ==> (p LEADSTO q) Pr [hyp20];
      assume forall p. p In P ==> X p q Pr [hyp21];
      thus X p q Pr by RES_TAC, hyp18, hyp19, hyp20, hyp21;
    end;
  qed by REPEAT STRIP_TAC, branch4, branch5, branch6;
qed by EQ_TAC, forward, backward;
|miz})));;

let LEADSTO_thm42_lemma02 = TAC_PROOF
  (([],
   (`!X Pr.
     (!(p:'a->bool) q.
      ((p ENSURES q)Pr ==> X p q Pr) /\
      (!r. (p ENSURES r)Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
      (!P. (p = LUB P) /\
           (!p. p In P ==> LEADSTO2 p q Pr) /\
           (!p. p In P ==> X p q Pr) ==> X p q Pr))
    =
     (!p q.
      ((p ENSURES q)Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
      (!r. (p ENSURES r)Pr /\ LEADSTO2 r q Pr /\ X r q Pr
               ==> LEADSTO2 p q Pr /\ X p q Pr) /\
      (!P. (!p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4056:4:LEADSTO_thm42_lemma02:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p. p In P ==> LEADSTO2 p q Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X p q Pr)) <=>
(forall p q.
     ((p ENSURES q) Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
          ==> LEADSTO2 p q Pr /\ X p q Pr) /\
     (forall P.
          (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
          ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr)))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  let Pr be ('a->'a)list;
  (forall p q.
       ((p ENSURES q) Pr ==> X p q Pr) /\
       (forall r.
            (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
       (forall P.
            (p = LUB P) /\
            (forall p. p In P ==> LEADSTO2 p q Pr) /\
            (forall p. p In P ==> X p q Pr)
            ==> X p q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
           (forall r.
                (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
                ==> LEADSTO2 p q Pr /\ X p q Pr) /\
           (forall P.
                (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
                ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr)) [forward]
  proof
    now [branch]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp];
      assume (p ENSURES q) Pr [hyp2];
      thus LEADSTO2 p q Pr
      proof
        X p q Pr [fact] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2;
        forall q'. LEADSTO2 q q' Pr ==> X q q' Pr ==> X p q' Pr [fact2] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2;
        forall q'. X q q' Pr ==> LEADSTO2 q q' Pr ==> X p q' Pr [fact3] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2;
      qed by IMP_RES_TAC LEADSTO2_thm0, hyp, hyp2, fact, fact2, fact3;
    end;
    now [branch2]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp3];
      assume (p ENSURES q) Pr [hyp4];
      thus X p q Pr by RES_TAC, hyp3, hyp4;
    end;
    now [branch3]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp5];
      assume (p ENSURES r) Pr [hyp6];
      assume LEADSTO2 r q Pr [hyp7];
      assume X r q Pr [hyp8];
      thus LEADSTO2 p q Pr
      proof
        X p r Pr [fact4] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp5, hyp6, hyp7, hyp8;
        X p q Pr [fact5] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp5, hyp6, hyp7, hyp8;
      qed by IMP_RES_TAC LEADSTO2_thm1, hyp5, hyp6, hyp7, hyp8, fact4, fact5;
    end;
    now [branch4]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp9];
      assume (p ENSURES r) Pr [hyp10];
      assume LEADSTO2 r q Pr [hyp11];
      assume X r q Pr [hyp12];
      thus X p q Pr by RES_TAC, hyp9, hyp10, hyp11, hyp12;
    end;
    now [branch5]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp13];
      assume forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr [hyp14];
      thus LEADSTO2 (LUB P) q Pr
      proof
        now [sufficient]
          assume forall p. p In P ==> LEADSTO2 p q Pr [hyp15];
          assume forall p. p In P ==> X p q Pr [hyp16];
          thus LEADSTO2 (LUB P) q Pr by IMP_RES_TAC LEADSTO2_thm3, hyp13, hyp14, hyp15, hyp16;
        end;
      qed by STRIP_ASSUME_TAC
        (REWRITE_RULE [LEADSTO_thm42_lemma00]
           (ASSUME
              `!p:'a->bool. p In P ==> LEADSTO2 p q Pr /\ X p q Pr`)), hyp13, hyp14, sufficient;
    end;
    now [branch6]
      let P be ('a->bool)->bool;
      let q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
          (forall P.
               (p = LUB P) /\
               (forall p. p In P ==> LEADSTO2 p q Pr) /\
               (forall p. p In P ==> X p q Pr)
               ==> X p q Pr) [hyp17];
      assume forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr [hyp18];
      thus X (LUB P) q Pr
      proof
        now [sufficient2]
          assume forall p. p In P ==> LEADSTO2 p q Pr [hyp19];
          assume forall p. p In P ==> X p q Pr [hyp20];
          thus X (LUB P) q Pr
          proof
            forall p. (p = LUB P) ==> X p q Pr [fact6] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp17, hyp18, hyp19, hyp20;
          qed by ACCEPT_TAC
            (REWRITE_RULE []
               (SPEC `LUB (P:('a->bool)->bool)`
                  (ASSUME
                     `!p. (p = LUB P)
                  ==> (X:('a->bool)->('a->bool)->(('a->'a)list)->bool)p q Pr`))), hyp17, hyp18, hyp19, hyp20, fact6;
        end;
      qed by STRIP_ASSUME_TAC
        (REWRITE_RULE [LEADSTO_thm42_lemma00]
           (ASSUME
              `!p:'a->bool. p In P ==> LEADSTO2 p q Pr /\ X p q Pr`)), hyp17, hyp18, sufficient2;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
  (forall p q.
       ((p ENSURES q) Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
       (forall r.
            (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
            ==> LEADSTO2 p q Pr /\ X p q Pr) /\
       (forall P.
            (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
            ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr))
  ==> (forall p q.
           ((p ENSURES q) Pr ==> X p q Pr) /\
           (forall r.
                (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
                ==> X p q Pr) /\
           (forall P.
                (p = LUB P) /\
                (forall p. p In P ==> LEADSTO2 p q Pr) /\
                (forall p. p In P ==> X p q Pr)
                ==> X p q Pr)) [backward]
  proof
    now [branch7]
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
               ==> LEADSTO2 p q Pr /\ X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr) [hyp21];
      assume (p ENSURES q) Pr [hyp22];
      thus X p q Pr by RES_TAC, hyp21, hyp22;
    end;
    now [branch8]
      let r p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
               ==> LEADSTO2 p q Pr /\ X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr) [hyp23];
      assume (p ENSURES r) Pr [hyp24];
      assume LEADSTO2 r q Pr [hyp25];
      assume X r q Pr [hyp26];
      thus X p q Pr by RES_TAC, hyp23, hyp24, hyp25, hyp26;
    end;
    now [branch9]
      let P be ('a->bool)->bool;
      let p q be 'a->bool;
      assume forall p q.
          ((p ENSURES q) Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
          (forall r.
               (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
               ==> LEADSTO2 p q Pr /\ X p q Pr) /\
          (forall P.
               (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
               ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr) [hyp27];
      assume p = LUB P [hyp28];
      assume forall p. p In P ==> LEADSTO2 p q Pr [hyp29];
      assume forall p. p In P ==> X p q Pr [hyp30];
      thus X p q Pr
      proof
        forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr [fact7] by MATCH_ACCEPT_TAC (REWRITE_RULE [SYM (SPEC_ALL LEADSTO_thm42_lemma00)]
             (CONJ (ASSUME `!p:'a->bool. p In P ==> LEADSTO2 p q Pr`)
                (ASSUME
                   `!p. p In P
                    ==> (X:('a->bool)->('a->bool)->(('a->'a)list)->bool) p q Pr`))), hyp29, hyp30;
        LEADSTO2 (LUB P) q Pr [fact8] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp27, hyp28, hyp29, hyp30, fact7;
        X (LUB P) q Pr [fact9] by (RES_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp27, hyp28, hyp29, hyp30, fact7;
      qed by ASM_REWRITE_TAC [], hyp27, hyp28, hyp29, hyp30, fact7, fact8, fact9;
    end;
  qed by REPEAT STRIP_TAC, branch7, branch8, branch9;
qed by EQ_TAC, forward, backward;
|miz})));;

(*
  The strongest version of the second induction theorem:
*)
let LEADSTO_thm42 = prove_thm
 ("LEADSTO_thm42",
   (`!X Pr.
     (!(p:'a->bool) q.
       ((p ENSURES q)Pr ==> X p q Pr) /\
       (!r. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr
           ==> X p q Pr) /\
       (!P. (p = (LUB P)) /\
            (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
            ==> X p q Pr))
     ==> (!(p:'a->bool) q. (p LEADSTO q) Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4100:4:LEADSTO_thm42:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool) Pr. ((forall p q.
     ((p ENSURES q) Pr ==> X p q Pr) /\
     (forall r.
          (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
          ==> X p q Pr) /\
     (forall P.
          (p = LUB P) /\
          (forall p. p In P ==> (p LEADSTO q) Pr) /\
          (forall p. p In P ==> X p q Pr)
          ==> X p q Pr))
==> (forall p q. (p LEADSTO q) Pr ==> X p q Pr))
proof
  forall X Pr.
      (forall (p :'a->bool) q.
           (((p :'a->bool) ENSURES q) Pr ==> X (p :'a->bool) q Pr) /\
           (forall r.
                ((p :'a->bool) ENSURES r) Pr /\
                LEADSTO2 r q Pr /\
                X r q Pr
                ==> X (p :'a->bool) q Pr) /\
           (forall P.
                ((p :'a->bool) = LUB P) /\
                (forall (p :'a->bool).
                     (p :'a->bool) In P ==> LEADSTO2 (p :'a->bool) q Pr) /\
                (forall (p :'a->bool).
                     (p :'a->bool) In P ==> X (p :'a->bool) q Pr)
                ==> X (p :'a->bool) q Pr))
      ==> (forall (p :'a->bool) q.
               LEADSTO2 (p :'a->bool) q Pr ==> X (p :'a->bool) q Pr) [sufficient2]
  proof
    let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
    let Pr be ('a->'a)list;
    assume forall p q.
        ((p ENSURES q) Pr ==> X p q Pr) /\
        (forall r.
             (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
        (forall P.
             (p = LUB P) /\
             (forall p. p In P ==> LEADSTO2 p q Pr) /\
             (forall p. p In P ==> X p q Pr)
             ==> X p q Pr) [hyp];
    let p q be 'a->bool;
    assume LEADSTO2 p q Pr [hyp2];
    (forall p q.
         ((p ENSURES q) Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
         (forall r.
              (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
              ==> LEADSTO2 p q Pr /\ X p q Pr) /\
         (forall P.
              (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
              ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr))
    ==> LEADSTO2 p q Pr /\ X p q Pr [fact] by MATCH_ACCEPT_TAC (BETA_RULE
         (SPEC
            `\(p:'a->bool) q Pr. (LEADSTO2 p q Pr) /\ (X p q Pr)`
            (REWRITE_RULE [LEADSTO2; LEADSTO2Fn_EQ_LEADSTO2Fam; LEADSTO2Fam]
               (ASSUME `LEADSTO2 (p:'a->bool) q Pr`)))), hyp2;
    forall p q.
        ((p ENSURES q) Pr ==> LEADSTO2 p q Pr /\ X p q Pr) /\
        (forall r.
             (p ENSURES r) Pr /\ LEADSTO2 r q Pr /\ X r q Pr
             ==> LEADSTO2 p q Pr /\ X p q Pr) /\
        (forall P.
             (forall p. p In P ==> LEADSTO2 p q Pr /\ X p q Pr)
             ==> LEADSTO2 (LUB P) q Pr /\ X (LUB P) q Pr) [fact2] by MATCH_ACCEPT_TAC (REWRITE_RULE [LEADSTO_thm42_lemma02]
         (ASSUME
            `!(p:'a->bool) q.
          ((p ENSURES q)Pr ==> X p q Pr) /\
          (!r. (p ENSURES r)Pr /\ LEADSTO2 r q Pr /\ X r q Pr ==> X p q Pr) /\
          (!P. (p = LUB P) /\
               (!p. p In P ==> LEADSTO2 p q Pr) /\ (!p. p In P ==> X p q Pr) ==>
                  X p q Pr)`)), hyp;
  qed by RES_TAC, hyp, hyp2, fact, fact2;
  forall X Pr.
      (forall (p :'a->bool) q.
           (((p :'a->bool) ENSURES q) Pr ==> X (p :'a->bool) q Pr) /\
           (forall r.
                ((p :'a->bool) ENSURES r) Pr /\
                (r LEADSTO q) Pr /\
                X r q Pr
                ==> X (p :'a->bool) q Pr) /\
           (forall P.
                ((p :'a->bool) = LUB P) /\
                (forall (p :'a->bool).
                     (p :'a->bool) In P ==> ((p :'a->bool) LEADSTO q) Pr) /\
                (forall (p :'a->bool).
                     (p :'a->bool) In P ==> X (p :'a->bool) q Pr)
                ==> X (p :'a->bool) q Pr))
      ==> (forall (p :'a->bool) q.
               ((p :'a->bool) LEADSTO q) Pr ==> X (p :'a->bool) q Pr) [sufficient] by REWRITE_TAC [LEADSTO_EQ_LEADSTO2], sufficient2;
qed by REWRITE_TAC [LEADSTO_thm42_lemma01], sufficient;
|miz})));;

(*
  The second induction principle (actually a weakening of LEADSTO_thm42a):
*)
let LEADSTO_thm43 = prove_thm
 ("LEADSTO_thm43",
  (`!X.
      (!p q Pr. (p ENSURES q)Pr ==> X p q Pr) /\
      (!p r q Pr. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\ X p r Pr /\ X r q Pr
                        ==> X p q Pr) /\
      (!p P q Pr. (p = (LUB P)) /\
                  (!p. p In P ==> (p LEADSTO q)Pr) /\ (!p. p In P ==> X p q Pr)
                        ==> X p q Pr)
     ==> (!(p:'a->bool) q Pr. (p LEADSTO q) Pr ==> X p q Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4130:4:LEADSTO_thm43:0", {miz|!(X:('a->bool)->('a->bool)->('a->'a)list->bool). ((forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
(forall p r q Pr.
     (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
     ==> X p q Pr) /\
(forall p P q Pr.
     (p = LUB P) /\
     (forall p. p In P ==> (p LEADSTO q) Pr) /\
     (forall p. p In P ==> X p q Pr)
     ==> X p q Pr)
==> (forall p q Pr. (p LEADSTO q) Pr ==> X p q Pr))
proof
  let X be ('a->bool)->('a->bool)->('a->'a)list->bool;
  assume (forall p q Pr. (p ENSURES q) Pr ==> X p q Pr) /\
  (forall p r q Pr.
       (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
       ==> X p q Pr) /\
  (forall p P q Pr.
       (p = LUB P) /\
       (forall p. p In P ==> (p LEADSTO q) Pr) /\
       (forall p. p In P ==> X p q Pr)
       ==> X p q Pr) [hyp];
  forall p q Pr. (p ENSURES q) Pr ==> X p q Pr [part] by MESON_TAC, hyp;
  forall p r q Pr.
      (p ENSURES r) Pr /\ (r LEADSTO q) Pr /\ X p r Pr /\ X r q Pr
      ==> X p q Pr [part2] by MESON_TAC, hyp;
  forall p P q Pr.
      (p = LUB P) /\
      (forall p. p In P ==> (p LEADSTO q) Pr) /\
      (forall p. p In P ==> X p q Pr)
      ==> X p q Pr [part3] by MESON_TAC, hyp;
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q) Pr [hyp2];
qed by ACCEPT_TAC
  (UNDISCH
     (SPEC_ALL
        (REWRITE_RULE
           [ASSUME
              `!(p:'a->bool) q Pr. (p ENSURES q)Pr ==> X p q Pr`;
           ASSUME
             `!(p:'a->bool) r q Pr. (p ENSURES r)Pr /\ (r LEADSTO q)Pr /\
                                   X p r Pr /\ X r q Pr ==> X p q Pr`;
           ASSUME
             `!(p:'a->bool) P q Pr. (p = LUB P) /\
                                  (!p. p In P ==> (p LEADSTO q)Pr) /\
                                  (!p. p In P ==> X p q Pr) ==> X p q Pr`;
           ASSUME `((p:'a->bool) LEADSTO q)Pr`]
           (SPEC_ALL LEADSTO_thm42)))), part, part2, part3, hyp2;
|miz})));;


(*
     The last corollaries using the completion theorem:
 *)

let LEADSTO_cor13_lemma01 = TAC_PROOF
  (([],
   (`!(Q:num->('a->bool)) r s.
       ((((/<=\* Q i) \/* r) /\* ((Q(SUC i)) \/* r)) \/* r)s
      =
       ((/<=\* Q (SUC i)) \/* r)s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4155:4:LEADSTO_cor13_lemma01:0", {miz|parameter i be num;
!(Q :num->'a->bool) r s.
    ((/<=\* (Q :num->'a->bool) i \/* r) /\*
     ((Q :num->'a->bool) (SUC i) \/* r) \/*
     r)
    s =
    (/<=\* (Q :num->'a->bool) (SUC i) \/* r) s [1]
proof
  let Q be num->'a->bool;
  let r be 'a->bool;
  let s be 'a;
  Q (SUC i) s ==> /<=\* Q i s ==> /<=\* Q i s /\ Q (SUC i) s \/ r s [2]
  proof
    assume Q (SUC i) s [3];
    assume /<=\* Q i s [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  r s ==> /<=\* Q i s ==> /<=\* Q i s /\ Q (SUC i) s \/ r s [5]
  proof
    assume r s [6];
    assume /<=\* Q i s [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
  Q (SUC i) s ==> r s ==> /<=\* Q i s /\ Q (SUC i) s \/ r s [8]
  proof
    assume Q (SUC i) s [9];
    assume r s [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
  r s ==> /<=\* Q i s /\ Q (SUC i) s \/ r s [11]
  proof
    assume r s [12];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),12;
  (/<=\* Q i s \/ r s) /\ (Q (SUC i) s \/ r s) \/ r s
  ==> /<=\* Q i s /\ Q (SUC i) s \/ r s [13]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT STRIP_TAC),2,5,8,11,11;
  Q (SUC i) s
  ==> /<=\* Q i s
  ==> (/<=\* Q i s \/ r s) /\ (Q (SUC i) s \/ r s) \/ r s [14]
  proof
    assume Q (SUC i) s [15];
    assume /<=\* Q i s [16];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),16,15;
  r s ==> (/<=\* Q i s \/ r s) /\ (Q (SUC i) s \/ r s) \/ r s [17]
  proof
    assume r s [18];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),18;
  /<=\* Q i s /\ Q (SUC i) s \/ r s
  ==> (/<=\* Q i s \/ r s) /\ (Q (SUC i) s \/ r s) \/ r s [19]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),14,17;
  (/<=\* Q i s \/ r s) /\ (Q (SUC i) s \/ r s) \/ r s =
  /<=\* Q i s /\ Q (SUC i) s \/ r s [20]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),13,19;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_LE_N_def; OR_def; AND_def]),20;
|miz})));;

let LEADSTO_cor13 = prove_thm
  ("LEADSTO_cor13",
   (`!(P:num->('a->bool)) Q r st Pr.
       (!i. ((P i) LEADSTO ((Q i) \/* r)) (CONS st Pr)) /\
       (!i. ((Q i) UNLESS r) (CONS st Pr)) ==>
         (!i. ((/<=\* P i) LEADSTO ((/<=\* Q i) \/* r)) (CONS st Pr))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4166:4:LEADSTO_cor13:0", {miz|!(P:num->'a->bool) Q r st Pr. ((forall i. (P i LEADSTO Q i \/* r) (CONS st Pr)) /\
(forall i. (Q i UNLESS r) (CONS st Pr))
==> (forall i. (/<=\* P i LEADSTO /<=\* Q i \/* r) (CONS st Pr)))
proof
  let P Q be num->'a->bool;
  let r be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (forall i. (P i LEADSTO Q i \/* r) (CONS st Pr)) /\
  (forall i. (Q i UNLESS r) (CONS st Pr)) [hyp];
  forall i. (P i LEADSTO Q i \/* r) (CONS st Pr) [part] by MESON_TAC, hyp;
  forall i. (Q i UNLESS r) (CONS st Pr) [part2] by MESON_TAC, hyp;
  (/<=\* P 0 LEADSTO /<=\* Q 0 \/* r) (CONS st Pr) [base] by ASM_REWRITE_TAC [AND_LE_N_def], part;
  now [step]
    let i be num;
    assume (/<=\* P i LEADSTO /<=\* Q i \/* r) (CONS st Pr) [hyp2];
    thus (/<=\* P (SUC i) LEADSTO /<=\* Q (SUC i) \/* r) (CONS st Pr)
    proof
      forall i. (/<=\* Q i UNLESS r) (CONS st Pr) [fact] by (IMP_RES_TAC UNLESS_cor17 THEN FIRST_ASSUM ACCEPT_TAC), part, part2, hyp2;
      (/<=\* Q i UNLESS r) (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (SPEC_ALL
           (ASSUME
              `!i. ((/<=\* (Q:num->'a->bool) i) UNLESS r)(CONS st Pr)`)), fact;
      (P (SUC i) LEADSTO Q (SUC i) \/* r) (CONS st Pr) [fact3] by MATCH_ACCEPT_TAC (SPEC `SUC i`
           (ASSUME
              `!i. (((P:num->('a->bool)) i) LEADSTO ((Q i) \/* r))(CONS st Pr)`)), part;
      (Q (SUC i) UNLESS r) (CONS st Pr) [fact4] by MATCH_ACCEPT_TAC (SPEC `SUC i`
           (ASSUME
              `!i. (((Q:num->('a->bool)) i) UNLESS r)(CONS st Pr)`)), part2;
      (/<=\* Q i \/* r UNLESS r) (CONS st Pr) [fact5] by MATCH_ACCEPT_TAC (REWRITE_RULE
           [ASSUME
              `((/<=\* (Q:num->'a->bool) i) UNLESS r)(CONS st Pr)`;
           UNLESS_thm1]
           (SPECL
              [`/<=\* (Q:num->('a->bool))i`;
              `r:'a->bool`;
              `r:'a->bool`;
              `CONS(st:'a->'a)Pr`] UNLESS_thm8)), fact2;
      (Q (SUC i) \/* r UNLESS r) (CONS st Pr) [fact6] by MATCH_ACCEPT_TAC (REWRITE_RULE
           [ASSUME `(((Q:num->'a->bool)(SUC i)) UNLESS r)(CONS st Pr)`;
           UNLESS_thm1]
           (SPECL
              [`(Q:num->('a->bool))(SUC i)`;
              `r:'a->bool`;
              `r:'a->bool`;
              `CONS(st:'a->'a)Pr`] UNLESS_thm8)), fact4;
    qed by ACCEPT_TAC
      (REWRITE_RULE
         [REWRITE_RULE [ETA_AX]
            (MK_ABS (GEN `s:'a` (SPEC_ALL LEADSTO_cor13_lemma01)));
         SYM (SPEC_ALL (CONJUNCT2 AND_LE_N_def))]
         (REWRITE_RULE
            [ASSUME
               `((/<=\* (P:num->'a->bool)i) LEADSTO ((/<=\* Q i) \/* r))
                       (CONS st Pr)`;
            ASSUME
              `(((P:num->'a->bool)(SUC i)) LEADSTO ((Q(SUC i)) \/* r))
                       (CONS st Pr)`;
            ASSUME
              `(((/<=\* (Q:num->'a->bool) i) \/* r) UNLESS r)(CONS st Pr)`;
            ASSUME
              `((((Q:num->'a->bool)(SUC i)) \/* r) UNLESS r)(CONS st Pr)`]
            (SPECL
               [`/<=\* (P:num->'a->bool)i`;
               `(/<=\* (Q:num->'a->bool)i) \/* r`;
               `(P:num->'a->bool)(SUC i)`;
               `((Q:num->'a->bool)(SUC i)) \/* r`;
               `r:'a->bool`;
               `st:'a->'a`;
               `Pr:('a->'a)list`] LEADSTO_thm35))), part, part2, hyp2, fact, fact2, fact3, fact4, fact5, fact6;
  end;
qed by INDUCT_TAC, base, step;
|miz})));;

(* Prove:

   !p q r b p' q' r' b' Pr.
        (p  LEADSTO (q  \/* r))  Pr /\ (q  UNLESS b) Pr /\
        (p' LEADSTO (q' \/* r')) Pr /\ (q' UNLESS b') Pr ==>
            ((p /\* p') LEADSTO ((q /\* q') \/* ((r \/* b) \/* (r' \/* b'))) Pr

 Hint:
   Show that:
       b  ==> (r \/* b) \/* (r' \/* b')
       b' ==> (r \/* b) \/* (r' \/* b')
   use these as assumptions for the unless properties in using the
   weakening theorem we then have
       q  unless (r \/* b) \/* (r' \/* b') in st^Pr,
       q' unless (R \/* B) \/* (R' \/* B') in st^Pr,
   now show that:
       r  ==> (r \/* b) \/* (r' \/* b')
       r' ==> (r \/* b) \/* (r' \/* b')
   use these to derive the leadto properties:
       r  leadsto ((r \/* b) \/* (r' \/* b')) in st^Pr
       r' leadsto ((r \/* b) \/* (r' \/* b')) in st^Pr
   by using the cancellation theorem of leadsto we get
       p  leadsto q  \/* ((r \/* b) \/* (r' \/* b')) in st^Pr
       p' leadsto q' \/* ((r \/* b) \/* (r' \/* b')) in st^Pr
   now we are ready to use the theorem of completion:
       p  leadsto q  \/* ((r \/* b) \/* (r' \/* b')) in st^Pr,
       q  unless (r \/* b) \/* (r' \/* b') in st^Pr,
       p' leadsto q  \/* ((r \/* b) \/* (r' \/* b')) in st^Pr,
       q' unless (r \/* b) \/* (r' \/* b') in st^Pr
    ----------------------------------------------------------------------
      (p /\* p') leadsto (q /\* q')  \/* ((r \/* b) \/* (r' \/* b')) in st^Pr

*)

(* Prove:
   !p q r p' q' Pr.
     (p  LEADSTO (q  \/* r)) Pr /\ (q  UNLESS r) Pr /\
     (p' LEADSTO (q' \/* r)) Pr /\ (q' UNLESS r) Pr ==>
            ((p /\* p') LEADSTO ((q /\* q') \/* r)) Pr
*)
let LEADSTO_cor14 = prove_thm
  ("LEADSTO_cor14",
   (`!(p:'a->bool) q r p' q' st Pr.
         (p  LEADSTO (q  \/* r))(CONS st Pr) /\ (q  UNLESS r)(CONS st Pr) /\
         (p' LEADSTO (q' \/* r))(CONS st Pr) /\ (q' UNLESS r)(CONS st Pr)
             ==>
                 ((p /\* p') LEADSTO ((q /\* q') \/* r))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4250:4:LEADSTO_cor14:0", {miz|!(p:'a->bool) q r p' q' st Pr. ((p LEADSTO q \/* r) (CONS st Pr) /\
(q UNLESS r) (CONS st Pr) /\
(p' LEADSTO q' \/* r) (CONS st Pr) /\
(q' UNLESS r) (CONS st Pr)
==> (p /\* p' LEADSTO q /\* q' \/* r) (CONS st Pr))
proof
  let p q r p' q' be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q \/* r) (CONS st Pr) /\
  (q UNLESS r) (CONS st Pr) /\
  (p' LEADSTO q' \/* r) (CONS st Pr) /\
  (q' UNLESS r) (CONS st Pr) [hyp];
  (r UNLESS r) (CONS st Pr) [fact] by MATCH_ACCEPT_TAC, UNLESS_thm1;
  (q UNLESS r) (CONS st Pr) /\ (r UNLESS r) (CONS st Pr) [fact2] by MESON_TAC, hyp, fact;
  (q \/* r UNLESS r) (CONS st Pr) [fact3] by MATCH_ACCEPT_TAC (REWRITE_RULE [OR_OR_lemma]
       (UNDISCH_ALL
          (SPECL
             [parse_term "q:'a->bool";
             parse_term "r:'a->bool";
             parse_term "r:'a->bool";
             parse_term "r:'a->bool";
             parse_term "CONS (st:'a->'a) Pr"] UNLESS_thm7))), fact2;
  (q' UNLESS r) (CONS st Pr) /\ (r UNLESS r) (CONS st Pr) [fact4] by MESON_TAC, hyp, fact;
  (q' \/* r UNLESS r) (CONS st Pr) [fact5] by MATCH_ACCEPT_TAC (REWRITE_RULE [OR_OR_lemma]
       (UNDISCH_ALL
          (SPECL
             [parse_term "q':'a->bool";
             parse_term "r:'a->bool";
             parse_term "r:'a->bool";
             parse_term "r:'a->bool";
             parse_term "CONS (st:'a->'a) Pr"] UNLESS_thm7))), fact4;
  (p LEADSTO q \/* r) (CONS st Pr) /\
  (p' LEADSTO q' \/* r) (CONS st Pr) /\
  (q \/* r UNLESS r) (CONS st Pr) /\
  (q' \/* r UNLESS r) (CONS st Pr)
  ==> (p /\* p' LEADSTO (q \/* r) /\* (q' \/* r) \/* r) (CONS st Pr) [fact6] by MATCH_ACCEPT_TAC, LEADSTO_thm35;
  (p /\* p' LEADSTO (q \/* r) /\* (q' \/* r) \/* r) (CONS st Pr) [fact11] by MESON_TAC, fact6, hyp, fact3, fact5;
  (p /\* p' LEADSTO (q \/* r) /\* (r \/* q') \/* r) (CONS st Pr) [step] by ONCE_REWRITE_RULE [AND_OR_COMM_lemma], fact11;
  (p /\* p' LEADSTO (r \/* q) /\* (r \/* q') \/* r) (CONS st Pr) [step2] by ONCE_REWRITE_RULE [OR_COMM_AND_lemma], step;
  (p /\* p' LEADSTO (r \/* q /\* q') \/* r) (CONS st Pr) [step3] by REWRITE_RULE [GEN_ALL (SYM (SPEC_ALL OR_AND_DISTR_lemma))], step2;
  (p /\* p' LEADSTO (q /\* q' \/* r) \/* r) (CONS st Pr) [step4] by ONCE_REWRITE_RULE
    [SPECL [parse_term "r:'a->bool"; parse_term "(q:'a->bool) /\\* q'"]
       OR_COMM_lemma], step3;
qed by REWRITE_RULE [OR_ASSOC_lemma; OR_OR_lemma], step4;
|miz})));;


(*
   !p q r b p' q' r' b' Pr.
     (p  LEADSTO (q  \/* r))  Pr /\ (q  UNLESS b)  Pr /\
     (p' LEADSTO (q' \/* r')) Pr /\ (q' UNLESS b') Pr ==>
        ((p /\* p') LEADSTO ((q /\* q') \/* ((r \/* b) \/* (r' \/* b')))) Pr
*)
let LEADSTO_cor15 = prove_thm
  ("LEADSTO_cor15",
   (`!(p:'a->bool) q r b p' q' r' b' st Pr.
       (p  LEADSTO (q  \/* r))(CONS st Pr)  /\ (q  UNLESS b)(CONS st Pr) /\
       (p' LEADSTO (q' \/* r'))(CONS st Pr) /\ (q' UNLESS b')(CONS st Pr)
         ==>
         ((p /\* p') LEADSTO
          ((q /\* q') \/* ((r \/* b) \/* (r' \/* b'))))(CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4294:4:LEADSTO_cor15:0", {miz|!(p:'a->bool) q r b p' q' r' b' st Pr. ((p LEADSTO q \/* r) (CONS st Pr) /\
(q UNLESS b) (CONS st Pr) /\
(p' LEADSTO q' \/* r') (CONS st Pr) /\
(q' UNLESS b') (CONS st Pr)
==> (p /\* p' LEADSTO q /\* q' \/* (r \/* b) \/* r' \/* b')
    (CONS st Pr))
proof
  let p q r b p' q' r' b' be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (p LEADSTO q \/* r) (CONS st Pr) /\
  (q UNLESS b) (CONS st Pr) /\
  (p' LEADSTO q' \/* r') (CONS st Pr) /\
  (q' UNLESS b') (CONS st Pr) [hyp];
  (forall s. b s ==> ((r \/* b) \/* r' \/* b') s)
  ==> (p /\* p' LEADSTO ((r \/* b) \/* q /\* q') \/* r' \/* b')
      (CONS st Pr) [sufficient3]
  proof
    assume forall s. b s ==> ((r \/* b) \/* r' \/* b') s [hyp2];
    (forall s. b' s ==> ((r \/* b) \/* r' \/* b') s)
    ==> (p /\* p' LEADSTO (r' \/* b') \/* q /\* q' \/* r \/* b)
        (CONS st Pr) [sufficient7]
    proof
      assume forall s. b' s ==> ((r \/* b) \/* r' \/* b') s [hyp3];
      (forall s. r s ==> ((r \/* b) \/* r' \/* b') s)
      ==> (p /\* p' LEADSTO ((r' \/* b') \/* q /\* q') \/* r \/* b)
          (CONS st Pr) [sufficient9]
      proof
        assume forall s. r s ==> ((r \/* b) \/* r' \/* b') s [hyp4];
        (forall s. r' s ==> ((r \/* b) \/* r' \/* b') s)
        ==> (p /\* p' LEADSTO (r \/* b) \/* (r' \/* b') \/* q /\* q')
            (CONS st Pr) [sufficient12]
        proof
          assume forall s. r' s ==> ((r \/* b) \/* r' \/* b') s [hyp5];
          (q UNLESS b) (CONS st Pr) /\
          (forall s. b s ==> ((r \/* b) \/* r' \/* b') s) [fact] by MESON_TAC, hyp, hyp2;
          (q UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (UNDISCH_ALL
               (SPECL
                  [`q:'a->bool`;
                  `b:'a->bool`;
                  `((r:'a->bool) \/* b) \/* (r' \/* b')`;
                  `CONS (st:'a->'a) Pr`] UNLESS_thm3)), fact;
          (q' UNLESS b') (CONS st Pr) /\
          (forall s. b' s ==> ((r \/* b) \/* r' \/* b') s) [fact3] by MESON_TAC, hyp, hyp3;
          (q' UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr) [fact4] by MATCH_ACCEPT_TAC (UNDISCH_ALL
               (SPECL
                  [`q':'a->bool`;
                  `b':'a->bool`;
                  `((r:'a->bool) \/* b) \/* (r' \/* b')`;
                  `CONS (st:'a->'a) Pr`] UNLESS_thm3)), fact3;
          (r LEADSTO (r \/* b) \/* r' \/* b') (CONS st Pr) [fact5] by MATCH_ACCEPT_TAC (UNDISCH_ALL
               (SPECL
                  [`r:'a->bool`;
                  `((r:'a->bool) \/* b) \/* (r' \/* b')`;
                  `st:'a->'a`;
                  `Pr:('a->'a)list`] LEADSTO_thm25)), hyp4;
          (r' LEADSTO (r \/* b) \/* r' \/* b') (CONS st Pr) [fact6] by MATCH_ACCEPT_TAC (UNDISCH_ALL
               (SPECL
                  [`r':'a->bool`;
                  `((r:'a->bool) \/* b) \/* (r' \/* b')`;
                  `st:'a->'a`;
                  `Pr:('a->'a)list`] LEADSTO_thm25)), hyp5;
          (p LEADSTO q \/* r) (CONS st Pr) /\
          (r LEADSTO (r \/* b) \/* r' \/* b') (CONS st Pr) [fact7] by MESON_TAC, hyp, fact5;
          (p LEADSTO q \/* (r \/* b) \/* r' \/* b') (CONS st Pr) [fact8] by MATCH_ACCEPT_TAC (UNDISCH_ALL
               (SPECL
                  [`p:'a->bool`;
                  `q:'a->bool`;
                  `r:'a->bool`;
                  `((r:'a->bool) \/* b) \/* (r' \/* b')`;
                  `st:'a->'a`;
                  `Pr:('a->'a)list`] LEADSTO_thm28)), fact7;
          (p' LEADSTO q' \/* r') (CONS st Pr) /\
          (r' LEADSTO (r \/* b) \/* r' \/* b') (CONS st Pr) [fact9] by MESON_TAC, hyp, fact6;
          (p' LEADSTO q' \/* (r \/* b) \/* r' \/* b') (CONS st Pr) [fact10] by MATCH_ACCEPT_TAC (UNDISCH_ALL
               (SPECL
                  [`p':'a->bool`;
                  `q':'a->bool`;
                  `r':'a->bool`;
                  `((r:'a->bool) \/* b) \/* (r' \/* b')`;
                  `st:'a->'a`;
                  `Pr:('a->'a)list`] LEADSTO_thm28)), fact9;
          (p LEADSTO q \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
          (q UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr) [fact11] by MESON_TAC, fact8, fact2;
          (p' LEADSTO q' \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
          (q' UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr) [fact12] by MESON_TAC, fact10, fact4;
          ((p LEADSTO q \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
           (q UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr)) /\
          (p' LEADSTO q' \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
          (q' UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr) [fact13] by MESON_TAC, fact8, fact2, fact10, fact4;
          (p LEADSTO q \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
          (q UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr) /\
          (p' LEADSTO q' \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
          (q' UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr)
          ==> (p /\* p' LEADSTO q /\* q' \/* (r \/* b) \/* r' \/* b')
              (CONS st Pr) [sufficient16]
          proof
            assume (p LEADSTO q \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
            (q UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr) /\
            (p' LEADSTO q' \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
            (q' UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr) [hyp6];
          qed by STRIP_ASSUME_TAC
            (UNDISCH_ALL
               (SPECL
                  [`p:'a->bool`;
                  `q:'a->bool`;
                  `((r:'a->bool) \/* b) \/* (r' \/* b'):'a->bool`;
                  `p':'a->bool`;
                  `q':'a->bool`;
                  `st:'a->'a`;
                  `Pr:('a->'a)list`] LEADSTO_cor14)), hyp, hyp2, hyp3, hyp4, hyp5, fact, fact2, fact3, fact4, fact5, fact6, fact7, fact8, fact9, fact10, fact11, fact12, hyp6;
          ((p LEADSTO q \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
           (q UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr)) /\
          (p' LEADSTO q' \/* (r \/* b) \/* r' \/* b') (CONS st Pr) /\
          (q' UNLESS (r \/* b) \/* r' \/* b') (CONS st Pr)
          ==> (p /\* p' LEADSTO q /\* q' \/* (r \/* b) \/* r' \/* b')
              (CONS st Pr) [sufficient15] by REWRITE_TAC [GEN_ALL (SYM (SPEC_ALL CONJ_ASSOC))], sufficient16;
          (p /\* p' LEADSTO q /\* q' \/* (r \/* b) \/* r' \/* b') (CONS st Pr) [sufficient14] by MATCH_MP_TAC, sufficient15, fact13;
          (p /\* p' LEADSTO ((r \/* b) \/* r' \/* b') \/* q /\* q') (CONS st Pr) [sufficient13] by ONCE_REWRITE_TAC [OR_COMM_lemma], sufficient14;
        qed by REWRITE_TAC
          [SYM
             (SPECL
                [`(r:'a->bool) \/* b`;
                `(r':'a->bool) \/* b'`;
                `(q:'a->bool) /\* q'`] OR_ASSOC_lemma)], sufficient13;
        (forall s. r' s ==> ((r' \/* b') \/* r \/* b) s)
        ==> (p /\* p' LEADSTO ((r' \/* b') \/* q /\* q') \/* r \/* b)
            (CONS st Pr) [sufficient11] by ONCE_REWRITE_TAC [OR_COMM_lemma], sufficient12;
        (forall s. r' s ==> (r' \/* b' \/* r \/* b) s)
        ==> (p /\* p' LEADSTO ((r' \/* b') \/* q /\* q') \/* r \/* b)
            (CONS st Pr) [sufficient10] by REWRITE_TAC
          [SYM
             (SPECL
                [`r':'a->bool`;
                `b':'a->bool`;
                `(r:'a->bool) \/* b`] OR_ASSOC_lemma)], sufficient11;
      qed by MP_TAC
        (SPECL
           [`r':'a->bool`; `(b':'a->bool) \/* (r \/* b)`]
           OR_IMPLY_WEAK_lemma), hyp, hyp2, hyp3, hyp4, sufficient10;
      (forall s. r s ==> (r \/* b \/* r' \/* b') s)
      ==> (p /\* p' LEADSTO (r' \/* b') \/* q /\* q' \/* r \/* b)
          (CONS st Pr) [sufficient8] by REWRITE_TAC
        [SYM
           (SPECL
              [`r:'a->bool`;
              `b:'a->bool`;
              `(r':'a->bool) \/* b'`] OR_ASSOC_lemma)], sufficient9;
    qed by MP_TAC
      (SPECL
         [`r:'a->bool`; `(b:'a->bool) \/* (r' \/* b')`]
         OR_IMPLY_WEAK_lemma), hyp, hyp2, hyp3, sufficient8;
    (forall s. b' s ==> ((r' \/* b') \/* r \/* b) s)
    ==> (p /\* p' LEADSTO (q /\* q' \/* r \/* b) \/* r' \/* b')
        (CONS st Pr) [sufficient6] by ONCE_REWRITE_TAC [OR_COMM_lemma], sufficient7;
    (forall s. b' s ==> ((b' \/* r') \/* r \/* b) s)
    ==> (p /\* p' LEADSTO ((r \/* b) \/* q /\* q') \/* r' \/* b')
        (CONS st Pr) [sufficient5] by ONCE_REWRITE_TAC [OR_COMM_OR_lemma], sufficient6;
    (forall s. b' s ==> (b' \/* r' \/* r \/* b) s)
    ==> (p /\* p' LEADSTO ((r \/* b) \/* q /\* q') \/* r' \/* b')
        (CONS st Pr) [sufficient4] by REWRITE_TAC
      [SYM
         (SPECL
            [`b':'a->bool`;
            `r':'a->bool`;
            `(r:'a->bool) \/* b`] OR_ASSOC_lemma)], sufficient5;
  qed by MP_TAC
    (SPECL
       [`b':'a->bool`; `(r':'a->bool) \/* (r \/* b)`]
       OR_IMPLY_WEAK_lemma), hyp, hyp2, sufficient4;
  (forall s. b s ==> ((b \/* r) \/* r' \/* b') s)
  ==> (p /\* p' LEADSTO (q /\* q' \/* r \/* b) \/* r' \/* b')
      (CONS st Pr) [sufficient2] by ONCE_REWRITE_TAC [OR_COMM_OR_lemma], sufficient3;
  (forall s. b s ==> (b \/* r \/* r' \/* b') s)
  ==> (p /\* p' LEADSTO q /\* q' \/* (r \/* b) \/* r' \/* b')
      (CONS st Pr) [sufficient] by REWRITE_TAC
    [SYM
       (SPECL
          [`b:'a->bool`;
          `r:'a->bool`;
          `(r':'a->bool) \/* b'`] OR_ASSOC_lemma)], sufficient2;
qed by MP_TAC
  (SPECL
     [`b:'a->bool`; `(r:'a->bool) \/* (r' \/* b')`]
     OR_IMPLY_WEAK_lemma), hyp, sufficient;
|miz})));;


(* Prove:
 |- !P Q R B Pr.
  (!i. ((P i) LEADSTO ((Q i) \/* (R i)))Pr) /\ (!i. ((Q i) UNLESS (B i))Pr) ==>
  (!i. ((/<=\* P i) LEADSTO ((/<=\* Q i) \/* (( \<=/*  R i) \/* ( \<=/*  B i))))Pr)
*)
let LEADSTO_cor16_lemma1 = TAC_PROOF
  (([],
   (`!(Q:num->('a->bool)) R B i s.
      ((/<=\* Q(SUC i))  \/*
         (((( \<=/*  R i) \/* ( \<=/*  B i)) \/* ( \<=/*  B i))  \/*
          ((R(SUC i)) \/* (B(SUC i)))))s =
      ((/<=\* Q(SUC i)) \/* (( \<=/*  R(SUC i)) \/* ( \<=/*  B(SUC i))))s`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4407:4:LEADSTO_cor16_lemma1:0", {miz|!(Q:num->'a->bool) R B i s. ((/<=\* Q (SUC i) \/*
 ((\<=/* R i \/* \<=/* B i) \/* \<=/* B i) \/*
 R (SUC i) \/*
 B (SUC i))
s <=>
(/<=\* Q (SUC i) \/* \<=/* R (SUC i) \/* \<=/* B (SUC i)) s)
proof
  let Q R B be num->'a->bool;
  let i be num;
  let s be 'a;
  /<=\* Q i s /\ Q (SUC i) s \/
  ((\<=/* R i s \/ \<=/* B i s) \/ \<=/* B i s) \/
  R (SUC i) s \/
  B (SUC i) s
  ==> /<=\* Q i s /\ Q (SUC i) s \/
      (\<=/* R i s \/ R (SUC i) s) \/
      \<=/* B i s \/
      B (SUC i) s [forward]
  proof
    now [branch]
      assume /<=\* Q i s [hyp];
      assume Q (SUC i) s [hyp2];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      (\<=/* R i s \/ R (SUC i) s) \/
      \<=/* B i s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp, hyp2;
    end;
    now [branch2]
      assume \<=/* R i s [hyp3];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      (\<=/* R i s \/ R (SUC i) s) \/
      \<=/* B i s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp3;
    end;
    now [branch3]
      assume \<=/* B i s [hyp4];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      (\<=/* R i s \/ R (SUC i) s) \/
      \<=/* B i s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp4;
    end;
    now [branch4]
      assume \<=/* B i s [hyp5];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      (\<=/* R i s \/ R (SUC i) s) \/
      \<=/* B i s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp5;
    end;
    now [branch5]
      assume R (SUC i) s [hyp6];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      (\<=/* R i s \/ R (SUC i) s) \/
      \<=/* B i s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp6;
    end;
    now [branch6]
      assume B (SUC i) s [hyp7];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      (\<=/* R i s \/ R (SUC i) s) \/
      \<=/* B i s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp7;
    end;
  qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
  /<=\* Q i s /\ Q (SUC i) s \/
  (\<=/* R i s \/ R (SUC i) s) \/
  \<=/* B i s \/
  B (SUC i) s
  ==> /<=\* Q i s /\ Q (SUC i) s \/
      ((\<=/* R i s \/ \<=/* B i s) \/ \<=/* B i s) \/
      R (SUC i) s \/
      B (SUC i) s [backward]
  proof
    now [branch7]
      assume /<=\* Q i s [hyp8];
      assume Q (SUC i) s [hyp9];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      ((\<=/* R i s \/ \<=/* B i s) \/ \<=/* B i s) \/
      R (SUC i) s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp8, hyp9;
    end;
    now [branch8]
      assume \<=/* R i s [hyp10];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      ((\<=/* R i s \/ \<=/* B i s) \/ \<=/* B i s) \/
      R (SUC i) s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp10;
    end;
    now [branch9]
      assume R (SUC i) s [hyp11];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      ((\<=/* R i s \/ \<=/* B i s) \/ \<=/* B i s) \/
      R (SUC i) s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp11;
    end;
    now [branch10]
      assume \<=/* B i s [hyp12];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      ((\<=/* R i s \/ \<=/* B i s) \/ \<=/* B i s) \/
      R (SUC i) s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp12;
    end;
    now [branch11]
      assume B (SUC i) s [hyp13];
      thus /<=\* Q i s /\ Q (SUC i) s \/
      ((\<=/* R i s \/ \<=/* B i s) \/ \<=/* B i s) \/
      R (SUC i) s \/
      B (SUC i) s by ASM_REWRITE_TAC [], hyp13;
    end;
  qed by REPEAT STRIP_TAC, branch7, branch8, branch9, branch10, branch11;
  /<=\* Q i s /\ Q (SUC i) s \/
  ((\<=/* R i s \/ \<=/* B i s) \/ \<=/* B i s) \/
  R (SUC i) s \/
  B (SUC i) s <=>
  /<=\* Q i s /\ Q (SUC i) s \/
  (\<=/* R i s \/ R (SUC i) s) \/
  \<=/* B i s \/
  B (SUC i) s [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [OR_def; AND_LE_N_def; OR_LE_N_def; AND_def], sufficient;
|miz})));;

let LEADSTO_cor16 = prove_thm
  ("LEADSTO_cor16",
   (`!(P:num->('a->bool)) Q R B st Pr.
      (!i. ((P i) LEADSTO ((Q i) \/* (R i)))(CONS st Pr)) /\
        (!i. ((Q i) UNLESS (B i))(CONS st Pr)) ==>
          (!i. ((/<=\* P i) LEADSTO
              ((/<=\* Q i) \/* (( \<=/*  R i) \/* ( \<=/*  B i)))) (CONS st Pr))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_leadsto.ml:4419:4:LEADSTO_cor16:0", {miz|!(P:num->'a->bool) Q R B st Pr. ((forall i. (P i LEADSTO Q i \/* R i) (CONS st Pr)) /\
(forall i. (Q i UNLESS B i) (CONS st Pr))
==> (forall i.
         (/<=\* P i LEADSTO /<=\* Q i \/* \<=/* R i \/* \<=/* B i)
         (CONS st Pr)))
proof
  let P Q R B be num->'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  assume (forall i. (P i LEADSTO Q i \/* R i) (CONS st Pr)) /\
  (forall i. (Q i UNLESS B i) (CONS st Pr)) [hyp];
  forall i. (P i LEADSTO Q i \/* R i) (CONS st Pr) [part] by MESON_TAC, hyp;
  forall i. (Q i UNLESS B i) (CONS st Pr) [part2] by MESON_TAC, hyp;
  (/<=\* P 0 LEADSTO /<=\* Q 0 \/* \<=/* R 0 \/* \<=/* B 0) (CONS st Pr) [base]
  proof
    forall s. (Q 0 \/* R 0) s ==> (Q 0 \/* R 0 \/* B 0) s [fact] by MATCH_ACCEPT_TAC (ONCE_REWRITE_RULE [OR_ASSOC_lemma]
         (SPECL
            [`((Q:num->('a->bool))0) \/* (R 0)`;
            `((B:num->('a->bool))0)`] OR_IMPLY_WEAK_lemma));
    (P 0 LEADSTO Q 0 \/* R 0 \/* B 0) (CONS st Pr) [sufficient] by then_
      (ASSUME_TAC
         (SPEC `0`
            (ASSUME
               `!i.(((P:num->('a->bool))i) LEADSTO ((Q i) \/* (R i)))(CONS st Pr)`)))
      (IMP_RES_TAC
         (SPECL
            [`(P:num->('a->bool)) 0`;
            `(Q:num->('a->bool)) 0 \/* R 0`;
            `(Q:num->('a->bool)) 0 \/* R 0 \/* B 0`] LEADSTO_cor9)), part, part2, fact;
  qed by ASM_REWRITE_TAC [AND_LE_N_def; OR_LE_N_def], part, part2, sufficient;
  now [step]
    let i be num;
    assume (/<=\* P i LEADSTO /<=\* Q i \/* \<=/* R i \/* \<=/* B i) (CONS st Pr) [hyp2];
    thus (/<=\* P (SUC i) LEADSTO
     /<=\* Q (SUC i) \/* \<=/* R (SUC i) \/* \<=/* B (SUC i))
    (CONS st Pr)
    proof
      (P (SUC i) LEADSTO Q (SUC i) \/* R (SUC i)) (CONS st Pr) [fact2] by MATCH_ACCEPT_TAC (SPEC `SUC i`
           (ASSUME
              `!i.(((P:num->('a->bool))i) LEADSTO ((Q i) \/* (R i)))(CONS st Pr)`)), part;
      (Q (SUC i) UNLESS B (SUC i)) (CONS st Pr) [fact3] by MATCH_ACCEPT_TAC (SPEC `SUC i`
           (ASSUME
              `!i. (((Q:num->('a->bool)) i) UNLESS (B i))(CONS st Pr)`)), part2;
      (/<=\* Q i UNLESS \<=/* B i) (CONS st Pr) [fact4] by MATCH_ACCEPT_TAC (SPEC `i:num`
           (UNDISCH_ALL
              (SPECL
                 [`Q:num->('a->bool)`;
                 `B:num->('a->bool)`;
                 `CONS st Pr:('a->'a)list`] UNLESS_cor16))), part2;
    qed by ACCEPT_TAC
      (REWRITE_RULE
         [ONCE_REWRITE_RULE [ETA_AX]
            (MK_ABS (GEN `s:'a` (SPEC_ALL LEADSTO_cor16_lemma1)))]
         (REWRITE_RULE [SYM (SPEC_ALL (CONJUNCT2 AND_LE_N_def))]
            (REWRITE_RULE
               [ASSUME
                  `((/<=\* (P:num->'a->bool) i) LEADSTO
                     ((/<=\* Q i) \/* (( \<=/*  R i) \/* ( \<=/*  B i))))(CONS st Pr)`;
               ASSUME
                 `(((P:num->'a->bool)(SUC i)) LEADSTO ((Q(SUC i)) \/* (R(SUC i))))
                     (CONS st Pr)`;
               ASSUME
                 `(((Q:num->'a->bool)(SUC i)) UNLESS (B(SUC i)))(CONS st Pr)`;
               ASSUME
                 `((/<=\* (Q:num->'a->bool) i) UNLESS ( \<=/*  B i))(CONS st Pr)`]
               (SPECL
                  [`/<=\* (P:num->('a->bool))i`;
                  `/<=\* (Q:num->('a->bool))i`;
                  `( \<=/*  (R:num->('a->bool))i) \/* ( \<=/*  (B:num->('a->bool))i)`;
                  ` \<=/*  (B:num->('a->bool))i`;
                  `(P:num->('a->bool))(SUC i)`;
                  `(Q:num->('a->bool))(SUC i)`;
                  `(R:num->('a->bool))(SUC i)`;
                  `(B:num->('a->bool))(SUC i)`;
                  `st:'a->'a`;
                  `Pr:('a->'a)list`] LEADSTO_cor15)))), part, part2, hyp2, fact2, fact3, fact4;
  end;
qed by INDUCT_TAC, base, step;
|miz})));;

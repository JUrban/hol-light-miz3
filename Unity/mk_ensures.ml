(*---------------------------------------------------------------------------*)
(*
   File:         mk_ensures.sml

   Description:  This file defines ENSURES and the theorems and corrollaries
                 described in [CM88].

   Author:       (c) Copyright 1989-2008 by Flemming Andersen
   Date:         June 29, 1989
   Last Update:  December 30, 2007
*)
(*---------------------------------------------------------------------------*)

(*---------------------------------------------------------------------------*)
(* The definition of ENSURES is based on the definition:

      p ensures q in Pr = <p unless q in Pr /\ (?s in Pr: {p /\ ~q} s {q})>

  where p and q are state dependent first order logic predicates and s
  in the program Pr are conditionally enabled statements transforming
  a state into a new state. ENSURES then requires safety and the
  existance of at least one state transition statement s which makes q
  valid.
*)

let EXIST_TRANSITION_term =
   `(!p q. EXIST_TRANSITION (p:'a->bool) q []         <=> F) /\
    (!p q. EXIST_TRANSITION p q (CONS (st:'a->'a) Pr) <=>
	  ((!s. (p s /\ ~q s) ==> q (st s)) \/ (EXIST_TRANSITION p q Pr)))`;;
let EXIST_TRANSITION = new_recursive_definition
    list_RECURSION EXIST_TRANSITION_term;;
parse_as_infix ( "EXIST_TRANSITION", (TL_FIX, "right") );;

let ENSURES = new_infix_definition
  ("ENSURES", "<=>",
   `!(p:'a->bool) q (Pr:('a->'a)list).
       ENSURES p q Pr = (((p UNLESS q) Pr) /\ ((p EXIST_TRANSITION q) Pr))`,
   TL_FIX);;

let ENSURES_STMT = new_infix_definition
  ("ENSURES_STMT", "<=>",
   `!(p:'a->bool) q (st:'a->'a).
        ENSURES_STMT p q st = (\s. p s /\ ~(q s) ==> q (st s))`,
   TL_FIX);;


(*-------------------------------------------------------------------------*)
(*
  Lemmas
*)
(*-------------------------------------------------------------------------*)

let ENSURES_lemma0 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q r st.
          ((!s. p s /\ ~q s ==> q (st s)) /\ (!s. q s ==> r s)) ==>
           (!s. p s /\ ~r s ==> r (st s))`)),
    (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:53:4:ENSURES_lemma0:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (st:'a->'a).
    (!(s:'a).
         (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
         ==> (q:'a->bool) ((st:'a->'a) (s:'a))) /\
    (!(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a))
    ==> (!(s:'a).
             (p:'a->bool) (s:'a) /\ ~(r:'a->bool) (s:'a)
             ==> (r:'a->bool) ((st:'a->'a) (s:'a))) [1]
proof
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (st:'a->'a) (s:'a).
      ~(r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (!(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a))
      ==> (!(s:'a).
               (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (q:'a->bool) ((st:'a->'a) (s:'a)))
      ==> (r:'a->bool) ((st:'a->'a) (s:'a)) [2]
  proof
    let p q r be 'a->bool;
    let st be 'a->'a;
    let s be 'a;
    assume ~(r:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
    assume !(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [5];
    assume !(s:'a).
               (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [6];
    (~(r:'a->bool) (s:'a) ==> ~(q:'a->bool) (s:'a))
    ==> (r:'a->bool) ((st:'a->'a) (s:'a)) [7]
    proof
      assume ~(r:'a->bool) (s:'a) ==> ~(q:'a->bool) (s:'a) [8];
      ((q:'a->bool) ((st:'a->'a) (s:'a))
       ==> (r:'a->bool) ((st:'a->'a) (s:'a)))
      ==> (r:'a->bool) ((st:'a->'a) (s:'a)) [9]
      proof
        assume (q:'a->bool) ((st:'a->'a) (s:'a))
               ==> (r:'a->bool) ((st:'a->'a) (s:'a)) [10];
        (q:'a->bool) ((st:'a->'a) (s:'a))
        ==> ~(q:'a->bool) (s:'a)
        ==> (r:'a->bool) ((st:'a->'a) (s:'a)) [11]
        proof
          assume (q:'a->bool) ((st:'a->'a) (s:'a)) [12];
          assume ~(q:'a->bool) (s:'a) [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (RES_TAC),6,5,4,3,8,10,13,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RES_TAC),6,5,4,3,8,10,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (SPEC (parse_term "(st:'a->'a) s")
     (ASSUME (parse_term "!s:'a. q s ==> r s")))),6,5,4,3,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC (CONTRAPOS (SPEC_ALL (ASSUME (parse_term "!s:'a. q s ==> r s"))))),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

set_goal([],
   (`!(p:'a->bool) p' q q' h.
     (!s. (p  UNLESS_STMT q)  h s)     ==>
     (!s. (p' UNLESS_STMT q') h s)     ==>
     (!s. p' s /\ ~q' s ==> q' (h s))  ==>
     (!s. (p /\* p') s /\ ~((p /\* q' \/* p' /\* q) \/* q /\* q') s) ==>
     (((p /\* q' \/* p' /\* q) \/* q /\* q') (h s))`)
);;

let ENSURES_lemma1 = TAC_PROOF
  (([],
    `!(p:'a->bool) p' q q' h.
      (!s. (p  UNLESS_STMT q)  h s)     ==>
      (!s. (p' UNLESS_STMT q') h s)     ==>
      (!s. p' s /\ ~q' s ==> q' (h s))  ==>
      (!s. (p /\* p') s /\ ~((p /\* q' \/* p' /\* q) \/* q /\* q') s
               ==> ((p /\* q' \/* p' /\* q) \/* q /\* q') (h s))`),
    (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:73:4:ENSURES_lemma1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(p' :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(h :'a->'a).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                (s :'a)))))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p' :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q' :'a->bool) (s :'a)))))
                 ((q' :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                  (((~) :bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q' :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))
                 ((h :'a->'a) (s :'a))))))))))))))))))) [1]
proof
  !(p:'a->bool) (p':'a->bool) (q:'a->bool) (q':'a->bool) (h:'a->'a).
      (!(s:'a).
           (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
           ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
               (q:'a->bool) ((h:'a->'a) (s:'a)))
      ==> (!(s:'a).
               (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
               ==> (p':'a->bool) ((h:'a->'a) (s:'a)) \/
                   (q':'a->bool) ((h:'a->'a) (s:'a)))
      ==> (!(s:'a).
               (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
               ==> (q':'a->bool) ((h:'a->'a) (s:'a)))
      ==> (!(s:'a).
               ((p:'a->bool) (s:'a) /\ (p':'a->bool) (s:'a)) /\
               ~(((p:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a) \/
                  (p':'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) \/
                 (q:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a))
               ==> ((p:'a->bool) ((h:'a->'a) (s:'a)) /\
                    (q':'a->bool) ((h:'a->'a) (s:'a)) \/
                    (p':'a->bool) ((h:'a->'a) (s:'a)) /\
                    (q:'a->bool) ((h:'a->'a) (s:'a))) \/
                   (q:'a->bool) ((h:'a->'a) (s:'a)) /\
                   (q':'a->bool) ((h:'a->'a) (s:'a))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS_STMT; AND_def; OR_def]),2;
|miz})));;

let ENSURES_lemma2 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q r st.
       (!s. p s /\ ~q s ==> q (st s)) ==>
         (!s. (p s \/ r s) /\ ~(q s \/ r s) ==> q (st s) \/ r (st s))`)),
     (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:85:4:ENSURES_lemma2:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (st:'a->'a).
    (!(s:'a).
         (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
         ==> (q:'a->bool) ((st:'a->'a) (s:'a)))
    ==> (!(s:'a).
             ((p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\
             ~((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))
             ==> (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                 (r:'a->bool) ((st:'a->'a) (s:'a))) [1]
proof
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (st:'a->'a) (s:'a).
      ~(r:'a->bool) (s:'a)
      ==> ~(q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (!(s:'a).
               (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (q:'a->bool) ((st:'a->'a) (s:'a)))
      ==> (q:'a->bool) ((st:'a->'a) (s:'a)) \/
          (r:'a->bool) ((st:'a->'a) (s:'a)) [2]
  proof
    let p q r be 'a->bool;
    let st be 'a->'a;
    let s be 'a;
    assume ~(r:'a->bool) (s:'a) [3];
    assume ~(q:'a->bool) (s:'a) [4];
    assume (p:'a->bool) (s:'a) [5];
    assume !(s:'a).
               (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [6];
    (q:'a->bool) ((st:'a->'a) (s:'a))
    ==> (q:'a->bool) ((st:'a->'a) (s:'a)) \/
        (r:'a->bool) ((st:'a->'a) (s:'a)) [7]
    proof
      assume (q:'a->bool) ((st:'a->'a) (s:'a)) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),6,5,4,3,7;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (st:'a->'a) (s:'a).
      ~(r:'a->bool) (s:'a)
      ==> ~(q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (!(s:'a).
               (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (q:'a->bool) ((st:'a->'a) (s:'a)))
      ==> (q:'a->bool) ((st:'a->'a) (s:'a)) \/
          (r:'a->bool) ((st:'a->'a) (s:'a)) [9]
  proof
    let p q r be 'a->bool;
    let st be 'a->'a;
    let s be 'a;
    assume ~(r:'a->bool) (s:'a) [10];
    assume ~(q:'a->bool) (s:'a) [11];
    assume (r:'a->bool) (s:'a) [12];
    assume !(s:'a).
               (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (RES_TAC),13,12,11,10;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (st:'a->'a).
      (!(s:'a).
           (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
           ==> (q:'a->bool) ((st:'a->'a) (s:'a)))
      ==> (!(s:'a).
               ((p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\
               ~(q:'a->bool) (s:'a) /\
               ~(r:'a->bool) (s:'a)
               ==> (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                   (r:'a->bool) ((st:'a->'a) (s:'a))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GEN_ALL (SYM (SPEC_ALL CONJ_ASSOC));
  SYM (SPEC_ALL DISJ_ASSOC);
  NOT_CLAUSES;
  DE_MORGAN_THM]),14;
|miz})));;

let ENSURES_lemma3 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q r Pr. (p ENSURES (q \/* r)) Pr ==>
              (((p /\* (Not q)) \/* (p /\* q)) ENSURES (q \/* r)) Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:95:4:ENSURES_lemma3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (Pr :('a->'a)list)))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (q :'a->bool))))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool))))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1] by REWRITE_TAC [AND_COMPL_OR_lemma];
|miz})));;

let ENSURES_lemma4 = TAC_PROOF
  (([],
    `!(p:'a->bool) q r (st:'a->'a).
         (!s. p s /\ ~q s ==> q (st s)) ==>
            (!s. (p \/* r) s /\ ~(q \/* r) s ==> (q \/* r) (st s))`),
    (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:101:4:ENSURES_lemma4:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)->bool)->bool)
       (\(st :'a->'a).
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (r :'a->bool)) (s :'a)))
              (((~) :bool->bool)
               (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool)) (s :'a)))))
            (((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool)) ((st :'a->'a) (s :'a))))))))))))))) [1]
proof
  let p q r be 'a->bool;
  let st be 'a->'a;
  (!(s:'a).
       (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
       ==> (q:'a->bool) ((st:'a->'a) (s:'a)))
  ==> (!(s:'a).
           ((p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\
           ~((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))
           ==> (q:'a->bool) ((st:'a->'a) (s:'a)) \/
               (r:'a->bool) ((st:'a->'a) (s:'a))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def]),2;
|miz})));;

(*---------------------------------------------------------------------------*)
(*
  Theorems about EXIST_TRANSITION
*)
(*---------------------------------------------------------------------------*)

(*
  EXIST_TRANSITION Consequence Weakening Theorem:

               p EXIST_TRANSITION q in Pr; q ==> r
              -------------------------------------
                   p EXIST_TRANSITION r in Pr
*)

let EXIST_TRANSITION_thm1 = prove_thm
 ("EXIST_TRANSITION_thm1",
  (`!(p:'a->bool) q r Pr.
     ((p EXIST_TRANSITION q) Pr /\ (!s. (q s) ==> (r s))) ==>
       ((p EXIST_TRANSITION r) Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:124:4:EXIST_TRANSITION_thm1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))))) [3]
    proof
      let r be 'a->bool;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
            ((r :'a->bool) (s :'a)))))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (r :'a->bool)) (NIL :('a->'a)list))) [4]
        by REWRITE_TAC [EXIST_TRANSITION];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                  ((r :'a->bool) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))))
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (h :'a->'a)) (t :('a->'a)list))))
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                 ((r :'a->bool) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))))))))) [5]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      ((q :'a->bool) (s :'a))) ((r :'a->bool) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))) [6];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
             ((r :'a->bool) (s :'a))))))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((r :'a->bool) (s :'a)))))
               ((r :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))))) [7]
        proof
          assume !(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [8];
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [9];
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((r :'a->bool) (s :'a)))))
                ((r :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)))) [10]
          proof
            assume ((((==>) :bool->bool->bool)
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (t :('a->'a)list)))
                    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))) [11];
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((r :'a->bool) (s :'a)))))
                 ((r :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))) [12] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC
  [REWRITE_RULE
     [ASSUME (parse_term "!s:'a. p s /\\ ~q s ==> q (h s)");
     ASSUME (parse_term "!s:'a. q s ==> r s")]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "r:'a->bool";
        parse_term "h:'a->'a"] ENSURES_lemma0)]),6,9,8,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,8,11,12;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),6,9,8,10;
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
             ((r :'a->bool) (s :'a))))))
         ((((==>) :bool->bool->bool)
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((r :'a->bool) (s :'a)))))
               ((r :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))))) [13]
        proof
          assume !(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [14];
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [15];
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((r :'a->bool) (s :'a)))))
                ((r :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)))) [16]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)) [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,15,14,17;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),6,15,14,16;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((r :'a->bool) (s :'a)))))
              ((r :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)))) [18]
          by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),6,7,13;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXIST_TRANSITION]),6,18;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

(*
  Impossibility EXIST_TRANSITION Theorem:

               p EXIST_TRANSITION false in Pr
              --------------------------------
                          ~p
*)
let EXIST_TRANSITION_thm2 = prove_thm
  ("EXIST_TRANSITION_thm2",
   (`!(p:'a->bool) Pr.
     ((p EXIST_TRANSITION False) Pr) ==> !s. (Not p) s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:146:4:EXIST_TRANSITION_thm2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list)))
     (((!) :('a->bool)->bool)
      (\(s :'a). (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))))))) [1]
proof
  let p be 'a->bool;
  ((((==>) :bool->bool->bool)
    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (False :'a->bool)) (NIL :('a->'a)list)))
   (((!) :('a->bool)->bool)
    (\(s :'a). (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))) [2]
    by REWRITE_TAC [EXIST_TRANSITION; NOT_def1];
  (((!) :(('a->'a)->bool)->bool)
   (\(h :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(t :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))))
       ((((==>) :bool->bool->bool)
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
           (t :('a->'a)list))))
        (((!) :('a->bool)->bool)
         (\(s :'a).
          (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))))))) [3]
  proof
    let h be 'a->'a;
    let t be ('a->'a)list;
    assume ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
            (((!) :('a->bool)->bool)
             (\(s :'a).
              (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))) [4];
    (!(s:'a).
         (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
         ==> (False:'a->bool) ((h:'a->'a) (s:'a)))
    ==> (!(s:'a). ~(p:'a->bool) (s:'a)) [5]
    proof
      assume !(s:'a).
                 (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
                 ==> (False:'a->bool) ((h:'a->'a) (s:'a)) [6];
      (!(s:'a).
           (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
           ==> (False:'a->bool) ((h:'a->'a) (s:'a)))
      ==> (!(s:'a). ~(p:'a->bool) (s:'a)) [7]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FALSE_def]),4;
      !(s:'a). ~(p:'a->bool) (s:'a) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!s:'a. ((p:'a->bool) s) /\\ ~(False s)\n                          ==> (False ((h:'a->'a) s))")),4,6,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),4,6,8;
    ((((==>) :bool->bool->bool)
      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
     (((!) :('a->bool)->bool)
      (\(s :'a). (((~) :bool->bool) ((p :'a->bool) (s :'a)))))) [9]
    proof
      assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [10];
      (!(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a))
      ==> (!(s:'a). ~(p:'a->bool) (s:'a)) [11]
      proof
        assume !(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a) [12];
        (!(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a))
        ==> (!(s:'a). ~(p:'a->bool) (s:'a)) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [NOT_def1]),4,10;
        !(s:'a). ~(p:'a->bool) (s:'a) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "!s:'a. (Not (p:'a->bool)) s")),4,10,12,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,12,14;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),4,10,11;
    ((((==>) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
           ((False :'a->bool) ((h :'a->'a) (s :'a)))))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list))))
     (((!) :('a->bool)->bool)
      (\(s :'a). (((~) :bool->bool) ((p :'a->bool) (s :'a)))))) [15]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),4,5,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXIST_TRANSITION; NOT_def1]),4,15;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz})));;

(*
  Always EXIST_TRANSITION Theorem:

               false EXIST_TRANSITION p in Pr
*)
let EXIST_TRANSITION_thm3 = prove_thm
  ("EXIST_TRANSITION_thm3",
   (`!(p:'a->bool) st Pr. (False EXIST_TRANSITION p) (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:172:4:EXIST_TRANSITION_thm3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)->bool)->bool)
   (\(st :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (False :'a->bool)) (p :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))))))) [1]
proof
  let p be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
qed by REWRITE_TAC [EXIST_TRANSITION; FALSE_def];
|miz})));;

let EXIST_TRANSITION_thm4 = prove_thm
  ("EXIST_TRANSITION_thm4",
   (`!(p:'a->bool) q r Pr.
         (p EXIST_TRANSITION q) Pr ==>
            ((p \/* r) EXIST_TRANSITION (q \/* r)) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:178:4:EXIST_TRANSITION_thm4:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))) [3]
    proof
      let r be 'a->bool;
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (r :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (NIL :('a->'a)list))) [4]
        by REWRITE_TAC [EXIST_TRANSITION];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (r :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list))))
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool)))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))))))))) [5]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list))) [6];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)) (s :'a)))
                (((~) :bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool)) (s :'a)))))
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (r :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (t :('a->'a)list)))) [7]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [8];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)) (s :'a)))
                 (((~) :bool->bool)
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool)) (s :'a)))))
               (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))) [9] by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [REWRITE_RULE
     [ASSUME (parse_term "!s:'a. (p:'a->bool) s /\\ ~q s ==> q (h s)")]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "r:'a->bool";
        parse_term "h:'a->'a"] ENSURES_lemma4)]),6,8;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,8,9;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)) (s :'a)))
                (((~) :bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool)) (s :'a)))))
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (r :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (t :('a->'a)list)))) [10]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [11];
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r :'a->bool)) (s :'a)))
                  (((~) :bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)) (s :'a)))))
                (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))) [12]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (r :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (r :'a->bool)))
                    (t :('a->'a)list)) [13];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,11,13;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,11,12;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)) (s :'a)))
                (((~) :bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool)) (s :'a)))))
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (r :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (t :('a->'a)list)))) [14]
          by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),6,7,10;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXIST_TRANSITION]),6,14;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let APPEND_lemma01 = TAC_PROOF
  (([],
   `!(l:('a)list). (APPEND l []) = l`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:194:4:APPEND_lemma01:0", {miz|!(l:('a)list).
    (APPEND:('a)list->('a)list->('a)list) (l:('a)list) [] =
    (l:('a)list) [1]
proof
  (APPEND:('a)list->('a)list->('a)list) [] [] = [] [2]
    by ASM_REWRITE_TAC [APPEND];
  !(h:'a) (t:('a)list).
      ((APPEND:('a)list->('a)list->('a)list) (t:('a)list) [] =
       (t:('a)list))
      ==> ((APPEND:('a)list->('a)list->('a)list)
           ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
           [] =
           (CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)) [3]
  proof
    let h be 'a;
    let t be ('a)list;
    assume (APPEND:('a)list->('a)list->('a)list) (t:('a)list) [] =
           (t:('a)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz})));;

let EXIST_TRANSITION_thm5 = prove_thm
  ("EXIST_TRANSITION_thm5",
   (`!(p:'a->bool) q st Pr.
       (!s. p s /\ ~q s ==> q (st s))
            ==> (p EXIST_TRANSITION q) (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:200:4:EXIST_TRANSITION_thm5:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))))))))))) [1]
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
       ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
   ((((\/) :bool->bool->bool)
     (((!) :('a->bool)->bool)
      (\(s :'a).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
        ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))) [2]
  proof
    assume !(s:'a).
               (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXIST_TRANSITION]),2;
|miz})));;

let APPEND_lemma02 = TAC_PROOF
  (([],
   `!st (l:('a)list).  (APPEND [st] l) = (CONS st l)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:210:4:APPEND_lemma02:0", {miz|!(st:'a) (l:('a)list).
    (APPEND:('a)list->('a)list->('a)list) [(st:'a)] (l:('a)list) =
    (CONS:'a->('a)list->('a)list) (st:'a) (l:('a)list) [1]
proof
  let st be 'a;
  (APPEND:('a)list->('a)list->('a)list) [(st:'a)] [] = [(st:'a)] [2]
    by REWRITE_TAC [APPEND];
  !(h:'a) (t:('a)list).
      ((APPEND:('a)list->('a)list->('a)list) [(st:'a)] (t:('a)list) =
       (CONS:'a->('a)list->('a)list) (st:'a) (t:('a)list))
      ==> ((APPEND:('a)list->('a)list->('a)list) [(st:'a)]
           ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)) =
           (CONS:'a->('a)list->('a)list) (st:'a)
           ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))) [3]
  proof
    let h be 'a;
    let t be ('a)list;
    assume (APPEND:('a)list->('a)list->('a)list) [(st:'a)] (t:('a)list) =
           (CONS:'a->('a)list->('a)list) (st:'a) (t:('a)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [APPEND]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz})));;

let APPEND_lemma03 = TAC_PROOF
  (([],
   `!st (l1:('a)list) l2.
       (APPEND (APPEND l1 [st]) l2) = (APPEND l1 (CONS st l2))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:217:4:APPEND_lemma03:0", {miz|!(st:'a) (l1:('a)list) (l2:('a)list).
    (APPEND:('a)list->('a)list->('a)list)
    ((APPEND:('a)list->('a)list->('a)list) (l1:('a)list) [(st:'a)])
    (l2:('a)list) =
    (APPEND:('a)list->('a)list->('a)list) (l1:('a)list)
    ((CONS:'a->('a)list->('a)list) (st:'a) (l2:('a)list)) [1]
proof
  let st be 'a;
  (APPEND:('a)list->('a)list->('a)list)
  ((APPEND:('a)list->('a)list->('a)list) [] [(st:'a)])
  [] =
  (APPEND:('a)list->('a)list->('a)list) [] [(st:'a)] [2]
    by REWRITE_TAC [APPEND];
  !(h:'a) (t:('a)list).
      ((APPEND:('a)list->('a)list->('a)list)
       ((APPEND:('a)list->('a)list->('a)list) [] [(st:'a)])
       (t:('a)list) =
       (APPEND:('a)list->('a)list->('a)list) []
       ((CONS:'a->('a)list->('a)list) (st:'a) (t:('a)list)))
      ==> ((APPEND:('a)list->('a)list->('a)list)
           ((APPEND:('a)list->('a)list->('a)list) [] [(st:'a)])
           ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)) =
           (APPEND:('a)list->('a)list->('a)list) []
           ((CONS:'a->('a)list->('a)list) (st:'a)
           ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)))) [3]
  proof
    let h be 'a;
    let t be ('a)list;
    assume (APPEND:('a)list->('a)list->('a)list)
           ((APPEND:('a)list->('a)list->('a)list) [] [(st:'a)])
           (t:('a)list) =
           (APPEND:('a)list->('a)list->('a)list) []
           ((CONS:'a->('a)list->('a)list) (st:'a) (t:('a)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [APPEND]),4;
  !(l2:('a)list).
      (APPEND:('a)list->('a)list->('a)list)
      ((APPEND:('a)list->('a)list->('a)list) [] [(st:'a)])
      (l2:('a)list) =
      (APPEND:('a)list->('a)list->('a)list) []
      ((CONS:'a->('a)list->('a)list) (st:'a) (l2:('a)list)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:'a) (t:('a)list).
      (!(l2:('a)list).
           (APPEND:('a)list->('a)list->('a)list)
           ((APPEND:('a)list->('a)list->('a)list) (t:('a)list)
           [(st:'a)])
           (l2:('a)list) =
           (APPEND:('a)list->('a)list->('a)list) (t:('a)list)
           ((CONS:'a->('a)list->('a)list) (st:'a) (l2:('a)list)))
      ==> (!(l2:('a)list).
               (APPEND:('a)list->('a)list->('a)list)
               ((APPEND:('a)list->('a)list->('a)list)
                ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
               [(st:'a)])
               (l2:('a)list) =
               (APPEND:('a)list->('a)list->('a)list)
               ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
               ((CONS:'a->('a)list->('a)list) (st:'a) (l2:('a)list))) [6]
  proof
    let h be 'a;
    let t be ('a)list;
    assume !(l2:('a)list).
               (APPEND:('a)list->('a)list->('a)list)
               ((APPEND:('a)list->('a)list->('a)list) (t:('a)list)
               [(st:'a)])
               (l2:('a)list) =
               (APPEND:('a)list->('a)list->('a)list) (t:('a)list)
               ((CONS:'a->('a)list->('a)list) (st:'a) (l2:('a)list)) [7];
    (CONS:'a->('a)list->('a)list) (h:'a)
    ((APPEND:('a)list->('a)list->('a)list)
     ((APPEND:('a)list->('a)list->('a)list) (t:('a)list) [(st:'a)])
    []) =
    (CONS:'a->('a)list->('a)list) (h:'a)
    ((APPEND:('a)list->('a)list->('a)list) (t:('a)list) [(st:'a)]) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND]),7;
    (APPEND:('a)list->('a)list->('a)list)
    ((APPEND:('a)list->('a)list->('a)list)
     ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
    [(st:'a)])
    [] =
    (APPEND:('a)list->('a)list->('a)list)
    ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
    [(st:'a)] [9] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND]),7,8;
    !(h':'a) (t':('a)list).
        ((APPEND:('a)list->('a)list->('a)list)
         ((APPEND:('a)list->('a)list->('a)list)
          ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
         [(st:'a)])
         (t':('a)list) =
         (APPEND:('a)list->('a)list->('a)list)
         ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
         ((CONS:'a->('a)list->('a)list) (st:'a) (t':('a)list)))
        ==> ((APPEND:('a)list->('a)list->('a)list)
             ((APPEND:('a)list->('a)list->('a)list)
              ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
             [(st:'a)])
             ((CONS:'a->('a)list->('a)list) (h':'a) (t':('a)list)) =
             (APPEND:('a)list->('a)list->('a)list)
             ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
             ((CONS:'a->('a)list->('a)list) (st:'a)
             ((CONS:'a->('a)list->('a)list) (h':'a) (t':('a)list)))) [10]
    proof
      let h' be 'a;
      let t' be ('a)list;
      assume (APPEND:('a)list->('a)list->('a)list)
             ((APPEND:('a)list->('a)list->('a)list)
              ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
             [(st:'a)])
             (t':('a)list) =
             (APPEND:('a)list->('a)list->('a)list)
             ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
             ((CONS:'a->('a)list->('a)list) (st:'a) (t':('a)list)) [11];
      (CONS:'a->('a)list->('a)list) (h:'a)
      ((APPEND:('a)list->('a)list->('a)list)
       ((APPEND:('a)list->('a)list->('a)list) (t:('a)list) [(st:'a)])
      ((CONS:'a->('a)list->('a)list) (h':'a) (t':('a)list))) =
      (CONS:'a->('a)list->('a)list) (h:'a)
      ((APPEND:('a)list->('a)list->('a)list) (t:('a)list)
      ((CONS:'a->('a)list->('a)list) (st:'a)
      ((CONS:'a->('a)list->('a)list) (h':'a) (t':('a)list)))) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [APPEND]),7,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [APPEND]),7,11,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,9,10;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz})));;

let APPEND_lemma04 = TAC_PROOF
  (([],
   `!st (l1:('a)list) l2.
       (APPEND (CONS st l1) l2) = (CONS st (APPEND l1 l2))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:229:4:APPEND_lemma04:0", {miz|!(st:'a) (l1:('a)list) (l2:('a)list).
    (APPEND:('a)list->('a)list->('a)list)
    ((CONS:'a->('a)list->('a)list) (st:'a) (l1:('a)list))
    (l2:('a)list) =
    (CONS:'a->('a)list->('a)list) (st:'a)
    ((APPEND:('a)list->('a)list->('a)list) (l1:('a)list) (l2:('a)list)) [1]
proof
  let st be 'a;
  (APPEND:('a)list->('a)list->('a)list) [(st:'a)] [] =
  (CONS:'a->('a)list->('a)list) (st:'a)
  ((APPEND:('a)list->('a)list->('a)list) [] []) [2]
    by REWRITE_TAC [APPEND];
  !(h:'a) (t:('a)list).
      ((APPEND:('a)list->('a)list->('a)list) [(st:'a)] (t:('a)list) =
       (CONS:'a->('a)list->('a)list) (st:'a)
       ((APPEND:('a)list->('a)list->('a)list) [] (t:('a)list)))
      ==> ((APPEND:('a)list->('a)list->('a)list) [(st:'a)]
           ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)) =
           (CONS:'a->('a)list->('a)list) (st:'a)
           ((APPEND:('a)list->('a)list->('a)list) []
           ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)))) [3]
  proof
    let h be 'a;
    let t be ('a)list;
    assume (APPEND:('a)list->('a)list->('a)list) [(st:'a)] (t:('a)list) =
           (CONS:'a->('a)list->('a)list) (st:'a)
           ((APPEND:('a)list->('a)list->('a)list) [] (t:('a)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [APPEND]),4;
  !(l2:('a)list).
      (APPEND:('a)list->('a)list->('a)list) [(st:'a)] (l2:('a)list) =
      (CONS:'a->('a)list->('a)list) (st:'a)
      ((APPEND:('a)list->('a)list->('a)list) [] (l2:('a)list)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:'a) (t:('a)list).
      (!(l2:('a)list).
           (APPEND:('a)list->('a)list->('a)list)
           ((CONS:'a->('a)list->('a)list) (st:'a) (t:('a)list))
           (l2:('a)list) =
           (CONS:'a->('a)list->('a)list) (st:'a)
           ((APPEND:('a)list->('a)list->('a)list) (t:('a)list)
           (l2:('a)list)))
      ==> (!(l2:('a)list).
               (APPEND:('a)list->('a)list->('a)list)
               ((CONS:'a->('a)list->('a)list) (st:'a)
               ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)))
               (l2:('a)list) =
               (CONS:'a->('a)list->('a)list) (st:'a)
               ((APPEND:('a)list->('a)list->('a)list)
                ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
               (l2:('a)list))) [6]
  proof
    let h be 'a;
    let t be ('a)list;
    assume !(l2:('a)list).
               (APPEND:('a)list->('a)list->('a)list)
               ((CONS:'a->('a)list->('a)list) (st:'a) (t:('a)list))
               (l2:('a)list) =
               (CONS:'a->('a)list->('a)list) (st:'a)
               ((APPEND:('a)list->('a)list->('a)list) (t:('a)list)
               (l2:('a)list)) [7];
    (APPEND:('a)list->('a)list->('a)list)
    ((CONS:'a->('a)list->('a)list) (st:'a)
    ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)))
    [] =
    (CONS:'a->('a)list->('a)list) (st:'a)
    ((APPEND:('a)list->('a)list->('a)list)
     ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
    []) [8] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [APPEND]),7;
    !(h':'a) (t':('a)list).
        ((APPEND:('a)list->('a)list->('a)list)
         ((CONS:'a->('a)list->('a)list) (st:'a)
         ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)))
         (t':('a)list) =
         (CONS:'a->('a)list->('a)list) (st:'a)
         ((APPEND:('a)list->('a)list->('a)list)
          ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
         (t':('a)list)))
        ==> ((APPEND:('a)list->('a)list->('a)list)
             ((CONS:'a->('a)list->('a)list) (st:'a)
             ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)))
             ((CONS:'a->('a)list->('a)list) (h':'a) (t':('a)list)) =
             (CONS:'a->('a)list->('a)list) (st:'a)
             ((APPEND:('a)list->('a)list->('a)list)
              ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
             ((CONS:'a->('a)list->('a)list) (h':'a) (t':('a)list)))) [9]
    proof
      let h' be 'a;
      let t' be ('a)list;
      assume (APPEND:('a)list->('a)list->('a)list)
             ((CONS:'a->('a)list->('a)list) (st:'a)
             ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list)))
             (t':('a)list) =
             (CONS:'a->('a)list->('a)list) (st:'a)
             ((APPEND:('a)list->('a)list->('a)list)
              ((CONS:'a->('a)list->('a)list) (h:'a) (t:('a)list))
             (t':('a)list)) [10];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [APPEND]),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz})));;

let EXIST_TRANSITION_thm6 = prove_thm
  ("EXIST_TRANSITION_thm6",
   (`!(p:'a->bool) q st Pr1 Pr2.
       (!s. p s /\ ~q s ==> q (st s))
            ==> (p EXIST_TRANSITION q) (APPEND Pr1 (CONS st Pr2))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:241:4:EXIST_TRANSITION_thm6:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr1 :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr2 :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr1 :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr2 :('a->'a)list))))))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr1 :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr2 :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr1 :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr2 :('a->'a)list))))))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr1 :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr2 :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (Pr1 :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (Pr2 :('a->'a)list))))))))))) [3]
    proof
      let st be 'a->'a;
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
           ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (NIL :('a->'a)list))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (NIL :('a->'a)list))))) [4]
        by REWRITE_TAC [EXIST_TRANSITION; APPEND];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (NIL :('a->'a)list))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (t :('a->'a)list))))))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (NIL :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))))))))))) [5]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((p :'a->bool) (s :'a)))
                      (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                    ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (NIL :('a->'a)list))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (t :('a->'a)list))))) [6];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [7]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [8];
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (NIL :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (t :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [9]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                      (NIL :('a->'a)list))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (t :('a->'a)list)))) [10];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,8,10;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXIST_TRANSITION; APPEND]),6,7;
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr2 :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (NIL :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr2 :('a->'a)list))))))) [11]
        by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :(('a->'a)list->bool)->bool)
             (\(Pr2 :('a->'a)list).
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                   ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (t :('a->'a)list))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (Pr2 :('a->'a)list))))))))
           (((!) :(('a->'a)list->bool)->bool)
            (\(Pr2 :('a->'a)list).
             ((((==>) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                    (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                  ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (h :'a->'a)) (t :('a->'a)list)))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr2 :('a->'a)list)))))))))))) [12]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume (((!) :(('a->'a)list->bool)->bool)
                (\(Pr2 :('a->'a)list).
                 ((((==>) :bool->bool->bool)
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((p :'a->bool) (s :'a)))
                        (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                      ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
                  (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (Pr2 :('a->'a)list))))))) [13];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (NIL :('a->'a)list)))))) [14]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [15];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->'a)list->bool)->bool)
             (\(Pr2 :('a->'a)list).
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (Pr2 :('a->'a)list)))))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (NIL :('a->'a)list)))))) [16]
          proof
            assume (((!) :(('a->'a)list->bool)->bool)
                    (\(Pr2 :('a->'a)list).
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                        (t :('a->'a)list))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (Pr2 :('a->'a)list)))))) [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),13,15,17;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),13,15,16;
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list)))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (NIL :('a->'a)list))))) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXIST_TRANSITION; APPEND]),13,14;
        (((!) :(('a->'a)->bool)->bool)
         (\(h' :'a->'a).
          (((!) :(('a->'a)list->bool)->bool)
           (\(t' :('a->'a)list).
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                   ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list)))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (t' :('a->'a)list))))))
             ((((==>) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                    (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                  ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (h :'a->'a)) (t :('a->'a)list)))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (h' :'a->'a)) (t' :('a->'a)list))))))))))) [19]
        proof
          let h' be 'a->'a;
          let t' be ('a->'a)list;
          assume ((((==>) :bool->bool->bool)
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((p :'a->bool) (s :'a)))
                        (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                      ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
                  (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (h :'a->'a)) (t :('a->'a)list)))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (t' :('a->'a)list))))) [20];
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h' :'a->'a)) (t' :('a->'a)list))))))) [21]
          proof
            assume !(s:'a).
                       (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                       ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [22];
            ((((==>) :bool->bool->bool)
              (((!) :(('a->'a)list->bool)->bool)
               (\(Pr2 :('a->'a)list).
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr2 :('a->'a)list)))))))
             ((((==>) :bool->bool->bool)
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list)))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (t' :('a->'a)list)))))
              ((((\/) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                   ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (t :('a->'a)list))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h' :'a->'a)) (t' :('a->'a)list)))))))) [23]
            proof
              assume (((!) :(('a->'a)list->bool)->bool)
                      (\(Pr2 :('a->'a)list).
                       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool)) (q :'a->bool))
                        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                          (t :('a->'a)list))
                         (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                           (st :'a->'a)) (Pr2 :('a->'a)list)))))) [24];
              assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                        (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                          (h :'a->'a)) (t :('a->'a)list)))
                       (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                         (st :'a->'a)) (t' :('a->'a)list)))) [25];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),13,20,22,25,24;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),13,20,22,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXIST_TRANSITION; APPEND]),13,20,21;
      qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),13,18,19;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),11,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let EXIST_TRANSITION_thm7 = prove_thm
  ("EXIST_TRANSITION_thm7",
   (`!(p:'a->bool) q FPr GPr.
     (p EXIST_TRANSITION q) FPr
              ==> (p EXIST_TRANSITION q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:254:4:EXIST_TRANSITION_thm7:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))) [2]
  proof
    let q be 'a->bool;
    ((((==>) :bool->bool->bool)
      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (NIL :('a->'a)list)) (NIL :('a->'a)list)))) [3]
      by REWRITE_TAC [EXIST_TRANSITION; APPEND];
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (NIL :('a->'a)list)) (t :('a->'a)list)))))
         ((((==>) :bool->bool->bool)
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (NIL :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list)))))))))) [4]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume ((((==>) :bool->bool->bool)
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (NIL :('a->'a)list)) (t :('a->'a)list)))) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EXIST_TRANSITION; APPEND]),5;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (NIL :('a->'a)list)) (GPr :('a->'a)list)))))) [6]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))))
         (((!) :(('a->'a)list->bool)->bool)
          (\(GPr :('a->'a)list).
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))) (GPr :('a->'a)list))))))))))) [7]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume (((!) :(('a->'a)list->bool)->bool)
              (\(GPr :('a->'a)list).
               ((((==>) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list)) (GPr :('a->'a)list)))))) [8];
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
           ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
       ((((\/) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
            ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (t :('a->'a)list)) (NIL :('a->'a)list))))) [9]
      proof
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                   ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [10];
        ((((\/) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (t :('a->'a)list)) (NIL :('a->'a)list)))) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),8,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),8,10,11;
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
       ((((\/) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
            ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (t :('a->'a)list)) (NIL :('a->'a)list))))) [12]
      proof
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [13];
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (NIL :('a->'a)list))))) [14]
        proof
          assume (((!) :(('a->'a)list->bool)->bool)
                  (\(GPr :('a->'a)list).
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                      (t :('a->'a)list)) (GPr :('a->'a)list))))) [15];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),8,13,15;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),8,13,14;
      ((((==>) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
       ((((\/) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
            ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (t :('a->'a)list)) (NIL :('a->'a)list))))) [16]
        by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),8,9,12;
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
          (t :('a->'a)list))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
           (t :('a->'a)list))) (NIL :('a->'a)list)))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXIST_TRANSITION; APPEND]),8,16;
      (((!) :(('a->'a)->bool)->bool)
       (\(h' :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t' :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (h :'a->'a)) (t :('a->'a)list))) (t' :('a->'a)list)))))
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list)))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h' :'a->'a)) (t' :('a->'a)list)))))))))) [18]
      proof
        let h' be 'a->'a;
        let t' be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (h :'a->'a)) (t :('a->'a)list)))
                  (t' :('a->'a)list)))) [19];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (h' :'a->'a)) (t' :('a->'a)list)))))) [20]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [21];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h' :'a->'a)) (t' :('a->'a)list))))) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),8,19,21;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),8,19,21,22;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (h' :'a->'a)) (t' :('a->'a)list)))))) [23]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [24];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->'a)list->bool)->bool)
             (\(GPr :('a->'a)list).
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (GPr :('a->'a)list))))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h' :'a->'a)) (t' :('a->'a)list)))))) [25]
          proof
            assume (((!) :(('a->'a)list->bool)->bool)
                    (\(GPr :('a->'a)list).
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                        (t :('a->'a)list)) (GPr :('a->'a)list))))) [26];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),8,19,24,26;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),8,19,24,25;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (h' :'a->'a)) (t' :('a->'a)list)))))) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),8,19,20,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXIST_TRANSITION; APPEND]),8,19,27;
    qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),8,17,18;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let EXIST_TRANSITION_thm8 = prove_thm
  ("EXIST_TRANSITION_thm8",
   (`!(p:'a->bool) q FPr GPr.
     (p EXIST_TRANSITION q) FPr
              ==> (p EXIST_TRANSITION q) (APPEND GPr FPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:267:4:EXIST_TRANSITION_thm8:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (FPr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))) [2]
  proof
    let q be 'a->bool;
    ((((==>) :bool->bool->bool)
      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool))
      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
        (NIL :('a->'a)list)) (NIL :('a->'a)list)))) [3]
      by REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND];
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (NIL :('a->'a)list)))))
         ((((==>) :bool->bool->bool)
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))) (NIL :('a->'a)list))))))))) [4]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume ((((==>) :bool->bool->bool)
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (NIL :('a->'a)list)))) [5];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),5;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (GPr :('a->'a)list)) (NIL :('a->'a)list)))))) [6]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (GPr :('a->'a)list)) (t :('a->'a)list)))))))
         (((!) :(('a->'a)list->bool)->bool)
          (\(GPr :('a->'a)list).
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (GPr :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list)))))))))))) [7]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume (((!) :(('a->'a)list->bool)->bool)
              (\(GPr :('a->'a)list).
               ((((==>) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (GPr :('a->'a)list)) (t :('a->'a)list)))))) [8];
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
          (t :('a->'a)list))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (NIL :('a->'a)list))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
          (t :('a->'a)list))))) [9]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),8;
      (((!) :(('a->'a)->bool)->bool)
       (\(h' :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t' :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t' :('a->'a)list))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))))))
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h' :'a->'a)) (t' :('a->'a)list)))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list)))))))))) [10]
      proof
        let h' be 'a->'a;
        let t' be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t' :('a->'a)list))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list))))) [11];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h' :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t' :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list)))))) [12]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [13];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h' :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t' :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))))) [14] by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "h:'a->'a";
        parse_term "t':('a->'a)list";
        parse_term "t:('a->'a)list"] EXIST_TRANSITION_thm6)]),8,11,13;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),8,11,13,14;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h' :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t' :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list)))))) [15]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [16];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->'a)list->bool)->bool)
             (\(GPr :('a->'a)list).
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (GPr :('a->'a)list)) (t :('a->'a)list))))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h' :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t' :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list)))))) [17]
          proof
            assume (((!) :(('a->'a)list->bool)->bool)
                    (\(GPr :('a->'a)list).
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                        (GPr :('a->'a)list)) (t :('a->'a)list))))) [18];
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((h' :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t' :('a->'a)list))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))))) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC
  [REWRITE_RULE [APPEND_lemma03]
     (SPECL [parse_term "(APPEND (t':('a->'a)list) [h])"]
        (ASSUME
           (parse_term
              "!GPr:('a->'a)list. (p EXIST_TRANSITION q) (APPEND GPr t)")))]),8,11,16,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),8,11,16,18,19;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),8,11,16,17;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h' :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t' :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list)))))) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),8,11,12,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),8,11,20;
    qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),8,9,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let EXIST_TRANSITION_thm9 = prove_thm
  ("EXIST_TRANSITION_thm9",
   (`!(p:'a->bool) q st FPr GPr.
     (p EXIST_TRANSITION q) (APPEND FPr GPr)
              ==> (p EXIST_TRANSITION q) (APPEND FPr (CONS st GPr))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:289:4:EXIST_TRANSITION_thm9:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (GPr :('a->'a)list))))))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (GPr :('a->'a)list))))))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(FPr :('a->'a)list).
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (GPr :('a->'a)list))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (GPr :('a->'a)list))))))))))) [3]
    proof
      let st be 'a->'a;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)))))) [4]
      proof
        let GPr be ('a->'a)list;
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list)) [5];
        ((((\/) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (GPr :('a->'a)list))) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),5;
      qed by MIZ3_HOL_BRANCHES [""] 1 (RES_TAC),5,6;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (NIL :('a->'a)list)) (GPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (NIL :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (GPr :('a->'a)list))))))) [7]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),4;
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :(('a->'a)list->bool)->bool)
             (\(GPr :('a->'a)list).
              ((((==>) :bool->bool->bool)
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list)) (GPr :('a->'a)list))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (t :('a->'a)list))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (GPr :('a->'a)list))))))))
           (((!) :(('a->'a)list->bool)->bool)
            (\(GPr :('a->'a)list).
             ((((==>) :bool->bool->bool)
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list)))
                 (GPr :('a->'a)list))))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (h :'a->'a)) (t :('a->'a)list)))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (GPr :('a->'a)list)))))))))))) [8]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume (((!) :(('a->'a)list->bool)->bool)
                (\(GPr :('a->'a)list).
                 ((((==>) :bool->bool->bool)
                   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                      (t :('a->'a)list)) (GPr :('a->'a)list))))
                  (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool))
                   (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                     (t :('a->'a)list))
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (GPr :('a->'a)list))))))) [9];
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (GPr :('a->'a)list)))))))) [10]
        proof
          let GPr be ('a->'a)list;
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [11];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (GPr :('a->'a)list))))) [12]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),9,11;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),9,11,12;
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list)) (GPr :('a->'a)list))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (GPr :('a->'a)list)))))))) [13]
        proof
          let GPr be ('a->'a)list;
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (GPr :('a->'a)list))) [14];
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (GPr :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (GPr :('a->'a)list)))))) [15]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                      (t :('a->'a)list))
                     (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                       (st :'a->'a)) (GPr :('a->'a)list)))) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),9,14,16;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),9,14,15;
        (((!) :(('a->'a)list->bool)->bool)
         (\(GPr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list)) (GPr :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (t :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (GPr :('a->'a)list)))))))) [17]
          by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),9,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),9,17;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let EXIST_TRANSITION_thm10 = prove_thm
  ("EXIST_TRANSITION_thm10",
   (`!(p:'a->bool) q st Pr.
       (p EXIST_TRANSITION q) Pr ==> (p EXIST_TRANSITION q) (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:301:4:EXIST_TRANSITION_thm10:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))))))) [3]
    proof
      let st be 'a->'a;
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
         (NIL :('a->'a)list)))) [4]
        by ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (t :('a->'a)list)))))
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list)))))))))) [5]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (t :('a->'a)list)))) [6];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [7]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [8];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,8;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [9]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [10];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,10;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [11]
          by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),6,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION]),6,11;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let EXIST_TRANSITION_thm11 = prove_thm
  ("EXIST_TRANSITION_thm11",
   (`!(p:'a->bool) q st Pr.
      (p EXIST_TRANSITION q) (APPEND [st] Pr) =
      (p EXIST_TRANSITION q) (APPEND  Pr [st])`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:311:4:EXIST_TRANSITION_thm11:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (NIL :('a->'a)list))) (Pr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (Pr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (NIL :('a->'a)list))))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (NIL :('a->'a)list))) (Pr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (Pr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (NIL :('a->'a)list))))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (NIL :('a->'a)list))) (Pr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (Pr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (NIL :('a->'a)list))))))))) [3]
    proof
      let st be 'a->'a;
      ((((=) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (NIL :('a->'a)list))) (NIL :('a->'a)list))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (NIL :('a->'a)list))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
          (NIL :('a->'a)list))))) [4]
        by ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((=) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (st :'a->'a)) (NIL :('a->'a)list)))
                (t :('a->'a)list))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (t :('a->'a)list))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (NIL :('a->'a)list))))))
           ((((=) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (st :'a->'a)) (NIL :('a->'a)list)))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list)))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list)))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (NIL :('a->'a)list)))))))))) [5]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume ((((=) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                      (st :'a->'a)) (NIL :('a->'a)list)))
                   (t :('a->'a)list))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (t :('a->'a)list))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (NIL :('a->'a)list))))) [6];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (NIL :('a->'a)list)))))) [7]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [8];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (t :('a->'a)list)))) [9]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EXIST_TRANSITION]),6,8;
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (NIL :('a->'a)list))))) [10]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REWRITE_RULE [APPEND_lemma02]
     (SYM
        (ASSUME
           (parse_term
              "(((p:'a->bool) EXIST_TRANSITION q) (APPEND [st] t)) <=>\n           ((p EXIST_TRANSITION q) (APPEND t [st]))")))]),6,8,9;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,8,10;
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (NIL :('a->'a)list)))))) [11]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [12];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (NIL :('a->'a)list))))) [13]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION]),6,12;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,12,13;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (NIL :('a->'a)list)))))) [14]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [15];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (t :('a->'a)list)))) [16] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "st:'a->'a";
        parse_term "t:('a->'a)list"] EXIST_TRANSITION_thm10)]),6,15;
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (NIL :('a->'a)list))))) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REWRITE_RULE [APPEND_lemma02]
     (SYM
        (ASSUME
           (parse_term
              "(((p:'a->bool) EXIST_TRANSITION q) (APPEND [st] t)) <=>\n           ((p EXIST_TRANSITION q) (APPEND t [st]))")))]),6,15,16;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,15,17;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (NIL :('a->'a)list)))))) [18]
          by MIZ3_HOL_BRANCHES [""] 3 (STRIP_TAC),6,7,11,14;
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [19]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [20];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))) [21]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION]),6,20;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,20,21;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (NIL :('a->'a)list)))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [22]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list))
                   (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                     (st :'a->'a)) (NIL :('a->'a)list)))) [23];
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (st :'a->'a)) (NIL :('a->'a)list))) (t :('a->'a)list))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [24]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                      (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                        (st :'a->'a)) (NIL :('a->'a)list)))
                     (t :('a->'a)list))) [25];
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
             ((((\/) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                    (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                  ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
              ((((\/) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                   ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [26]
            proof
              assume !(s:'a).
                         (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                         ==> (q:'a->bool) ((st:'a->'a) (s:'a)) [27];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,23,25,27;
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             ((((\/) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                    (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                  ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
              ((((\/) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                   ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [28]
            proof
              assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (t :('a->'a)list)) [29];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,23,25,29;
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                 ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
             ((((\/) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                    (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                  ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_ASSUME_TAC
  (REWRITE_RULE [APPEND_lemma02; EXIST_TRANSITION]
     (ASSUME (parse_term "((p:'a->bool) EXIST_TRANSITION q) (APPEND [st] t)")))),6,23,25,26,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION]),6,23,25,30;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,23,24;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (st :'a->'a)) (NIL :('a->'a)list))))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))) [31]
          by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),6,19,22;
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((st :'a->'a) (s :'a)))))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
              (st :'a->'a)) (NIL :('a->'a)list)))))) [32]
          by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,18,31;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION]),6,32;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let EXIST_TRANSITION_thm12a = prove_thm
  ("EXIST_TRANSITION_thm12a",
   (`!(p:'a->bool) q FPr GPr.
      (p EXIST_TRANSITION q) (APPEND FPr GPr) ==>
      (p EXIST_TRANSITION q) (APPEND GPr FPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:341:4:EXIST_TRANSITION_thm12a:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list)) (GPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list)) (FPr :('a->'a)list)))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->'a)list->bool)->bool)
     (\(GPr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (NIL :('a->'a)list)) (GPr :('a->'a)list))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (GPr :('a->'a)list)) (NIL :('a->'a)list)))))) [3]
      by ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION];
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :(('a->'a)list->bool)->bool)
           (\(GPr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (GPr :('a->'a)list))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (GPr :('a->'a)list)) (t :('a->'a)list)))))))
         (((!) :(('a->'a)list->bool)->bool)
          (\(GPr :('a->'a)list).
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (h :'a->'a)) (t :('a->'a)list))) (GPr :('a->'a)list))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (GPr :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list)))))))))))) [4]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume (((!) :(('a->'a)list->bool)->bool)
              (\(GPr :('a->'a)list).
               ((((==>) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (GPr :('a->'a)list))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (GPr :('a->'a)list)) (t :('a->'a)list)))))) [5];
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))))) [6]
      proof
        let GPr be ('a->'a)list;
        assume !(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                   ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [7];
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (GPr :('a->'a)list))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
           (t :('a->'a)list)))) [8] by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "h:'a->'a";
        parse_term "GPr:('a->'a)list";
        parse_term "t:('a->'a)list"] EXIST_TRANSITION_thm6)]),5,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),5,7,8;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (GPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))))) [9]
      proof
        let GPr be ('a->'a)list;
        assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                  (t :('a->'a)list)) (GPr :('a->'a)list))) [10];
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (GPr :('a->'a)list)) (t :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))) [11]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (GPr :('a->'a)list)) (t :('a->'a)list))) [12];
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (GPr :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list)))) [13] by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "h:'a->'a";
        parse_term "GPr:('a->'a)list";
        parse_term "t:('a->'a)list"] EXIST_TRANSITION_thm9)]),5,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),5,10,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),5,10,11;
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (GPr :('a->'a)list)))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (GPr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))))) [14]
        by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),5,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION]),5,14;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let EXIST_TRANSITION_thm12b = prove_thm
  ("EXIST_TRANSITION_thm12b",
   (`!(p:'a->bool) q FPr GPr.
      (p EXIST_TRANSITION q) (APPEND GPr FPr) ==>
      (p EXIST_TRANSITION q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:360:4:EXIST_TRANSITION_thm12b:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (GPr :('a->'a)list)) (FPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (GPr :('a->'a)list)) (FPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (GPr :('a->'a)list)) (FPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))) [3]
    proof
      let FPr be ('a->'a)list;
      ((((==>) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool))
         (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
           (NIL :('a->'a)list)) (FPr :('a->'a)list))))
       (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
          (FPr :('a->'a)list)) (NIL :('a->'a)list)))) [4]
        by ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool))
               (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                 (t :('a->'a)list)) (FPr :('a->'a)list))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (FPr :('a->'a)list)) (t :('a->'a)list)))))
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (h :'a->'a)) (t :('a->'a)list))) (FPr :('a->'a)list))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list)))))))))) [5]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (FPr :('a->'a)list))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool))
                 (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                   (FPr :('a->'a)list)) (t :('a->'a)list)))) [6];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))) [7]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [8];
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (FPr :('a->'a)list))
            (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
             (t :('a->'a)list)))) [9] by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "h:'a->'a";
        parse_term "FPr:('a->'a)list";
        parse_term "t:('a->'a)list"] EXIST_TRANSITION_thm6)]),6,8;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,8,9;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (t :('a->'a)list)) (FPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))) [10]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                    (t :('a->'a)list)) (FPr :('a->'a)list))) [11];
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list)) (t :('a->'a)list))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))))) [12]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool))
                    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
                      (FPr :('a->'a)list)) (t :('a->'a)list))) [13];
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool))
             (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
               (FPr :('a->'a)list))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list)))) [14] by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "h:'a->'a";
        parse_term "FPr:('a->'a)list";
        parse_term "t:('a->'a)list"] EXIST_TRANSITION_thm9)]),6,11,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [APPEND_lemma01; EXIST_TRANSITION; APPEND]),6,11,13,14;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),6,11,12;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (t :('a->'a)list)) (FPr :('a->'a)list)))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))) [15]
          by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),6,7,10;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [APPEND_lemma01; APPEND; EXIST_TRANSITION]),6,15;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let EXIST_TRANSITION_thm12 = prove_thm
  ("EXIST_TRANSITION_thm12",
   (`!(p:'a->bool) q FPr GPr.
      (p EXIST_TRANSITION q) (APPEND GPr FPr) =
      (p EXIST_TRANSITION q) (APPEND FPr GPr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:379:4:EXIST_TRANSITION_thm12:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(FPr :('a->'a)list).
      (((!) :(('a->'a)list->bool)->bool)
       (\(GPr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool))
           (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
             (GPr :('a->'a)list)) (FPr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
            (FPr :('a->'a)list)) (GPr :('a->'a)list)))))))))))) [1]
proof
  let p q be 'a->bool;
  let FPr GPr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (q :'a->bool))
     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
       (GPr :('a->'a)list)) (FPr :('a->'a)list))))
   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (q :'a->bool))
    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
      (FPr :('a->'a)list)) (GPr :('a->'a)list)))) [2]
  proof
    assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (GPr :('a->'a)list)) (FPr :('a->'a)list))) [3];
    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (q :'a->bool))
     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
       (FPr :('a->'a)list)) (GPr :('a->'a)list))) [4] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [UNDISCH_ALL (SPEC_ALL EXIST_TRANSITION_thm12a);
  UNDISCH_ALL (SPEC_ALL EXIST_TRANSITION_thm12b)]),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (RES_TAC),3,4;
  ((((==>) :bool->bool->bool)
    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (q :'a->bool))
     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
       (FPr :('a->'a)list)) (GPr :('a->'a)list))))
   (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (q :'a->bool))
    (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
      (GPr :('a->'a)list)) (FPr :('a->'a)list)))) [5]
  proof
    assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool))
            (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
              (FPr :('a->'a)list)) (GPr :('a->'a)list))) [6];
    (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (q :'a->bool))
     (((APPEND :('a->'a)list->('a->'a)list->('a->'a)list)
       (GPr :('a->'a)list)) (FPr :('a->'a)list))) [7] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [UNDISCH_ALL (SPEC_ALL EXIST_TRANSITION_thm12a);
  UNDISCH_ALL (SPEC_ALL EXIST_TRANSITION_thm12b)]),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (RES_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,5;
|miz})));;

(*---------------------------------------------------------------------------*)
(*
  Theorems about ENSURES
*)
(*---------------------------------------------------------------------------*)

(*
  Reflexivity Theorem:

               p ensures p in Pr

  The theorem is only valid for non-empty programs
*)
let ENSURES_thm0 = prove_thm
  ("ENSURES_thm0",
   (`!(p:'a->bool) q. (p ENSURES q) [] = F`),
     (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:404:4:ENSURES_thm0:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :bool->bool->bool)
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list))) (F :bool)))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((~) :bool->bool)
       ((((/\) :bool->bool->bool)
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))))))) [2]
  proof
    let p be 'a->bool;
  qed by REWRITE_TAC [UNLESS; EXIST_TRANSITION];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ENSURES]),2;
|miz})));;

let ENSURES_thm1 = prove_thm
  ("ENSURES_thm1",
   (`!(p:'a->bool) st Pr. (p ENSURES p) (CONS st Pr)`),
     (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:411:4:ENSURES_thm1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)->bool)->bool)
   (\(st :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (p :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (p :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))
         (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (p :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))))))))) [2]
  proof
    let p be 'a->bool;
    (((!) :(('a->'a)->bool)->bool)
    (\(st :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
    (\(Pr :('a->'a)list).
    ((((/\) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           (((~) :bool->bool) ((p :'a->bool) (s :'a)))))
         ((p :'a->bool) ((st :'a->'a) (s :'a)))))))
     ((((\/) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
            (((~) :bool->bool) ((p :'a->bool) (s :'a)))))
          ((p :'a->bool) ((st :'a->'a) (s :'a)))))))
      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))))))) [3]
      by REWRITE_TAC [NOT_AND; IMP_CLAUSES];
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (p :'a->bool)) (st :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))))
         ((((\/) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((p :'a->bool) (s :'a)))))
              ((p :'a->bool) ((st :'a->'a) (s :'a)))))))
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))))))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS_thm1; UNLESS_STMT]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS; EXIST_TRANSITION]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ENSURES]),2;
|miz})));;

(*
  Consequence Weakening Theorem:

               p ensures q in Pr; q ==> r
              ----------------------------
                   p ensures r in Pr
*)

let ENSURES_thm2 = prove_thm
  ("ENSURES_thm2",
   (`!(p:'a->bool) q r Pr.
         ((p ENSURES q) Pr /\ (!s:'a. (q s) ==> (r s)))
        ==>
	 ((p ENSURES r) Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:429:4:ENSURES_thm2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
               ((r :'a->bool) (s :'a))))))
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))))))))))) [2]
  proof
    let q p r be 'a->bool;
    let Pr be ('a->'a)list;
    assume !(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [3];
    assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [4];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [5];
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
          ((r :'a->bool) (s :'a)))))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))) [6]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                 ((r :'a->bool) (s :'a)))))) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (STRIP_ASSUME_TAC (UNDISCH_ALL (SPEC_ALL UNLESS_thm3))),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC (parse_term "!s:'a. q s ==> r s")
        (SPEC (parse_term "((p:'a->bool) UNLESS q) Pr") AND_INTRO_THM)))),5,4,3,6;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
               ((r :'a->bool) (s :'a))))))
           ((((==>) :bool->bool->bool)
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))))))))))) [8]
  proof
    let q p r be 'a->bool;
    let Pr be ('a->'a)list;
    assume !(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [9];
    assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [10];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [11];
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
          ((r :'a->bool) (s :'a)))))))
     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))) [12]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                 ((r :'a->bool) (s :'a)))))) [13];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (STRIP_ASSUME_TAC (UNDISCH_ALL (SPEC_ALL EXIST_TRANSITION_thm1))),11,10,9,13;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC (parse_term "!s:'a. q s ==> r s")
        (SPEC (parse_term "((p:'a->bool) EXIST_TRANSITION q) Pr")
           AND_INTRO_THM)))),11,10,9,12;
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                ((r :'a->bool) (s :'a)))))))
           ((((/\) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list)))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list)))))))))))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ENSURES]),14;
|miz})));;

(*
  Impossibility Theorem:

               p ensures false in Pr
              ----------------------
                       ~p
*)

let ENSURES_thm3 = prove_thm
  ("ENSURES_thm3",
   (`!(p:'a->bool) Pr. ((p ENSURES False) Pr) ==> !s. (Not p)s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:455:4:ENSURES_thm3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list)))
     (((!) :('a->bool)->bool)
      (\(s :'a). (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))))))) [1]
proof
  let p be 'a->bool;
  ((((==>) :bool->bool->bool)
    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (False :'a->bool)) (NIL :('a->'a)list)))
   (((!) :('a->bool)->bool)
    (\(s :'a). (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))) [2]
    by ASM_REWRITE_TAC [ENSURES; UNLESS; EXIST_TRANSITION];
  (((!) :(('a->'a)->bool)->bool)
   (\(h :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(t :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))))
       ((((==>) :bool->bool->bool)
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
           (t :('a->'a)list))))
        (((!) :('a->bool)->bool)
         (\(s :'a).
          (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))))))) [3]
  proof
    let h be 'a->'a;
    let t be ('a->'a)list;
    assume ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
            (((!) :('a->bool)->bool)
             (\(s :'a).
              (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))) [4];
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
         ((False :'a->bool) ((h :'a->'a) (s :'a)))))))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
              (p :'a->bool)) (False :'a->bool)) (h :'a->'a)) (s :'a)))))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))))) [5]
    proof
      assume !(s:'a).
                 (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
                 ==> (False:'a->bool) ((h:'a->'a) (s:'a)) [6];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [7];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (False :'a->bool)) (h :'a->'a))
                (s :'a)))) [8];
      (!(s:'a).
           (p:'a->bool) (s:'a) /\ ~(False:'a->bool) (s:'a)
           ==> (False:'a->bool) ((h:'a->'a) (s:'a)))
      ==> (!(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [FALSE_def; NOT_def1]),4,8,7;
      !(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "!s:'a. (p:'a->bool) s /\\ ~(False s) ==> False ((h:'a->'a) s)")),4,8,7,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,7,6,10;
    ((((==>) :bool->bool->bool)
      (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
              (p :'a->bool)) (False :'a->bool)) (h :'a->'a)) (s :'a)))))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))))) [11]
    proof
      assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [12];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [13];
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (False :'a->bool)) (h :'a->'a))
                (s :'a)))) [14];
      !(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (IMP_RES_TAC EXIST_TRANSITION_thm2),4,14,13,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,14,13,12,15;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool)) (False :'a->bool)) (h :'a->'a)) (s :'a)))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list))))
       ((((\/) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((False :'a->bool) (s :'a)))))
            ((False :'a->bool) ((h :'a->'a) (s :'a)))))))
        (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))))
     (((!) :('a->bool)->bool)
      (\(s :'a). (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a))))) [16]
      by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),4,5,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ENSURES; UNLESS; EXIST_TRANSITION]),4,16;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz})));;

(*
  Conjunction Theorem:

                   p unless q in Pr; p' ensures q' in Pr
              -----------------------------------------------
               p/\p' ensures (p/\q')\/(p'/\q)\/(q/\q') in Pr
*)
let ENSURES_thm4 = prove_thm
  ("ENSURES_thm4",
   (`!(p:'a->bool) q p' q' Pr.
    (p UNLESS q) Pr /\ (p' ENSURES q') Pr ==>
      ((p /\* p') ENSURES (((p /\* q') \/*  (p' /\* q)) \/*  (q /\* q')))
        Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:478:4:ENSURES_thm4:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q' :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p' :'a->bool)) (q :'a->bool))))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool)))) (Pr :('a->'a)list))))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q' :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p' :'a->bool)) (q :'a->bool))))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool)))) (Pr :('a->'a)list))))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q' :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p' :'a->bool)) (q :'a->bool))))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool)))) (Pr :('a->'a)list))))))))) [3]
    proof
      let p' be 'a->bool;
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q' :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p' :'a->bool)) (q :'a->bool))))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool)))) (Pr :('a->'a)list))))))) [4]
      proof
        let q' be 'a->bool;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool)) (NIL :('a->'a)list))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (p' :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (q' :'a->bool)))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p' :'a->bool)) (q :'a->bool))))
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool)))) (NIL :('a->'a)list))) [5]
          by REWRITE_TAC [ENSURES; UNLESS; EXIST_TRANSITION];
        (((!) :(('a->'a)->bool)->bool)
         (\(h :'a->'a).
          (((!) :(('a->'a)list->bool)->bool)
           (\(t :('a->'a)list).
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list))))
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list))))
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p' :'a->bool)) (q' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (h :'a->'a)) (t :('a->'a)list)))))
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p' :'a->bool)) (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool))))
               (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                 (h :'a->'a)) (t :('a->'a)list))))))))) [6]
        proof
          let h be 'a->'a;
          let t be ('a->'a)list;
          assume ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool)) (q :'a->bool))
                      (t :('a->'a)list)))
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p' :'a->bool)) (q' :'a->bool))
                     (t :('a->'a)list))))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q' :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))))
                   (t :('a->'a)list))) [7];
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool) ((p' :'a->bool) (s :'a)))
                   (((~) :bool->bool) ((q' :'a->bool) (s :'a)))))
                 ((q' :'a->bool) ((h :'a->'a) (s :'a)))))))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                   (s :'a)))))
               ((((==>) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                ((((==>) :bool->bool->bool)
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                        (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                     (s :'a)))))
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q' :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
                  (s :'a))))))))) [8]
          proof
            let s be 'a;
            assume !(s:'a).
                       (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                       ==> (q':'a->bool) ((h:'a->'a) (s:'a)) [9];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [10];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                      (s :'a)))) [11];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [12];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))) [13];
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p' :'a->bool)) (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
             (s :'a)) [14] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [REWRITE_RULE
     [ASSUME
        (parse_term "!s:'a. ((p:'a->bool) UNLESS_STMT q)   (h:'a->'a) s");
     ASSUME (parse_term "!s:'a. ((p':'a->bool) UNLESS_STMT q') (h:'a->'a) s")]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "p':'a->bool";
        parse_term "q':'a->bool";
        parse_term "h:'a->'a"] UNLESS_STMT_thm3)]),7,13,12,11,10,9;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,13,12,11,10,9,14;
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p' :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q' :'a->bool) (s :'a)))))
               ((q' :'a->bool) ((h :'a->'a) (s :'a)))))))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                 (s :'a)))))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                   (s :'a)))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))))) [15]
          proof
            assume !(s:'a).
                       (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                       ==> (q':'a->bool) ((h:'a->'a) (s:'a)) [16];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [17];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                      (s :'a)))) [18];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [19];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))) [20];
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (p' :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q' :'a->bool)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p' :'a->bool)) (q :'a->bool))))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)) [21] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [REWRITE_RULE
     [ASSUME (parse_term "((p:'a->bool)  UNLESS q)  (t:('a->'a)list)");
     ASSUME (parse_term "((p':'a->bool) UNLESS q') (t:('a->'a)list)")]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "p':'a->bool";
        parse_term "q':'a->bool";
        parse_term "t:('a->'a)list"] UNLESS_thm4)]),7,20,19,18,17,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,20,19,18,17,16,21;
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p' :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q' :'a->bool) (s :'a)))))
               ((q' :'a->bool) ((h :'a->'a) (s :'a)))))))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                 (s :'a)))))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                   (s :'a)))))
               ((((\/) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                      (((~) :bool->bool)
                       (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (p :'a->bool)) (q' :'a->bool)))
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p' :'a->bool)) (q :'a->bool))))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q' :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p' :'a->bool)) (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool)))
                     ((h :'a->'a) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))))
                 (t :('a->'a)list)))))))) [22]
          proof
            assume !(s:'a).
                       (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                       ==> (q':'a->bool) ((h:'a->'a) (s:'a)) [23];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [24];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                      (s :'a)))) [25];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [26];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))) [27];
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                   (((~) :bool->bool)
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q' :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p' :'a->bool)) (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool)))
                  ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p' :'a->bool)) (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))) [28] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [REWRITE_RULE
     [ASSUME (parse_term "!s:'a. ((p:'a->bool) UNLESS_STMT q) (h:'a->'a) s");
     ASSUME (parse_term "!s:'a. ((p':'a->bool) UNLESS_STMT q') (h:'a->'a) s");
     ASSUME
       (parse_term "!s:'a. (p':'a->bool) s /\\ ~(q' s) ==> q' ((h:'a->'a) s)")]
     (SPEC_ALL ENSURES_lemma1)]),7,27,26,25,24,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,27,26,25,24,23,28;
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                   (s :'a)))))
               ((((==>) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                ((((==>) :bool->bool->bool)
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                        (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                     (s :'a)))))
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q' :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
                  (s :'a))))))))) [29]
          proof
            let s be 'a;
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [30];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [31];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                      (s :'a)))) [32];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [33];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))) [34];
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p' :'a->bool)) (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
             (s :'a)) [35] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [REWRITE_RULE
     [ASSUME
        (parse_term "!s:'a. ((p:'a->bool) UNLESS_STMT q)   (h:'a->'a) s");
     ASSUME (parse_term "!s:'a. ((p':'a->bool) UNLESS_STMT q') (h:'a->'a) s")]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "p':'a->bool";
        parse_term "q':'a->bool";
        parse_term "h:'a->'a"] UNLESS_STMT_thm3)]),7,34,33,32,31,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,34,33,32,31,30,35;
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                 (s :'a)))))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                   (s :'a)))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))))) [36]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [37];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [38];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                      (s :'a)))) [39];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [40];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))) [41];
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))))
                 (t :('a->'a)list)))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p' :'a->bool)) (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))) [42]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (STRIP_TAC),41,40,39,38,37;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list))))
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p' :'a->bool)) (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ENSURES]),41,40,39,38,37,42;
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (p' :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q' :'a->bool)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p' :'a->bool)) (q :'a->bool))))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "((p:'a->bool) UNLESS q) t /\\ (p' ENSURES q') (t:('a->'a)list)\n       ==> (p /\\* p' ENSURES (p /\\* q' \\/* p' /\\* q) \\/* q /\\* q') t")),7,41,40,39,38,37,43;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,41,40,39,38,37,44;
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                 (s :'a)))))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                   (s :'a)))))
               ((((\/) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                      (((~) :bool->bool)
                       (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (p :'a->bool)) (q' :'a->bool)))
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p' :'a->bool)) (q :'a->bool))))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q' :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p' :'a->bool)) (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool)))
                     ((h :'a->'a) (s :'a)))))))
                (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))))
                 (t :('a->'a)list)))))))) [45]
          proof
            assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [46];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [47];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                      (s :'a)))) [48];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [49];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))) [50];
            ((((==>) :bool->bool->bool)
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p' :'a->bool)) (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))
              ((((\/) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                     (((~) :bool->bool)
                      (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (q' :'a->bool)))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p' :'a->bool)) (q :'a->bool))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q' :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool)))
                    ((h :'a->'a) (s :'a)))))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))) [51]
            proof
              assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (q' :'a->bool)))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p' :'a->bool)) (q :'a->bool))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool))))
                      (t :('a->'a)list)) [52];
              assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (q' :'a->bool)))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p' :'a->bool)) (q :'a->bool))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool))))
                      (t :('a->'a)list)) [53];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),50,49,48,47,46,53,52;
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))))
                 (t :('a->'a)list)))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))
             ((((\/) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                    (((~) :bool->bool)
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q' :'a->bool)))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool)) (q :'a->bool))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q' :'a->bool)))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p' :'a->bool)) (q :'a->bool))))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool)))
                   ((h :'a->'a) (s :'a)))))))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p' :'a->bool)) (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),50,49,48,47,46,51;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list))))
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p' :'a->bool)) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))
             ((((\/) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                    (((~) :bool->bool)
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q' :'a->bool)))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool)) (q :'a->bool))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q' :'a->bool)))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p' :'a->bool)) (q :'a->bool))))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool)))
                   ((h :'a->'a) (s :'a)))))))
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p' :'a->bool)) (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ENSURES]),50,49,48,47,46,54;
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                   (((~) :bool->bool)
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q' :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p' :'a->bool)) (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool)))
                  ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p' :'a->bool)) (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "((p:'a->bool) UNLESS q) t /\\ (p' ENSURES q') (t:('a->'a)list)\n       ==> (p /\\* p' ENSURES (p /\\* q' \\/* p' /\\* q) \\/* q /\\* q') t")),7,50,49,48,47,46,55;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,50,49,48,47,46,56;
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                   (s :'a)))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                    (s :'a)))))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list))))
              ((((\/) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((p' :'a->bool) (s :'a)))
                     (((~) :bool->bool) ((q' :'a->bool) (s :'a)))))
                   ((q' :'a->bool) ((h :'a->'a) (s :'a)))))))
               (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list))))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q' :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p' :'a->bool)) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
                  (s :'a)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p' :'a->bool)) (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))
            ((((\/) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)) (s :'a)))
                   (((~) :bool->bool)
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q' :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p' :'a->bool)) (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))) (s :'a)))))
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool)))
                  ((h :'a->'a) (s :'a)))))))
             (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p' :'a->bool)) (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))) [57]
            by MIZ3_HOL_BRANCHES [""] 6 (REPEAT STRIP_TAC),7,8,15,22,29,36,45;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ENSURES; UNLESS; EXIST_TRANSITION]),7,57;
      qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
    qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

(*
  Conjunction Theorem:

                   p ensures q in Pr
              -------------------------
               p\/r ensures q\/r in Pr
*)

let ENSURES_thm5 = prove_thm
  ("ENSURES_thm5",
   (`!(p:'a->bool) q r Pr.
      ((p ENSURES q) Pr) ==> (((p \/* r) ENSURES (q \/* r)) Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:535:4:ENSURES_thm5:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p be 'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))) [3]
    proof
      let r be 'a->bool;
      ((((==>) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (r :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (NIL :('a->'a)list))) [4]
        by REWRITE_TAC [ENSURES; UNLESS; EXIST_TRANSITION];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (r :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list))))
           ((((==>) :bool->bool->bool)
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool)))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))))))))) [5]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list))) [6];
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
               ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (r :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (h :'a->'a)) (s :'a))))))) [7]
        proof
          let s be 'a;
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [8];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [9];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [10];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(r :'a->bool).
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))) (h :'a->'a))
                 (s :'a)))))))
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (h :'a->'a)) (s :'a))) [11]
          proof
            assume (((!) :(('a->bool)->bool)->bool)
                    (\(r :'a->bool).
                     (((!) :('a->bool)->bool)
                      (\(s :'a).
                       ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (r :'a->bool)))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (r :'a->bool))) (h :'a->'a))
                        (s :'a)))))) [12];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,10,9,8,12;
          ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (h :'a->'a)) (s :'a)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_RES_TAC UNLESS_STMT_thm6),6,10,9,8,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,9,8,13;
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))))) [14]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [15];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [16];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [17];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(r :'a->bool).
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (r :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))) [18]
          proof
            assume (((!) :(('a->bool)->bool)->bool)
                    (\(r :'a->bool).
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (r :'a->bool)))
                      (t :('a->'a)list)))) [19];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,17,16,15,19;
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (r :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (t :('a->'a)list)) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_RES_TAC UNLESS_cor23),6,17,16,15,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,17,16,15,20;
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
             ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r :'a->bool)) (s :'a)))
                  (((~) :bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)) (s :'a)))))
                (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))))) [21]
        proof
          assume !(s:'a).
                     (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                     ==> (q:'a->bool) ((h:'a->'a) (s:'a)) [22];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [23];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [24];
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)) (s :'a)))
                 (((~) :bool->bool)
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool)) (s :'a)))))
               (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))) [25] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC
  [REWRITE_RULE
     [ASSUME (parse_term "!s:'a. (p:'a->bool) s /\\ ~q s ==> q (h s)")]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "r:'a->bool";
        parse_term "h:'a->'a"] ENSURES_lemma4)]),6,24,23,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,24,23,22,25;
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (r :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (h :'a->'a)) (s :'a))))))) [26]
        proof
          let s be 'a;
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [27];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [28];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [29];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(r :'a->bool).
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))) (h :'a->'a))
                 (s :'a)))))))
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (h :'a->'a)) (s :'a))) [30]
          proof
            assume (((!) :(('a->bool)->bool)->bool)
                    (\(r :'a->bool).
                     (((!) :('a->bool)->bool)
                      (\(s :'a).
                       ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (r :'a->bool)))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (r :'a->bool))) (h :'a->'a))
                        (s :'a)))))) [31];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,29,28,27,31;
          ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (h :'a->'a)) (s :'a)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_RES_TAC UNLESS_STMT_thm6),6,29,28,27,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,29,28,27,32;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))))) [33]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [34];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [35];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [36];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(r :'a->bool).
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (r :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))) [37]
          proof
            assume (((!) :(('a->bool)->bool)->bool)
                    (\(r :'a->bool).
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (r :'a->bool)))
                      (t :('a->'a)list)))) [38];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,36,35,34,38;
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (r :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (t :('a->'a)list)) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_RES_TAC UNLESS_cor23),6,36,35,34,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,36,35,34,39;
        ((((==>) :bool->bool->bool)
          (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r :'a->bool)) (s :'a)))
                  (((~) :bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)) (s :'a)))))
                (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))))) [40]
        proof
          assume (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [41];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [42];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [43];
          ((((==>) :bool->bool->bool)
            (((!) :(('a->bool)->bool)->bool)
             (\(r :'a->bool).
              (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (r :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r :'a->bool)) (s :'a)))
                  (((~) :bool->bool)
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)) (s :'a)))))
                (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))) [44]
          proof
            assume (((!) :(('a->bool)->bool)->bool)
                    (\(r :'a->bool).
                     (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (r :'a->bool)))
                      (t :('a->'a)list)))) [45];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,43,42,41,45;
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)) (s :'a)))
                 (((~) :bool->bool)
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool)) (s :'a)))))
               (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_RES_TAC EXIST_TRANSITION_thm4),6,43,42,41,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,43,42,41,46;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
           ((((\/) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                  (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
                ((q :'a->bool) ((h :'a->'a) (s :'a)))))))
            (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))))
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool))) (h :'a->'a))
                (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list))))
          ((((\/) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)) (s :'a)))
                 (((~) :bool->bool)
                  (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool)) (s :'a)))))
               (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool)) ((h :'a->'a) (s :'a)))))))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))))) [47]
          by MIZ3_HOL_BRANCHES [""] 6 (REPEAT STRIP_TAC),6,7,14,21,26,33,40;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ENSURES; UNLESS; EXIST_TRANSITION]),6,47;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

(*
 -----------------------------------------------------------------------------
  Corollaries about ENSURES
 -----------------------------------------------------------------------------
*)

(*
  Implies Corollary:

                   p => q
              -------------------
               p ensures q in Pr

  This corollary is only valid for non-empty programs.
*)

let ENSURES_cor1 = prove_thm
  ("ENSURES_cor1",
   (`!(p:'a->bool) q st Pr.
    (!s. p s ==> q s) ==> (p ENSURES q) (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:582:4:ENSURES_cor1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             ((q :'a->bool) (s :'a))))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool))
          (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
           (Pr :('a->'a)list)))))))))))) [1]
proof
  let p q be 'a->bool;
  let st be 'a->'a;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
       ((q :'a->bool) (s :'a))))))
   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (q :'a->bool))
    (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
     (Pr :('a->'a)list)))) [2]
  proof
    assume !(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) [3];
    ((((==>) :bool->bool->bool)
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (p :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))
     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool))
      (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
       (Pr :('a->'a)list)))) [4]
    proof
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (p :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (st :'a->'a)) (Pr :('a->'a)list))) [5];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (p :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
            (Pr :('a->'a)list))))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
            ((q :'a->bool) (s :'a)))))))
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
         (Pr :('a->'a)list)))) [6]
      proof
        assume ((((/\) :bool->bool->bool)
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (p :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (st :'a->'a)) (Pr :('a->'a)list))))
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                   ((q :'a->bool) (s :'a)))))) [7];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (STRIP_ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "CONS (st:'a->'a) Pr"] ENSURES_thm2))),3,5,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) ENSURES p)(CONS st Pr)";
        parse_term "!s:'a. p s ==> q s"] AND_INTRO_THM))),3,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (SPEC_ALL ENSURES_thm1)),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz})));;

let ENSURES_cor2 = prove_thm
  ("ENSURES_cor2",
   (`!(p:'a->bool) q Pr. (p ENSURES q) Pr ==> (p UNLESS q) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:597:4:ENSURES_cor2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((((EXIST_TRANSITION) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))))))))) [2]
    by REPEAT STRIP_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ENSURES]),2;
|miz})));;

let ENSURES_cor3 = prove_thm
  ("ENSURES_cor3",
   (`!(p:'a->bool) q r Pr.
        ((p \/*  q) ENSURES r)Pr ==> (p ENSURES (q \/*  r))Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:603:4:ENSURES_cor3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list)))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p q r be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list)))
   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (r :'a->bool))) (Pr :('a->'a)list))) [2]
  proof
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool))) (r :'a->bool))
            (Pr :('a->'a)list)) [3];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list)))
     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (r :'a->bool))) (Pr :('a->'a)list))) [4]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool))) (r :'a->bool))
              (Pr :('a->'a)list)) [5];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
           (r :'a->bool))) (Pr :('a->'a)list)))
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (Pr :('a->'a)list))) [6]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)) [7];
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool))) (r :'a->bool))
            (Pr :('a->'a)list))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))) [8]
        proof
          assume ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (r :'a->bool)))
                    (Pr :('a->'a)list)))
                  (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool))) (r :'a->bool))
                   (Pr :('a->'a)list))) [9];
          ((((==>) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool)))))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool))) (r :'a->bool))))
             (Pr :('a->'a)list)))
           (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (Pr :('a->'a)list))) [10]
          proof
            assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q :'a->bool))))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (r :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (r :'a->bool)))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (r :'a->bool))) (r :'a->bool))))
                    (Pr :('a->'a)list)) [11];
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)))) (r :'a->bool))))
               (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [12]
            proof
              assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (r :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (r :'a->bool))))
                       (r :'a->bool)))) (Pr :('a->'a)list)) [13];
              ((((==>) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (r :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (r :'a->bool))))
                       (r :'a->bool))) (s :'a)))
                   (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)) (s :'a))))))
               (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [14]
              proof
                assume (((!) :('a->bool)->bool)
                        (\(s :'a).
                         ((((==>) :bool->bool->bool)
                           (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (p :'a->bool)) (r :'a->bool)))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   (p :'a->bool)) (q :'a->bool)))
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  (q :'a->bool)) (r :'a->bool))))
                              (r :'a->bool))) (s :'a)))
                          (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             (q :'a->bool)) (r :'a->bool)) (s :'a))))) [15];
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p :'a->bool))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (q :'a->bool)))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (r :'a->bool))))
                        (r :'a->bool)))) (Pr :('a->'a)list)))
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((==>) :bool->bool->bool)
                       (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (r :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (q :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              (q :'a->bool)) (r :'a->bool))))
                          (r :'a->bool))) (s :'a)))
                      (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (r :'a->bool)) (s :'a)))))))
                 (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [16]
                proof
                  assume ((((/\) :bool->bool->bool)
                         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            (p :'a->bool))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (r :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (q :'a->bool)))
                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (r :'a->bool))))
                             (r :'a->bool)))) (Pr :('a->'a)list)))
                         (((!) :('a->bool)->bool)
                         (\(s :'a).
                          ((((==>) :bool->bool->bool)
                            (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (p :'a->bool)) (r :'a->bool)))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                    (p :'a->bool)) (q :'a->bool)))
                                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                   (q :'a->bool)) (r :'a->bool))))
                               (r :'a->bool))) (s :'a)))
                           (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              (q :'a->bool)) (r :'a->bool)) (s :'a)))))) [17];
                qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (STRIP_ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term
          "(((p:'a->bool) /\\* r) \\/* (((p \\/*  q) /\\* (q \\/*  r)) \\/* r))";
        parse_term "((q:'a->bool) \\/*  r)";
        parse_term "Pr:('a->'a)list"] ENSURES_thm2))),3,5,7,9,13,15,17;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term
           "((p:'a->bool) ENSURES\n      ((p /\\* r) \\/*  (((p \\/*  q) /\\* (q \\/*  r)) \\/*  r)))Pr";
        parse_term
          "!s:'a. ((p /\\* r) \\/*  (((p \\/*  q) /\\* (q \\/*  r)) \\/* r))s ==>\n\t (q \\/*  r)s"]
        AND_INTRO_THM))),3,5,7,9,13,15,16;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "p:'a->bool";
     parse_term "q:'a->bool";
     parse_term "r:'a->bool"] IMPLY_WEAK_lemma5)),3,5,7,9,13,14;
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (r :'a->bool))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (r :'a->bool)) (q :'a->bool))))))
               (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_OR_EQ_lemma]),3,5,7,9,12;
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (r :'a->bool))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))))))
               (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AND_OR_EQ_AND_COMM_OR_lemma]),3,5,7,9,18;
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool))) (r :'a->bool)))))
               (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [20] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC
  [SPECL [parse_term "((q:'a->bool) \\/*  r)"; parse_term "r:'a->bool"]
     AND_COMM_lemma]),3,5,7,9,19;
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))) (r :'a->bool))))
               (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [OR_ASSOC_lemma; AND_ASSOC_lemma]),3,5,7,9,20;
            ((((==>) :bool->bool->bool)
              (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q :'a->bool))))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))) (r :'a->bool))))
               (Pr :('a->'a)list)))
             (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_OR_EQ_lemma]),3,5,7,9,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(((p:'a->bool) /\\* (p \\/*  q)) ENSURES\n                (((p /\\* r) \\/*  ((p \\/*  q) /\\* (q \\/*  r))) \\/*\n                 ((q \\/*  r) /\\* r))) Pr")),3,5,7,9,11,22;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "((q:'a->bool) \\/*  r)";
        parse_term "((p:'a->bool) \\/*  q)";
        parse_term "r:'a->bool";
        parse_term "Pr:('a->'a)list"] ENSURES_thm4))),3,5,7,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS (q \\/*  r))Pr";
        parse_term "(((p:'a->bool) \\/*  q) ENSURES r)Pr"] AND_INTRO_THM))),3,5,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "r:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_cor4))),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) \\/*  q)";
        parse_term "r:'a->bool";
        parse_term "Pr:('a->'a)list"] ENSURES_cor2))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz})));;

let ENSURES_cor4 = prove_thm
  ("ENSURES_cor4",
   (`!(p:'a->bool) q r Pr. (p ENSURES (q \/*  r)) Pr ==>
              ((p /\* (Not  q)) ENSURES (q \/*  r)) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:648:4:ENSURES_cor4:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (Pr :('a->'a)list)))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (q :'a->bool))))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p q r be 'a->bool;
  let Pr be ('a->'a)list;
  assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list)) [2];
  ((((==>) :bool->bool->bool)
    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool))))
      ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
       (r :'a->bool))) (Pr :('a->'a)list)))
   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (r :'a->bool))) (Pr :('a->'a)list))) [3]
  proof
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool))
                 ((Not :('a->bool)->'a->bool) (q :'a->bool))))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (q :'a->bool))))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (Pr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool)))) (Pr :('a->'a)list)))
     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((Not :('a->bool)->'a->bool) (q :'a->bool))))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (r :'a->bool))) (Pr :('a->'a)list))) [5]
    proof
      assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool))
                 ((Not :('a->bool)->'a->bool) (q :'a->bool))))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool)))) (Pr :('a->'a)list)) [6];
      ((((==>) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (q :'a->bool))))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool))) (q :'a->bool)))
           (r :'a->bool))) (Pr :('a->'a)list)))
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           ((Not :('a->bool)->'a->bool) (q :'a->bool))))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (Pr :('a->'a)list))) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [P_AND_Q_OR_Q_lemma]),2,4;
      ((((==>) :bool->bool->bool)
        (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (q :'a->bool))))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (q :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool)))) (Pr :('a->'a)list)))
       (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           ((Not :('a->bool)->'a->bool) (q :'a->bool))))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (Pr :('a->'a)list))) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GEN_ALL (SYM (SPEC_ALL OR_ASSOC_lemma))]),2,4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(((p:'a->bool) /\\* (Not  q)) ENSURES\n\t  ((p /\\* q) \\/* (q \\/* r)))Pr")),2,4,6,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) /\\* (Not  q))";
        parse_term "((p:'a->bool) /\\* q)";
        parse_term "((q:'a->bool) \\/* r)";
        parse_term "Pr:('a->'a)list"] ENSURES_cor3))),2,4,5;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (UNDISCH_ALL (SPEC_ALL ENSURES_lemma3))),2,3;
|miz})));;

(*
  Consequence Weakening Corollary:

                  p ensures q in Pr
              -------------------------
               p ensures (q \/ r) in Pr
*)

let ENSURES_cor5 = prove_thm
 ("ENSURES_cor5",
   (`!(p:'a->bool) q r Pr.
         (p ENSURES q) Pr ==> (p ENSURES (q \/*  r)) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:671:4:ENSURES_cor5:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p q r be 'a->bool;
  let Pr be ('a->'a)list;
  assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [2];
  ((((==>) :bool->bool->bool)
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
       (((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool)) (s :'a))))))
   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (r :'a->bool))) (Pr :('a->'a)list))) [3]
  proof
    assume (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool)) (s :'a))))) [4];
    ((((==>) :bool->bool->bool)
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool)) (s :'a)))))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))
     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (r :'a->bool))) (Pr :('a->'a)list))) [5]
    proof
      assume (((!) :(('a->'a)list->bool)->bool)
              (\(Pr :('a->'a)list).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      ((q :'a->bool) (s :'a)))
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (r :'a->bool)) (s :'a)))))))
                (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))))) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),2,4,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "p:'a->bool";
     parse_term "q:'a->bool";
     parse_term "(q:'a->bool) \\/* r"] ENSURES_thm2)),2,4,5;
qed by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC
  (SPECL [parse_term "q:'a->bool"; parse_term "r:'a->bool"]
     IMPLY_WEAK_lemma_b)),2,3;
|miz})));;

(*
  Always Corollary:

                  false ensures p in Pr
*)

let ENSURES_cor6 = prove_thm
  ("ENSURES_cor6",
   (`!(p:'a->bool) st Pr. (False ENSURES p) (CONS st Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:689:4:ENSURES_cor6:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)->bool)->bool)
   (\(st :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (False :'a->bool)) (p :'a->bool))
       (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (st :'a->'a))
        (Pr :('a->'a)list))))))))) [1] by REWRITE_TAC [ENSURES; UNLESS_cor7; EXIST_TRANSITION_thm3];
|miz})));;

let ENSURES_cor7 = prove_thm
  ("ENSURES_cor7",
   (`!(p:'a->bool) q r Pr.
        (p ENSURES q) Pr /\ (r STABLE Pr)
       ==>
	((p /\* r) ENSURES (q /\*
 r))Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_ensures.ml:694:4:ENSURES_cor7:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           ((((STABLE) :('a->bool)->('a->'a)list->bool) (r :'a->bool))
            (Pr :('a->'a)list))))
         (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p q r be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (r :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list)))
   ((((==>) :bool->bool->bool)
     (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
    (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (r :'a->bool)))
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
       (r :'a->bool))) (Pr :('a->'a)list)))) [2]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (r :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list)) [3];
    assume (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (IMP_RES_TAC
  (ONCE_REWRITE_RULE [AND_COMM_lemma]
     (REWRITE_RULE [AND_False_lemma; OR_False_lemma]
        (ONCE_REWRITE_RULE [OR_AND_COMM_lemma]
           (REWRITE_RULE [AND_False_lemma; OR_False_lemma]
              (SPECL
                 [parse_term "r:'a->bool";
                 parse_term "False:'a->bool";
                 parse_term "p:'a->bool";
                 parse_term "q:'a->bool";
                 parse_term "Pr:('a->'a)list"] ENSURES_thm4)))))),4,3;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (r :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list))))
   (((((ENSURES) :('a->bool)->('a->bool)->('a->'a)list->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       (r :'a->bool)))
     ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (r :'a->bool))) (Pr :('a->'a)list))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),5;
|miz})));;

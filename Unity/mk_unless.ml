(*-------------------------------------------------------------------------*)
(*
   File:         mk_unless.ml
   Description:

   This file defines the theorems for the UNLESS definition.

   Author:       (c) Copyright 1989-2008 by Flemming Andersen
   Date:         June 29, 1989
   Last Update:  December 30, 2007
*)
(*-------------------------------------------------------------------------*)


(*-------------------------------------------------------------------------*)
(* The definition of UNLESS is based on the definition:

      p UNLESS q in Pr = <!s in Pr: {p /\ ~q} s {p \/ q}>

  where p and q are state dependent first order logic predicates or all
  s in the program Pr are conditionally enabled statements transforming
  a state into a new state.

  To define UNLESS as a relation UNLESS_STMT to be satisfied for a finite
  number of program statements, we define the UNLESS_STMT to be fulfilled as
  a separate HOARE tripple relation between pre- or post predicates to be
  satisfied for state transitions. The pre- or post predicates of the
  UNLESS_STMT relation must be satisfiable for all states possible in the
  finite state space of the program.
*)

let TL_FIX = 100;;

let UNLESS_STMT = new_infix_definition
  ("UNLESS_STMT", "<=>",
   `UNLESS_STMT (p:'a->bool) q st =
      \s:'a. (p s /\ ~q s) ==> (p (st s) \/ q (st s))`, TL_FIX);;

(*
  Since a program is defined as a set (list) of statements, we
  recursively define the UNLESS relation itself using the UNLESS_STMT
  relation to be satisfied for every statement in the program.

  As the bottom of the recursion we choose the empty program always to be
  satisfied. For every statement in the program the UNLESS_STMT relation
  must be satisfied in all possible states.
*)

let UNLESS_term =
  (`(!p q. UNLESS p q  []                   <=> T) /\
    (!p q. UNLESS p q (CONS (st:'a->'a) Pr) <=>
     ((!s:'a. (p UNLESS_STMT q) st s) /\ (UNLESS p q Pr)))`);;
let UNLESS = new_recursive_definition list_RECURSION UNLESS_term;;
parse_as_infix ( "UNLESS", (TL_FIX, "right") );;

let STABLE_STMT = new_infix_definition
  ("STABLE_STMT", "<=>",
   `STABLE_STMT (p:'a->bool) st = \s:'a. p s ==> p (st s)`, TL_FIX);;

(*
* The state predicate STABLE is a special case of UNLESS.
*
*       stable p in Pr = p unless false in Pr
*)
let STABLE = new_infix_definition
  ("STABLE", "<=>", `STABLE (p:'a->bool) Pr = (p UNLESS False) Pr`, TL_FIX);;

(*
*  The state predicate INVARIANT is a special case of UNLESS too.
*  However invariant is dependent of a program /\* its initial state.
*
*       invariant P in (initial condition, Pr) =
*           (initial condition ==> p) /\ (p stable in Pr)
*)
let INVARIANT = new_infix_definition
  ("INVARIANT", "<=>",
   `INVARIANT p (p0, Pr) = ((!s:'a. p0 s ==> p s) /\ (p STABLE Pr))`, TL_FIX);;

(************************************************************************
*									*
* Lemmas used in the UNLESS Theory					*
*									*
************************************************************************)

let s = `s:'a`;;
let p = `p:'a->bool`;;
let q = `q:'a->bool`;;
let r = `r:'a->bool`;;
let P = `P:num->'a->bool`;;

let IMP_IMP_CONJIMP_lemma = TAC_PROOF
  (([],
   (`!p q ps qs p' q' p's q's.
        (p /\ ~q ==> ps \/ qs) ==> (p' /\ ~q' ==> p's \/ q's) ==>
          (p /\ p' /\ (~p \/ ~q') /\ (~p' \/ ~q) /\ (~q \/ ~q') ==>
                ps /\ p's \/ ps /\ q's \/ p's /\ qs \/ qs /\ q's)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:91:4:IMP_IMP_CONJIMP_lemma:0", {miz|!(p:bool) (q:bool) (ps:bool) (qs:bool) (p':bool) (q':bool) 
    (p's:bool) (q's:bool).
    ((p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool))
    ==> ((p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool))
    ==> (p:bool) /\
        (p':bool) /\
        (~(p:bool) \/ ~(q':bool)) /\
        (~(p':bool) \/ ~(q:bool)) /\
        (~(q:bool) \/ ~(q':bool))
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [1]
proof
  !(p':bool) (q':bool) (p:bool) (q:bool) (ps:bool) (p's:bool) 
      (qs:bool) (q's:bool).
      ~(q:bool)
      ==> ~(p':bool)
      ==> ~(p:bool)
      ==> (p':bool)
      ==> (p:bool)
      ==> ((p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool))
      ==> ((p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool))
      ==> (ps:bool) /\ (p's:bool) \/
          (ps:bool) /\ (q's:bool) \/
          (p's:bool) /\ (qs:bool) \/
          (qs:bool) /\ (q's:bool) [2]
  proof
    let p' q' p q ps p's qs q's be bool;
    assume ~(q:bool) [3];
    assume ~(p':bool) [4];
    assume ~(p:bool) [5];
    assume (p':bool) [6];
    assume (p:bool) [7];
    assume (p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool) [8];
    assume (p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (RES_TAC),9,8,7,6,5,4,3;
  !(p':bool) (q':bool) (p:bool) (q:bool) (ps:bool) (p's:bool) 
      (qs:bool) (q's:bool).
      ~(q':bool)
      ==> ~(p':bool)
      ==> ~(p:bool)
      ==> (p':bool)
      ==> (p:bool)
      ==> ((p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool))
      ==> ((p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool))
      ==> (ps:bool) /\ (p's:bool) \/
          (ps:bool) /\ (q's:bool) \/
          (p's:bool) /\ (qs:bool) \/
          (qs:bool) /\ (q's:bool) [10]
  proof
    let p' q' p q ps p's qs q's be bool;
    assume ~(q':bool) [11];
    assume ~(p':bool) [12];
    assume ~(p:bool) [13];
    assume (p':bool) [14];
    assume (p:bool) [15];
    assume (p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool) [16];
    assume (p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool) [17];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (RES_TAC),17,16,15,14,13,12,11;
  !(p':bool) (q':bool) (p:bool) (q:bool) (ps:bool) (p's:bool) 
      (qs:bool) (q's:bool).
      ~(q:bool)
      ==> ~(p:bool)
      ==> (p':bool)
      ==> (p:bool)
      ==> ((p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool))
      ==> ((p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool))
      ==> (ps:bool) /\ (p's:bool) \/
          (ps:bool) /\ (q's:bool) \/
          (p's:bool) /\ (qs:bool) \/
          (qs:bool) /\ (q's:bool) [18]
  proof
    let p' q' p q ps p's qs q's be bool;
    assume ~(q:bool) [19];
    assume ~(p:bool) [20];
    assume (p':bool) [21];
    assume (p:bool) [22];
    assume (p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool) [23];
    assume (p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool) [24];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (RES_TAC),24,23,22,21,20,19;
  !(p':bool) (q':bool) (p:bool) (q:bool) (ps:bool) (p's:bool) 
      (qs:bool) (q's:bool).
      ~(q':bool)
      ==> ~(q:bool)
      ==> ~(p:bool)
      ==> (p':bool)
      ==> (p:bool)
      ==> ((p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool))
      ==> ((p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool))
      ==> (ps:bool) /\ (p's:bool) \/
          (ps:bool) /\ (q's:bool) \/
          (p's:bool) /\ (qs:bool) \/
          (qs:bool) /\ (q's:bool) [25]
  proof
    let p' q' p q ps p's qs q's be bool;
    assume ~(q':bool) [26];
    assume ~(q:bool) [27];
    assume ~(p:bool) [28];
    assume (p':bool) [29];
    assume (p:bool) [30];
    assume (p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool) [31];
    assume (p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool) [32];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (RES_TAC),32,31,30,29,28,27,26;
  !(p':bool) (q':bool) (p:bool) (q:bool) (ps:bool) (p's:bool) 
      (qs:bool) (q's:bool).
      ~(q:bool)
      ==> ~(p':bool)
      ==> ~(q':bool)
      ==> (p':bool)
      ==> (p:bool)
      ==> ((p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool))
      ==> ((p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool))
      ==> (ps:bool) /\ (p's:bool) \/
          (ps:bool) /\ (q's:bool) \/
          (p's:bool) /\ (qs:bool) \/
          (qs:bool) /\ (q's:bool) [33]
  proof
    let p' q' p q ps p's qs q's be bool;
    assume ~(q:bool) [34];
    assume ~(p':bool) [35];
    assume ~(q':bool) [36];
    assume (p':bool) [37];
    assume (p:bool) [38];
    assume (p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool) [39];
    assume (p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool) [40];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (RES_TAC),40,39,38,37,36,35,34;
  !(p':bool) (q':bool) (p:bool) (q:bool) (ps:bool) (p's:bool) 
      (qs:bool) (q's:bool).
      ~(p':bool)
      ==> ~(q':bool)
      ==> (p':bool)
      ==> (p:bool)
      ==> ((p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool))
      ==> ((p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool))
      ==> (ps:bool) /\ (p's:bool) \/
          (ps:bool) /\ (q's:bool) \/
          (p's:bool) /\ (qs:bool) \/
          (qs:bool) /\ (q's:bool) [41]
  proof
    let p' q' p q ps p's qs q's be bool;
    assume ~(p':bool) [42];
    assume ~(q':bool) [43];
    assume (p':bool) [44];
    assume (p:bool) [45];
    assume (p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool) [46];
    assume (p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool) [47];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (RES_TAC),47,46,45,44,43,42;
  !(p':bool) (q':bool) (p:bool) (q:bool) (ps:bool) (p's:bool) 
      (qs:bool) (q's:bool).
      ~(q:bool)
      ==> ~(q':bool)
      ==> (p':bool)
      ==> (p:bool)
      ==> ((p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool))
      ==> ((p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool))
      ==> (ps:bool) /\ (p's:bool) \/
          (ps:bool) /\ (q's:bool) \/
          (p's:bool) /\ (qs:bool) \/
          (qs:bool) /\ (q's:bool) [48]
  proof
    let p' q' p q ps p's qs q's be bool;
    assume ~(q:bool) [49];
    assume ~(q':bool) [50];
    assume (p':bool) [51];
    assume (p:bool) [52];
    assume (p':bool) /\ ~(q':bool) ==> (p's:bool) \/ (q's:bool) [53];
    assume (p:bool) /\ ~(q:bool) ==> (ps:bool) \/ (qs:bool) [54];
    (ps:bool)
    ==> (p's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [55]
    proof
      assume (ps:bool) [56];
      assume (p's:bool) [57];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,57,56;
    (qs:bool)
    ==> (ps:bool)
    ==> (p's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [58]
    proof
      assume (qs:bool) [59];
      assume (ps:bool) [60];
      assume (p's:bool) [61];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,61,60,59;
    (ps:bool)
    ==> (qs:bool)
    ==> (p's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [62]
    proof
      assume (ps:bool) [63];
      assume (qs:bool) [64];
      assume (p's:bool) [65];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,65,64,63;
    (qs:bool)
    ==> (p's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [66]
    proof
      assume (qs:bool) [67];
      assume (p's:bool) [68];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,68,67;
    (ps:bool)
    ==> (q's:bool)
    ==> (p's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [69]
    proof
      assume (ps:bool) [70];
      assume (q's:bool) [71];
      assume (p's:bool) [72];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,72,71,70;
    (qs:bool)
    ==> (ps:bool)
    ==> (q's:bool)
    ==> (p's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [73]
    proof
      assume (qs:bool) [74];
      assume (ps:bool) [75];
      assume (q's:bool) [76];
      assume (p's:bool) [77];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,77,76,75,74;
    (ps:bool)
    ==> (qs:bool)
    ==> (q's:bool)
    ==> (p's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [78]
    proof
      assume (ps:bool) [79];
      assume (qs:bool) [80];
      assume (q's:bool) [81];
      assume (p's:bool) [82];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,82,81,80,79;
    (qs:bool)
    ==> (q's:bool)
    ==> (p's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [83]
    proof
      assume (qs:bool) [84];
      assume (q's:bool) [85];
      assume (p's:bool) [86];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,86,85,84;
    (ps:bool)
    ==> (p's:bool)
    ==> (q's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [87]
    proof
      assume (ps:bool) [88];
      assume (p's:bool) [89];
      assume (q's:bool) [90];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,90,89,88;
    (qs:bool)
    ==> (ps:bool)
    ==> (p's:bool)
    ==> (q's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [91]
    proof
      assume (qs:bool) [92];
      assume (ps:bool) [93];
      assume (p's:bool) [94];
      assume (q's:bool) [95];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,95,94,93,92;
    (ps:bool)
    ==> (qs:bool)
    ==> (p's:bool)
    ==> (q's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [96]
    proof
      assume (ps:bool) [97];
      assume (qs:bool) [98];
      assume (p's:bool) [99];
      assume (q's:bool) [100];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,100,99,98,97;
    (qs:bool)
    ==> (p's:bool)
    ==> (q's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [101]
    proof
      assume (qs:bool) [102];
      assume (p's:bool) [103];
      assume (q's:bool) [104];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,104,103,102;
    (ps:bool)
    ==> (q's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [105]
    proof
      assume (ps:bool) [106];
      assume (q's:bool) [107];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,107,106;
    (qs:bool)
    ==> (ps:bool)
    ==> (q's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [108]
    proof
      assume (qs:bool) [109];
      assume (ps:bool) [110];
      assume (q's:bool) [111];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,111,110,109;
    (ps:bool)
    ==> (qs:bool)
    ==> (q's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [112]
    proof
      assume (ps:bool) [113];
      assume (qs:bool) [114];
      assume (q's:bool) [115];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,115,114,113;
    (qs:bool)
    ==> (q's:bool)
    ==> (ps:bool) /\ (p's:bool) \/
        (ps:bool) /\ (q's:bool) \/
        (p's:bool) /\ (qs:bool) \/
        (qs:bool) /\ (q's:bool) [116]
    proof
      assume (qs:bool) [117];
      assume (q's:bool) [118];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),54,53,52,51,50,49,118,117;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 16 (RES_TAC),54,53,52,51,50,49,55,58,62,66,69,73,78,83,87,91,96,101,105,108,112,116;
qed by MIZ3_HOL_BRANCHES [] 8 (REPEAT STRIP_TAC),2,10,18,25,33,41,48,48;
|miz})));;

let NOT_NOT_OR_lemma = TAC_PROOF
  (([],
   (`!t1 t2 t3. t1 \/ t2 \/ t3 <=> ~(~t1 /\ ~t2) \/ t3`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:99:4:NOT_NOT_OR_lemma:0", {miz|(((!) :(bool->bool)->bool)
 (\(t1 :bool).
  (((!) :(bool->bool)->bool)
   (\(t2 :bool).
    (((!) :(bool->bool)->bool)
     (\(t3 :bool).
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool) (t1 :bool))
         ((((\/) :bool->bool->bool) (t2 :bool)) (t3 :bool))))
       ((((\/) :bool->bool->bool)
         (((~) :bool->bool)
          ((((/\) :bool->bool->bool) (((~) :bool->bool) (t1 :bool)))
           (((~) :bool->bool) (t2 :bool))))) (t3 :bool))))))))) [1] by REWRITE_TAC [NOT_CLAUSES; DE_MORGAN_THM; SYM (SPEC_ALL DISJ_ASSOC)];
|miz})));;

let CONJ_IMPLY_THM = TAC_PROOF
  (([],
   (`!p p' q q'.
     ((p \/ p') /\ (p \/ ~q') /\ (p' \/ ~q) /\ (~q \/ ~q')) =
     ((p /\ ~q) \/ (p' /\ ~q'))`)),
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:104:4:CONJ_IMPLY_THM:0", {miz|(((!) :(bool->bool)->bool)
 (\(p :bool).
  (((!) :(bool->bool)->bool)
   (\(p' :bool).
    (((!) :(bool->bool)->bool)
     (\(q :bool).
      (((!) :(bool->bool)->bool)
       (\(q' :bool).
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((\/) :bool->bool->bool) (p :bool)) (p' :bool)))
           ((((/\) :bool->bool->bool)
             ((((\/) :bool->bool->bool) (p :bool))
              (((~) :bool->bool) (q' :bool))))
            ((((/\) :bool->bool->bool)
              ((((\/) :bool->bool->bool) (p' :bool))
               (((~) :bool->bool) (q :bool))))
             ((((\/) :bool->bool->bool) (((~) :bool->bool) (q :bool)))
              (((~) :bool->bool) (q' :bool)))))))
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) (p :bool))
            (((~) :bool->bool) (q :bool))))
          ((((/\) :bool->bool->bool) (p' :bool))
           (((~) :bool->bool) (q' :bool))))))))))))) [1]
proof
  (((!) :(bool->bool)->bool)
   (\(p :bool).
    (((!) :(bool->bool)->bool)
     (\(q :bool).
      (((!) :(bool->bool)->bool)
       (\(p' :bool).
        (((!) :(bool->bool)->bool)
         (\(q' :bool).
          ((((=) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((\/) :bool->bool->bool) (p :bool)) (p' :bool)))
             ((((/\) :bool->bool->bool)
               ((((\/) :bool->bool->bool) (p :bool))
                (((~) :bool->bool) (q' :bool))))
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool) (p' :bool))
                 (((~) :bool->bool) (q :bool))))
               ((((\/) :bool->bool->bool)
                 (((~) :bool->bool) (q :bool)))
                (((~) :bool->bool) (q' :bool)))))))
           ((((\/) :bool->bool->bool)
             ((((/\) :bool->bool->bool) (p :bool))
              (((~) :bool->bool) (q :bool))))
            ((((/\) :bool->bool->bool) (p' :bool))
             (((~) :bool->bool) (q' :bool))))))))))))) [2]
  proof
    let p q p' q' be bool;
    ~(q:bool)
    ==> (p':bool)
    ==> (p:bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [3]
    proof
      assume ~(q:bool) [4];
      assume (p':bool) [5];
      assume (p:bool) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),6,5,4;
    ~(q':bool)
    ==> (p':bool)
    ==> (p:bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [7]
    proof
      assume ~(q':bool) [8];
      assume (p':bool) [9];
      assume (p:bool) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),10,9,8;
    ~(q:bool)
    ==> (p:bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [11]
    proof
      assume ~(q:bool) [12];
      assume (p:bool) [13];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),13,12;
    ~(q':bool)
    ==> ~(q:bool)
    ==> (p:bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [14]
    proof
      assume ~(q':bool) [15];
      assume ~(q:bool) [16];
      assume (p:bool) [17];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),17,16,15;
    ~(q:bool)
    ==> (p':bool)
    ==> ~(q':bool)
    ==> (p:bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [18]
    proof
      assume ~(q:bool) [19];
      assume (p':bool) [20];
      assume ~(q':bool) [21];
      assume (p:bool) [22];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),22,21,20,19;
    (p':bool)
    ==> ~(q':bool)
    ==> (p:bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [23]
    proof
      assume (p':bool) [24];
      assume ~(q':bool) [25];
      assume (p:bool) [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),26,25,24;
    ~(q:bool)
    ==> ~(q':bool)
    ==> (p:bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [27]
    proof
      assume ~(q:bool) [28];
      assume ~(q':bool) [29];
      assume (p:bool) [30];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),30,29,28;
    ~(q:bool)
    ==> (p:bool)
    ==> (p':bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [31]
    proof
      assume ~(q:bool) [32];
      assume (p:bool) [33];
      assume (p':bool) [34];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),34,33,32;
    ~(q':bool)
    ==> (p:bool)
    ==> (p':bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [35]
    proof
      assume ~(q':bool) [36];
      assume (p:bool) [37];
      assume (p':bool) [38];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),38,37,36;
    ~(q':bool)
    ==> ~(q:bool)
    ==> (p:bool)
    ==> (p':bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [39]
    proof
      assume ~(q':bool) [40];
      assume ~(q:bool) [41];
      assume (p:bool) [42];
      assume (p':bool) [43];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),43,42,41,40;
    ~(q:bool)
    ==> ~(q':bool)
    ==> (p':bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [44]
    proof
      assume ~(q:bool) [45];
      assume ~(q':bool) [46];
      assume (p':bool) [47];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REPEAT (ASM_REWRITE_TAC [])),47,46,45;
    ~(q':bool)
    ==> (p':bool)
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [48]
    proof
      assume ~(q':bool) [49];
      assume (p':bool) [50];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),50,49;
    ((p:bool) \/ (p':bool)) /\
    ((p:bool) \/ ~(q':bool)) /\
    ((p':bool) \/ ~(q:bool)) /\
    (~(q:bool) \/ ~(q':bool))
    ==> (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool) [51]
      by MIZ3_HOL_BRANCHES [] 16 (REPEAT STRIP_TAC),3,7,11,14,18,23,27,27,31,35,31,39,44,48,44,44;
    ~(q:bool) ==> (p:bool) ==> (p:bool) \/ (p':bool) [52]
    proof
      assume ~(q:bool) [53];
      assume (p:bool) [54];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),54,53;
    ~(q:bool) ==> (p:bool) ==> (p:bool) \/ ~(q':bool) [55]
    proof
      assume ~(q:bool) [56];
      assume (p:bool) [57];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),57,56;
    ~(q:bool) ==> (p:bool) ==> (p':bool) \/ ~(q:bool) [58]
    proof
      assume ~(q:bool) [59];
      assume (p:bool) [60];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),60,59;
    ~(q:bool) ==> (p:bool) ==> ~(q:bool) \/ ~(q':bool) [61]
    proof
      assume ~(q:bool) [62];
      assume (p:bool) [63];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),63,62;
    ~(q':bool) ==> (p':bool) ==> (p:bool) \/ (p':bool) [64]
    proof
      assume ~(q':bool) [65];
      assume (p':bool) [66];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),66,65;
    ~(q':bool) ==> (p':bool) ==> (p:bool) \/ ~(q':bool) [67]
    proof
      assume ~(q':bool) [68];
      assume (p':bool) [69];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),69,68;
    ~(q':bool) ==> (p':bool) ==> (p':bool) \/ ~(q:bool) [70]
    proof
      assume ~(q':bool) [71];
      assume (p':bool) [72];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),72,71;
    ~(q':bool) ==> (p':bool) ==> ~(q:bool) \/ ~(q':bool) [73]
    proof
      assume ~(q':bool) [74];
      assume (p':bool) [75];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REPEAT (ASM_REWRITE_TAC [])),75,74;
    (p:bool) /\ ~(q:bool) \/ (p':bool) /\ ~(q':bool)
    ==> ((p:bool) \/ (p':bool)) /\
        ((p:bool) \/ ~(q':bool)) /\
        ((p':bool) \/ ~(q:bool)) /\
        (~(q:bool) \/ ~(q':bool)) [76]
      by MIZ3_HOL_BRANCHES [] 8 (REPEAT STRIP_TAC),52,55,58,61,64,67,70,73;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),51,76;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

(************************************************************************
*									*
* Theorems about UNLESS_STMT						*
*									*
************************************************************************)

(*
 *  The reflexivity theorem:
 *
 *               p unless_stmt P in Prog
 *)
let UNLESS_STMT_thm0 = prove_thm
  ("UNLESS_STMT_thm0",
    `!p st (s:'a). (p UNLESS_STMT p)st s`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:124:4:UNLESS_STMT_thm0:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)->bool)->bool)
   (\(st :'a->'a).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
          (p :'a->bool)) (p :'a->bool)) (st :'a->'a)) (s :'a)))))))) [1]
proof
  let p be 'a->bool;
  let st be 'a->'a;
  let s be 'a;
  ~(p:'a->bool) (s:'a)
  ==> (p:'a->bool) (s:'a)
  ==> (p:'a->bool) ((st:'a->'a) (s:'a)) [2]
  proof
    assume ~(p:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (RES_TAC),4,3;
  (p:'a->bool) (s:'a) /\ ~(p:'a->bool) (s:'a)
  ==> (p:'a->bool) ((st:'a->'a) (s:'a)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS_STMT]),5;
|miz})));;

(*
 *  Theorem:
 *               p unless_stmt Q in stmt, q ==> r
 *              ------------------------------
 *                   p unless_stmt r in stmt
 *)

let UNLESS_STMT_thm1 = prove_thm
  ("UNLESS_STMT_thm1",
   `!(p:'a->bool) q r st.
      ((!s. (p UNLESS_STMT q) st s) /\ (!s. (q s) ==> (r s))) ==>
       (!s. (p UNLESS_STMT r) st s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:140:4:UNLESS_STMT_thm1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)->bool)->bool)
       (\(st :'a->'a).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (st :'a->'a)) (s :'a)))))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (p :'a->bool)) (r :'a->bool)) (st :'a->'a)) (s :'a))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(st :'a->'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (st :'a->'a))
                 (s :'a)))))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                ((r :'a->bool) (s :'a)))))))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)) (st :'a->'a)) (s :'a))))))))))))) [2]
  proof
    let q p r be 'a->bool;
    let st be 'a->'a;
    !(s:'a).
        ~(r:'a->bool) (s:'a)
        ==> (p:'a->bool) (s:'a)
        ==> (!(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a))
        ==> (!(s:'a).
                 (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                 ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                     (q:'a->bool) ((st:'a->'a) (s:'a)))
        ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
            (r:'a->bool) ((st:'a->'a) (s:'a)) [3]
    proof
      let s be 'a;
      assume ~(r:'a->bool) (s:'a) [4];
      assume (p:'a->bool) (s:'a) [5];
      assume !(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [6];
      assume !(s:'a).
                 (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                 ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                     (q:'a->bool) ((st:'a->'a) (s:'a)) [7];
      ~(q:'a->bool) (s:'a)
      ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
          (r:'a->bool) ((st:'a->'a) (s:'a)) [8]
      proof
        assume ~(q:'a->bool) (s:'a) [9];
        (p:'a->bool) ((st:'a->'a) (s:'a))
        ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
            (r:'a->bool) ((st:'a->'a) (s:'a)) [10]
        proof
          assume (p:'a->bool) ((st:'a->'a) (s:'a)) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,9,11;
        (q:'a->bool) ((st:'a->'a) (s:'a))
        ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
            (r:'a->bool) ((st:'a->'a) (s:'a)) [12]
        proof
          assume (q:'a->bool) ((st:'a->'a) (s:'a)) [13];
          (r:'a->bool) ((st:'a->'a) (s:'a))
          ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
              (r:'a->bool) ((st:'a->'a) (s:'a)) [14]
          proof
            assume (r:'a->bool) ((st:'a->'a) (s:'a)) [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,9,13,15;
          (p:'a->bool) ((st:'a->'a) (s:'a)) \/
          (r:'a->bool) ((st:'a->'a) (s:'a)) [16] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_ASSUME_TAC
  (REWRITE_RULE [ASSUME (parse_term "(q:'a->bool) ((st:'a->'a) s)")]
     (SPEC (parse_term "(st:'a->'a) s")
        (ASSUME (parse_term "!s:'a. q s ==> r s"))))),7,6,5,4,9,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,9,13,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (STRIP_ASSUME_TAC
  (REWRITE_RULE
     [ASSUME (parse_term "(p:'a->bool) s"); ASSUME (parse_term "~q (s:'a)")]
     (SPEC (parse_term "s:'a")
        (ASSUME (parse_term "!s:'a. p s /\\ ~q s ==> p (st s) \\/ q (st s)"))))),7,6,5,4,9,10,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (REWRITE_RULE [ASSUME (parse_term "~r (s:'a)")]
     (CONTRAPOS
        (SPEC (parse_term "s:'a") (ASSUME (parse_term "!s:'a. q s ==> r s")))))),7,6,5,4,8;
    (!(s:'a).
         (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
         ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
             (q:'a->bool) ((st:'a->'a) (s:'a))) /\
    (!(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a))
    ==> (!(s:'a).
             (p:'a->bool) (s:'a) /\ ~(r:'a->bool) (s:'a)
             ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                 (r:'a->bool) ((st:'a->'a) (s:'a))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS_STMT]),17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

(*
   Theorem:
                p unless_stmt Q in st, p' unless_stmt q' in st
               ------------------------------------------------
                        p\/p' unless_stmt q\/q' in st
*)
let UNLESS_STMT_thm2 = prove_thm
  ("UNLESS_STMT_thm2",
   `!p q p' q' (st:'a->'a).
    ((!s. (p UNLESS_STMT q) st s) /\ (!s. (p' UNLESS_STMT q') st s)) ==>
     (!s. ((p \/* p') UNLESS_STMT (q \/* q')) st s)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:163:4:UNLESS_STMT_thm2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(st :'a->'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (st :'a->'a))
                 (s :'a)))))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p' :'a->bool)) (q' :'a->bool)) (st :'a->'a))
                (s :'a))))))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool))) (st :'a->'a))
              (s :'a))))))))))))))) [1]
proof
  !(p:'a->bool) (q:'a->bool) (p':'a->bool) (q':'a->bool) (st:'a->'a).
      (!(s:'a).
           (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
           ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
               (q:'a->bool) ((st:'a->'a) (s:'a))) /\
      (!(s:'a).
           (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
           ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
               (q':'a->bool) ((st:'a->'a) (s:'a)))
      ==> (!(s:'a).
               ((p:'a->bool) (s:'a) \/ (p':'a->bool) (s:'a)) /\
               ~(q:'a->bool) (s:'a) /\
               ~(q':'a->bool) (s:'a)
               ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                   (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                   (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                   (q':'a->bool) ((st:'a->'a) (s:'a))) [2]
    by then_ (then_ (REPEAT STRIP_TAC) RES_TAC) (ASM_REWRITE_TAC []);
  !(p:'a->bool) (q:'a->bool) (p':'a->bool) (q':'a->bool) (st:'a->'a).
      (!(s:'a).
           (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
           ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
               (q:'a->bool) ((st:'a->'a) (s:'a))) /\
      (!(s:'a).
           (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
           ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
               (q':'a->bool) ((st:'a->'a) (s:'a)))
      ==> (!(s:'a).
               ((p:'a->bool) (s:'a) \/ (p':'a->bool) (s:'a)) /\
               ~((q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a))
               ==> ((p:'a->bool) ((st:'a->'a) (s:'a)) \/
                    (p':'a->bool) ((st:'a->'a) (s:'a))) \/
                   (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                   (q':'a->bool) ((st:'a->'a) (s:'a))) [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GEN_ALL (SYM (SPEC_ALL CONJ_ASSOC));
  SYM (SPEC_ALL DISJ_ASSOC);
  NOT_CLAUSES;
  DE_MORGAN_THM]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS_STMT; OR_def]),3;
|miz})));;

(*
  Conjunction Theorem:
               p unless_stmt Q in stmt, p' unless_stmt q' in stmt
     ------------------------------------------------------------------
     (p /\ p') unless_stmt (p /\ q') \/ (p' /\ q) \/ (q /\ q') in stmt
*)
let UNLESS_STMT_thm3 = prove_thm
  ("UNLESS_STMT_thm3",
   `!p q p' q' (st:'a->'a).
     ((!s. (p UNLESS_STMT q) st s) /\ (!s. (p' UNLESS_STMT q') st s)) ==>
      (!s. ((p /\* p') UNLESS_STMT
           (((p /\* q') \/* (p' /\* q)) \/* (q /\* q'))) st s)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:180:4:UNLESS_STMT_thm3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(st :'a->'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (st :'a->'a))
                 (s :'a)))))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p' :'a->bool)) (q' :'a->bool)) (st :'a->'a))
                (s :'a))))))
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
                   (q :'a->bool)) (q' :'a->bool)))) (st :'a->'a))
              (s :'a))))))))))))))) [1]
proof
  !(p:'a->bool) (q:'a->bool) (p':'a->bool) 
      (q':'a->bool) (st:'a->'a).
      (!(s:'a).
           (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
           ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
               (q:'a->bool) ((st:'a->'a) (s:'a))) /\
      (!(s:'a).
           (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
           ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
               (q':'a->bool) ((st:'a->'a) (s:'a)))
      ==> (!(s:'a).
               (p:'a->bool) (s:'a) /\
               (p':'a->bool) (s:'a) /\
               (~(p:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a)) /\
               (~(p':'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) /\
               (~(q:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a))
               ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                   (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                   (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                   (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                   (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                   (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                   (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                   (q':'a->bool) ((st:'a->'a) (s:'a))) [2]
  proof
    let p be 'a->bool;
    !(q:'a->bool) (p':'a->bool) (q':'a->bool) 
        (st:'a->'a).
        (!(s:'a).
             (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
             ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                 (q:'a->bool) ((st:'a->'a) (s:'a))) /\
        (!(s:'a).
             (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
             ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                 (q':'a->bool) ((st:'a->'a) (s:'a)))
        ==> (!(s:'a).
                 (p:'a->bool) (s:'a) /\
                 (p':'a->bool) (s:'a) /\
                 (~(p:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a)) /\
                 (~(p':'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) /\
                 (~(q:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a))
                 ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                     (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                     (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                     (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                     (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                     (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                     (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                     (q':'a->bool) ((st:'a->'a) (s:'a))) [3]
    proof
      let q be 'a->bool;
      !(p':'a->bool) (q':'a->bool) (st:'a->'a).
          (!(s:'a).
               (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                   (q:'a->bool) ((st:'a->'a) (s:'a))) /\
          (!(s:'a).
               (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
               ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                   (q':'a->bool) ((st:'a->'a) (s:'a)))
          ==> (!(s:'a).
                   (p:'a->bool) (s:'a) /\
                   (p':'a->bool) (s:'a) /\
                   (~(p:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a)) /\
                   (~(p':'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) /\
                   (~(q:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a))
                   ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                       (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                       (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                       (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                       (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                       (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                       (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                       (q':'a->bool) ((st:'a->'a) (s:'a))) [4]
      proof
        let p' be 'a->bool;
        !(q':'a->bool) (st:'a->'a).
            (!(s:'a).
                 (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                 ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                     (q:'a->bool) ((st:'a->'a) (s:'a))) /\
            (!(s:'a).
                 (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                 ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                     (q':'a->bool) ((st:'a->'a) (s:'a)))
            ==> (!(s:'a).
                     (p:'a->bool) (s:'a) /\
                     (p':'a->bool) (s:'a) /\
                     (~(p:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a)) /\
                     (~(p':'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) /\
                     (~(q:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a))
                     ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                         (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                         (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                         (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                         (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                         (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                         (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                         (q':'a->bool) ((st:'a->'a) (s:'a))) [5]
        proof
          let q' be 'a->bool;
          !(st:'a->'a).
              (!(s:'a).
                   (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                   ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                       (q:'a->bool) ((st:'a->'a) (s:'a))) /\
              (!(s:'a).
                   (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                   ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                       (q':'a->bool) ((st:'a->'a) (s:'a)))
              ==> (!(s:'a).
                       (p:'a->bool) (s:'a) /\
                       (p':'a->bool) (s:'a) /\
                       (~(p:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a)) /\
                       (~(p':'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) /\
                       (~(q:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a))
                       ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                           (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                           (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                           (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                           (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                           (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                           (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                           (q':'a->bool) ((st:'a->'a) (s:'a))) [6]
          proof
            let st be 'a->'a;
            (!(s:'a).
                 (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                 ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                     (q:'a->bool) ((st:'a->'a) (s:'a))) /\
            (!(s:'a).
                 (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                 ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                     (q':'a->bool) ((st:'a->'a) (s:'a)))
            ==> (!(s:'a).
                     (p:'a->bool) (s:'a) /\
                     (p':'a->bool) (s:'a) /\
                     (~(p:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a)) /\
                     (~(p':'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) /\
                     (~(q:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a))
                     ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                         (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                         (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                         (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                         (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                         (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                         (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                         (q':'a->bool) ((st:'a->'a) (s:'a))) [7]
            proof
              assume (!(s:'a).
                          (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                          ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                              (q:'a->bool) ((st:'a->'a) (s:'a))) /\
                     (!(s:'a).
                          (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                          ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                              (q':'a->bool) ((st:'a->'a) (s:'a))) [8];
              !(s:'a).
                  (p:'a->bool) (s:'a) /\
                  (p':'a->bool) (s:'a) /\
                  (~(p:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a)) /\
                  (~(p':'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) /\
                  (~(q:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a))
                  ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                      (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                      (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                      (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                      (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                      (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                      (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                      (q':'a->bool) ((st:'a->'a) (s:'a)) [9]
              proof
                let s be 'a;
                (p:'a->bool) (s:'a) /\
                (p':'a->bool) (s:'a) /\
                (~(p:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a)) /\
                (~(p':'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) /\
                (~(q:'a->bool) (s:'a) \/ ~(q':'a->bool) (s:'a))
                ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                    (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                    (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                    (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                    (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                    (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                    (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                    (q':'a->bool) ((st:'a->'a) (s:'a)) [10]
                proof
                  assume (p:'a->bool) (s:'a) /\
                         (p':'a->bool) (s:'a) /\
                         (~(p:'a->bool) (s:'a) \/
                          ~(q':'a->bool) (s:'a)) /\
                         (~(p':'a->bool) (s:'a) \/
                          ~(q:'a->bool) (s:'a)) /\
                         (~(q:'a->bool) (s:'a) \/
                          ~(q':'a->bool) (s:'a)) [11];
                  (!(s:'a).
                       (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                       ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                           (q:'a->bool) ((st:'a->'a) (s:'a)))
                  ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                      (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                      (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                      (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                      (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                      (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                      (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                      (q':'a->bool) ((st:'a->'a) (s:'a)) [12]
                  proof
                    assume !(s:'a).
                               (p:'a->bool) (s:'a) /\
                               ~(q:'a->bool) (s:'a)
                               ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                                   (q:'a->bool) ((st:'a->'a) (s:'a)) [13];
                    (!(s:'a).
                         (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                         ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                             (q':'a->bool) ((st:'a->'a) (s:'a)))
                    ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                        (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                        (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                        (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                        (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                        (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                        (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                        (q':'a->bool) ((st:'a->'a) (s:'a)) [14]
                    proof
                      assume !(s:'a).
                                 (p':'a->bool) (s:'a) /\
                                 ~(q':'a->bool) (s:'a)
                                 ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                                     (q':'a->bool) ((st:'a->'a) (s:'a)) [15];
                      ((p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                       ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                           (q:'a->bool) ((st:'a->'a) (s:'a)))
                      ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                          (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                          (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                          (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                          (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                          (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                          (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                          (q':'a->bool) ((st:'a->'a) (s:'a)) [16]
                      proof
                        assume (p:'a->bool) (s:'a) /\
                               ~(q:'a->bool) (s:'a)
                               ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                                   (q:'a->bool) ((st:'a->'a) (s:'a)) [17];
                        ((p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                         ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                             (q':'a->bool) ((st:'a->'a) (s:'a)))
                        ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                            (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                            (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                            (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                            (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                            (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                            (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                            (q':'a->bool) ((st:'a->'a) (s:'a)) [18]
                        proof
                          assume (p':'a->bool) (s:'a) /\
                                 ~(q':'a->bool) (s:'a)
                                 ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                                   (q':'a->bool) ((st:'a->'a) (s:'a)) [19];
                          (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                          (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                          (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                          (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                          (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                          (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                          (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                          (q':'a->bool) ((st:'a->'a) (s:'a))
                          ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                              (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                              (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                              (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                              (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                              (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                              (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                              (q':'a->bool) ((st:'a->'a) (s:'a)) [20]
                          proof
                            assume (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                                   (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                                   (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                                   (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                                   (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                                   (q:'a->bool) ((st:'a->'a) (s:'a)) \/
                                   (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                                   (q':'a->bool) ((st:'a->'a) (s:'a)) [21];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,11,13,15,17,19,21;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC (parse_term "(q':'a->bool) ((st:'a->'a) s)")
        (SPEC (parse_term "(p':'a->bool) ((st:'a->'a) s)")
           (SPEC (parse_term "(q':'a->bool) s")
              (SPEC (parse_term "(p':'a->bool) s")
                 (SPEC (parse_term "(q:'a->bool) ((st:'a->'a) s)")
                    (SPEC (parse_term "(p:'a->bool) ((st:'a->'a) s)")
                       (SPEC (parse_term "(q:'a->bool) s")
                          (SPEC (parse_term "(p:'a->bool) s")
                             IMP_IMP_CONJIMP_lemma)))))))))),8,11,13,15,17,19,20;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_ASSUME_TAC
  (SPEC_ALL
     (ASSUME
        (parse_term "(!s. p' s /\\ ~q' s ==> p'((st:'a->'a) s) \\/ q'(st s))")))),8,11,13,15,17,18;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_ASSUME_TAC
  (SPEC_ALL
     (ASSUME
        (parse_term "(!s. p s /\\ ~q s ==> p ((st:'a->'a) s) \\/ q (st s))")))),8,11,13,15,16;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (CONJUNCT2
     (ASSUME
        (parse_term
           "(!s. p s /\\ ~q s ==> p ((st:'a->'a) s) \\/ q (st s)) /\\\n           (!s. p' s /\\ ~q' s ==> p'((st:'a->'a) s) \\/ q'(st s))")))),8,11,13,14;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (CONJUNCT1
     (ASSUME
        (parse_term
           "(!s. p s /\\ ~q s ==> p ((st:'a->'a) s) \\/ q (st s)) /\\\n           (!s. p' s /\\ ~q' s ==> p'((st:'a->'a) s) \\/ q'(st s))")))),8,11,12;
              qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),8,10;
            qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),8,9;
          qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),7;
        qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(p:'a->bool) (q:'a->bool) (p':'a->bool) 
      (q':'a->bool) (st:'a->'a).
      (!(s:'a).
           (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
           ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
               (q:'a->bool) ((st:'a->'a) (s:'a))) /\
      (!(s:'a).
           (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
           ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
               (q':'a->bool) ((st:'a->'a) (s:'a)))
      ==> (!(s:'a).
               ((p:'a->bool) (s:'a) /\ (p':'a->bool) (s:'a)) /\
               ~(((p:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a) \/
                  (p':'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) \/
                 (q:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a))
               ==> (p:'a->bool) ((st:'a->'a) (s:'a)) /\
                   (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                   ((p:'a->bool) ((st:'a->'a) (s:'a)) /\
                    (q':'a->bool) ((st:'a->'a) (s:'a)) \/
                    (p':'a->bool) ((st:'a->'a) (s:'a)) /\
                    (q:'a->bool) ((st:'a->'a) (s:'a))) \/
                   (q:'a->bool) ((st:'a->'a) (s:'a)) /\
                   (q':'a->bool) ((st:'a->'a) (s:'a))) [22] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GEN_ALL (SYM (SPEC_ALL CONJ_ASSOC));
  SYM (SPEC_ALL DISJ_ASSOC);
  NOT_CLAUSES;
  DE_MORGAN_THM]),2;
  !(p:'a->bool) (q:'a->bool) (p':'a->bool) 
      (q':'a->bool) (st:'a->'a).
      (!(s:'a).
           (\(s:'a).
                (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
                ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
                    (q:'a->bool) ((st:'a->'a) (s:'a)))
           (s:'a)) /\
      (!(s:'a).
           (\(s:'a).
                (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
                ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
                    (q':'a->bool) ((st:'a->'a) (s:'a)))
           (s:'a))
      ==> (!(s:'a).
               (\(s:'a).
                    (\(s:'a).
                         (p:'a->bool) (s:'a) /\ (p':'a->bool) (s:'a))
                    (s:'a) /\
                    ~(\(s:'a).
                          (\(s:'a).
                               (\(s:'a).
                                    (p:'a->bool) (s:'a) /\
                                    (q':'a->bool) (s:'a))
                               (s:'a) \/
                               (\(s:'a).
                                    (p':'a->bool) (s:'a) /\
                                    (q:'a->bool) (s:'a))
                               (s:'a))
                          (s:'a) \/
                          (\(s:'a).
                               (q:'a->bool) (s:'a) /\
                               (q':'a->bool) (s:'a))
                          (s:'a))
                     (s:'a)
                    ==> (\(s:'a).
                             (p:'a->bool) (s:'a) /\
                             (p':'a->bool) (s:'a))
                        ((st:'a->'a) (s:'a)) \/
                        (\(s:'a).
                             (\(s:'a).
                                  (\(s:'a).
                                     (p:'a->bool) (s:'a) /\
                                     (q':'a->bool) (s:'a))
                                  (s:'a) \/
                                  (\(s:'a).
                                     (p':'a->bool) (s:'a) /\
                                     (q:'a->bool) (s:'a))
                                  (s:'a))
                             (s:'a) \/
                             (\(s:'a).
                                  (q:'a->bool) (s:'a) /\
                                  (q':'a->bool) (s:'a))
                             (s:'a))
                        ((st:'a->'a) (s:'a)))
               (s:'a)) [23]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (DEPTH_CONV BETA_CONV))),22;
qed
  by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [UNLESS_STMT; AND_def; OR_def]),23;
|miz})));;

(*
  Disjunction Theorem:
               p unless_stmt Q in stmt, p' unless_stmt q' in stmt
     ------------------------------------------------------------------
     (p \/ p') unless_stmt (~p /\ q') \/ (~p' /\ q) \/ (q /\ q') in stmt
*)
let UNLESS_STMT_thm4 = prove_thm
  ("UNLESS_STMT_thm4",
   `!p q p' q' (st:'a->'a).
     ((!s. (p UNLESS_STMT q) st s) /\ (!s. (p' UNLESS_STMT q') st s)) ==>
      (!s. ((p \/* p') UNLESS_STMT
            ((((Not p) /\* q') \/* ((Not p') /\* q)) \/* (q /\* q')))
           st s)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:220:4:UNLESS_STMT_thm4:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->'a)->bool)->bool)
         (\(st :'a->'a).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (st :'a->'a))
                 (s :'a)))))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p' :'a->bool)) (q' :'a->bool)) (st :'a->'a))
                (s :'a))))))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                    (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))) (st :'a->'a))
              (s :'a))))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
          (((!) :(('a->'a)->bool)->bool)
           (\(st :'a->'a).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)) (st :'a->'a))
                   (s :'a)))))
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p' :'a->bool)) (q' :'a->bool)) (st :'a->'a))
                  (s :'a))))))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                       (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                      (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool)))) (st :'a->'a))
                (s :'a))))))))))))))) [2]
  proof
    let p p' q q' be 'a->bool;
    let st be 'a->'a;
    (!(s:'a).
     (\(s:'a).
          (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
          ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
              (q:'a->bool) ((st:'a->'a) (s:'a)))
     (s:'a)) /\
    (!(s:'a).
     (\(s:'a).
          (p':'a->bool) (s:'a) /\ ~(q':'a->bool) (s:'a)
          ==> (p':'a->bool) ((st:'a->'a) (s:'a)) \/
              (q':'a->bool) ((st:'a->'a) (s:'a)))
     (s:'a))
    ==> (!(s:'a).
         (\(s:'a).
              (\(s:'a). (p:'a->bool) (s:'a) \/ (p':'a->bool) (s:'a))
              (s:'a) /\
              ~(\(s:'a).
                    (\(s:'a).
                         (\(s:'a).
                              (\(s:'a). ~(p:'a->bool) (s:'a)) (s:'a) /\
                              (q':'a->bool) (s:'a))
                         (s:'a) \/
                         (\(s:'a).
                              (\(s:'a). ~(p':'a->bool) (s:'a)) (s:'a) /\
                              (q:'a->bool) (s:'a))
                         (s:'a))
                    (s:'a) \/
                    (\(s:'a).
                         (q:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a))
                    (s:'a))
               (s:'a)
              ==> (\(s:'a).
                       (p:'a->bool) (s:'a) \/ (p':'a->bool) (s:'a))
                  ((st:'a->'a) (s:'a)) \/
                  (\(s:'a).
                       (\(s:'a).
                            (\(s:'a).
                                 (\(s:'a). ~(p:'a->bool) (s:'a)) (s:'a) /\
                                 (q':'a->bool) (s:'a))
                            (s:'a) \/
                            (\(s:'a).
                                 (\(s:'a). ~(p':'a->bool) (s:'a))
                                 (s:'a) /\
                                 (q:'a->bool) (s:'a))
                            (s:'a))
                       (s:'a) \/
                       (\(s:'a).
                            (q:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a))
                       (s:'a))
                  ((st:'a->'a) (s:'a)))
         (s:'a)) [3]
      by MIZ3_HOL_RAW (fun () -> (fun _ -> (MESON_TAC [])));
  qed
    by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [UNLESS_STMT; AND_def; OR_def; NOT_def1]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let UNLESS_STMT_thm5_lemma1 = TAC_PROOF
  (([],
   `!p q r. (p ==> q) ==> (p \/ r ==> q \/ r)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:231:4:UNLESS_STMT_thm5_lemma1:0", {miz|!(p:bool) (q:bool) (r:bool).
    ((p:bool) ==> (q:bool))
    ==> (p:bool) \/ (r:bool)
    ==> (q:bool) \/ (r:bool) [1]
proof
  !(p:bool) (q:bool) (r:bool).
      (p:bool) ==> ((p:bool) ==> (q:bool)) ==> (q:bool) \/ (r:bool) [2]
  proof
    let p q r be bool;
    assume (p:bool) [3];
    assume (p:bool) ==> (q:bool) [4];
    (q:bool) ==> (q:bool) \/ (r:bool) [5]
    proof
      assume (q:bool) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),4,3,5;
  !(p:bool) (q:bool) (r:bool).
      (r:bool) ==> ((p:bool) ==> (q:bool)) ==> (q:bool) \/ (r:bool) [7]
  proof
    let p q r be bool;
    assume (r:bool) [8];
    assume (p:bool) ==> (q:bool) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),9,8;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
|miz})));;

let UNLESS_STMT_thm5_lemma2 = TAC_PROOF
  (([],
   `!(P:num->('a->bool)) q s. ((?n. P n s) \/ q s) = (?n. P n s \/ q s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:238:4:UNLESS_STMT_thm5_lemma2:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(n :num). (((P :num->'a->bool) (n :num)) (s :'a)))))
         ((q :'a->bool) (s :'a))))
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((\/) :bool->bool->bool)
           (((P :num->'a->bool) (n :num)) (s :'a)))
          ((q :'a->bool) (s :'a)))))))))))) [1]
proof
  let P be num->'a->bool;
  let q be 'a->bool;
  let s be 'a;
  !(n:num).
      (P:num->'a->bool) (n:num) (s:'a)
      ==> (?(n:num).
               (P:num->'a->bool) (n:num) (s:'a) \/ (q:'a->bool) (s:'a)) [2]
  proof
    let n be num;
    assume (P:num->'a->bool) (n:num) (s:'a) [3];
    (P:num->'a->bool) (n:num) (s:'a) \/ (q:'a->bool) (s:'a) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),3,4;
  (q:'a->bool) (s:'a)
  ==> (?(n:num).
           (P:num->'a->bool) (n:num) (s:'a) \/ (q:'a->bool) (s:'a)) [5]
  proof
    assume (q:'a->bool) (s:'a) [6];
    !(n:num). (P:num->'a->bool) (n:num) (s:'a) \/ (q:'a->bool) (s:'a) [7]
    proof
      let n be num;
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),6,7;
  (?(n:num). (P:num->'a->bool) (n:num) (s:'a)) \/ (q:'a->bool) (s:'a)
  ==> (?(n:num).
           (P:num->'a->bool) (n:num) (s:'a) \/ (q:'a->bool) (s:'a)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
  !(n:num).
      (P:num->'a->bool) (n:num) (s:'a)
      ==> (?(n:num). (P:num->'a->bool) (n:num) (s:'a)) \/
          (q:'a->bool) (s:'a) [9]
  proof
    let n be num;
    assume (P:num->'a->bool) (n:num) (s:'a) [10];
    ?(n:num). (P:num->'a->bool) (n:num) (s:'a) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),10,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ1_TAC),10,11;
  (q:'a->bool) (s:'a)
  ==> (?(n:num). (P:num->'a->bool) (n:num) (s:'a)) \/
      (q:'a->bool) (s:'a) [12]
  proof
    assume (q:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ2_TAC),13,13;
  (?(n:num). (P:num->'a->bool) (n:num) (s:'a) \/ (q:'a->bool) (s:'a))
  ==> (?(n:num). (P:num->'a->bool) (n:num) (s:'a)) \/
      (q:'a->bool) (s:'a) [14]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),9,12;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),8,14;
|miz})));;

let UNLESS_STMT_thm5 = prove_thm
  ("UNLESS_STMT_thm5",
   `!(P:num->('a->bool)) q st.
          (!m. (!s. ((P m) UNLESS_STMT q)st s)) ==>
               (!s. ((\s. ?n. P n s) UNLESS_STMT q)st s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:253:4:UNLESS_STMT_thm5:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(m :num).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                ((P :num->'a->bool) (m :num))) (q :'a->bool))
              (st :'a->'a)) (s :'a)))))))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
             (\(s :'a).
              (((?) :(num->bool)->bool)
               (\(n :num). (((P :num->'a->bool) (n :num)) (s :'a))))))
            (q :'a->bool)) (st :'a->'a)) (s :'a))))))))))) [1]
proof
  let P be num->'a->bool;
  let q be 'a->bool;
  let st be 'a->'a;
  !(n:num) (s:'a).
      ~(q:'a->bool) (s:'a)
      ==> (P:num->'a->bool) (n:num) (s:'a)
      ==> (!(m:num) (s:'a).
               (P:num->'a->bool) (m:num) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (P:num->'a->bool) (m:num) ((st:'a->'a) (s:'a)) \/
                   (q:'a->bool) ((st:'a->'a) (s:'a)))
      ==> (?(n:num). (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a))) \/
          (q:'a->bool) ((st:'a->'a) (s:'a)) [2]
  proof
    let n be num;
    let s be 'a;
    assume ~(q:'a->bool) (s:'a) [3];
    assume (P:num->'a->bool) (n:num) (s:'a) [4];
    assume !(m:num) (s:'a).
               (P:num->'a->bool) (m:num) (s:'a) /\ ~(q:'a->bool) (s:'a)
               ==> (P:num->'a->bool) (m:num) ((st:'a->'a) (s:'a)) \/
                   (q:'a->bool) ((st:'a->'a) (s:'a)) [5];
    (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a))
    ==> (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) \/
        (q:'a->bool) ((st:'a->'a) (s:'a)) [6]
    proof
      assume (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7;
    (q:'a->bool) ((st:'a->'a) (s:'a))
    ==> (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a))
    ==> (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) \/
        (q:'a->bool) ((st:'a->'a) (s:'a)) [8]
    proof
      assume (q:'a->bool) ((st:'a->'a) (s:'a)) [9];
      assume (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,9;
    (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a))
    ==> (q:'a->bool) ((st:'a->'a) (s:'a))
    ==> (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) \/
        (q:'a->bool) ((st:'a->'a) (s:'a)) [11]
    proof
      assume (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) [12];
      assume (q:'a->bool) ((st:'a->'a) (s:'a)) [13];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,13,12;
    (q:'a->bool) ((st:'a->'a) (s:'a))
    ==> (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) \/
        (q:'a->bool) ((st:'a->'a) (s:'a)) [14]
    proof
      assume (q:'a->bool) ((st:'a->'a) (s:'a)) [15];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,15;
    (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) \/
    (q:'a->bool) ((st:'a->'a) (s:'a)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 4 (RES_TAC),5,4,3,6,8,11,14;
    ?(n:num).
        (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a)) \/
        (q:'a->bool) ((st:'a->'a) (s:'a)) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),5,4,3,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNLESS_STMT_thm5_lemma2]),5,4,3,17;
  (!(m:num) (s:'a).
       (P:num->'a->bool) (m:num) (s:'a) /\ ~(q:'a->bool) (s:'a)
       ==> (P:num->'a->bool) (m:num) ((st:'a->'a) (s:'a)) \/
           (q:'a->bool) ((st:'a->'a) (s:'a)))
  ==> (!(s:'a).
           (?(n:num). (P:num->'a->bool) (n:num) (s:'a)) /\
           ~(q:'a->bool) (s:'a)
           ==> (?(n:num).
                    (P:num->'a->bool) (n:num) ((st:'a->'a) (s:'a))) \/
               (q:'a->bool) ((st:'a->'a) (s:'a))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS_STMT]),18;
|miz})));;

let UNLESS_STMT_thm6 = prove_thm
  ("UNLESS_STMT_thm6",
   `!(p:'a->bool) q r (st:'a->'a).
      (!s. (p UNLESS_STMT q) st s) ==>
         (!s. ((p \/* r) UNLESS_STMT (q \/* r)) st s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:267:4:UNLESS_STMT_thm6:0", {miz|(((!) :(('a->bool)->bool)->bool)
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
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (p :'a->bool)) (q :'a->bool)) (st :'a->'a)) (s :'a)))))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (st :'a->'a)) (s :'a))))))))))))) [1]
proof
  let p q r be 'a->bool;
  let st be 'a->'a;
  (!(s:'a).
       (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
       ==> (p:'a->bool) ((st:'a->'a) (s:'a)) \/
           (q:'a->bool) ((st:'a->'a) (s:'a)))
  ==> (!(s:'a).
           ((p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\
           ~((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))
           ==> ((p:'a->bool) ((st:'a->'a) (s:'a)) \/
                (r:'a->bool) ((st:'a->'a) (s:'a))) \/
               (q:'a->bool) ((st:'a->'a) (s:'a)) \/
               (r:'a->bool) ((st:'a->'a) (s:'a))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNLESS_STMT; OR_def]),2;
|miz})));;

(*
 Theorems about UNLESS
*)

(*
  The reflexivity theorem:
               p unless p in Prog
*)

let UNLESS_thm1 = prove_thm
  ("UNLESS_thm1",
   `!(p:'a->bool) Pr. (p UNLESS p) Pr`,
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:285:4:UNLESS_thm1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))))) [1]
proof
  let p be 'a->bool;
  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
     (p :'a->bool)) (p :'a->bool)) (NIL :('a->'a)list)) [2]
    by PURE_REWRITE_TAC [UNLESS];
  (((!) :(('a->'a)->bool)->bool)
   (\(h :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(t :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (p :'a->bool)) (t :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (p :'a->bool))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
         (t :('a->'a)list)))))))) [3]
  proof
    let h be 'a->'a;
    let t be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (p :'a->bool)) (t :('a->'a)list)) [4];
    !(s:'a).
        ~(p:'a->bool) (s:'a)
        ==> (p:'a->bool) (s:'a)
        ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
            (p:'a->bool) ((h:'a->'a) (s:'a)) [5]
    proof
      let s be 'a;
      assume ~(p:'a->bool) (s:'a) [6];
      assume (p:'a->bool) (s:'a) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),4,7,6;
    !(s:'a).
        (p:'a->bool) (s:'a) /\ ~(p:'a->bool) (s:'a)
        ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
            (p:'a->bool) ((h:'a->'a) (s:'a)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
    !(s:'a).
        (\(s:'a).
             (p:'a->bool) (s:'a) /\ ~(p:'a->bool) (s:'a)
             ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
                 (p:'a->bool) ((h:'a->'a) (s:'a)))
        (s:'a) [9]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (DEPTH_CONV BETA_CONV))),4,8;
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
          (p :'a->bool)) (p :'a->bool)) (h :'a->'a)) (s :'a)))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (PURE_REWRITE_TAC [UNLESS_STMT]),4,9;
    ((((/\) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
            (p :'a->bool)) (p :'a->bool)) (h :'a->'a)) (s :'a)))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (p :'a->bool)) (t :('a->'a)list))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (PURE_REWRITE_TAC [UNLESS]),4,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz})));;

(*
*  The anti reflexivity theorem:
*
*               p unless ~p in Prog
*)
let UNLESS_thm2 = prove_thm
  ("UNLESS_thm2",
   (`!(p:'a->bool) Pr. (p UNLESS (Not p)) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:302:4:UNLESS_thm2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
     (Pr :('a->'a)list)))))) [1]
proof
  let p be 'a->bool;
  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
     (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
   (NIL :('a->'a)list)) [2] by PURE_REWRITE_TAC [UNLESS];
  (((!) :(('a->'a)->bool)->bool)
   (\(h :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(t :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
         (t :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
         (t :('a->'a)list)))))))) [3]
  proof
    let h be 'a->'a;
    let t be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (p :'a->bool)))
            (t :('a->'a)list)) [4];
    !(s:'a).
        ~ ~(p:'a->bool) (s:'a)
        ==> (p:'a->bool) (s:'a)
        ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
            ~(p:'a->bool) ((h:'a->'a) (s:'a)) [5]
    proof
      let s be 'a;
      assume ~ ~(p:'a->bool) (s:'a) [6];
      assume (p:'a->bool) (s:'a) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [EXCLUDED_MIDDLE]),4,7,6;
    !(s:'a).
        (p:'a->bool) (s:'a) /\ ~ ~(p:'a->bool) (s:'a)
        ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
            ~(p:'a->bool) ((h:'a->'a) (s:'a)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
    !(s:'a).
        (\(s:'a).
             (p:'a->bool) (s:'a) /\
             ~(\(s:'a). ~(p:'a->bool) (s:'a)) (s:'a)
             ==> (p:'a->bool) ((h:'a->'a) (s:'a)) \/
                 (\(s:'a). ~(p:'a->bool) (s:'a)) ((h:'a->'a) (s:'a)))
        (s:'a) [9]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (DEPTH_CONV BETA_CONV))),4,8;
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
          (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        (h :'a->'a)) (s :'a)))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (PURE_REWRITE_TAC [UNLESS_STMT; NOT_def1]),4,9;
    ((((/\) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (h :'a->'a)) (s :'a)))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
      (t :('a->'a)list))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (PURE_REWRITE_TAC [UNLESS]),4,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz})));;

(*
  The unless implies theorem:
               p unless q in Pr, q ==> r
              ---------------------------
                   p unless r in Pr
*)
let UNLESS_thm3 = prove_thm
  ("UNLESS_thm3",
   `!(p:'a->bool) q r Pr.
      (((p UNLESS q) Pr) /\ (!s. (q s) ==> (r s))) ==> ((p UNLESS r) Pr)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:320:4:UNLESS_thm3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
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
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))))))) [2]
  proof
    let q be 'a->bool;
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))))) [3]
    proof
      let r be 'a->bool;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
            ((r :'a->bool) (s :'a)))))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (r :'a->bool)) (NIL :('a->'a)list))) [4]
        by REWRITE_TAC [UNLESS];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                  ((r :'a->bool) (s :'a)))))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))))
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool))
                (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                  (h :'a->'a)) (t :('a->'a)list))))
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                 ((r :'a->bool) (s :'a)))))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool))
             (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
               (h :'a->'a)) (t :('a->'a)list))))))))) [5]
      proof
        let h be 'a->'a;
        let t be ('a->'a)list;
        assume ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                  (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      ((q :'a->bool) (s :'a))) ((r :'a->bool) (s :'a)))))))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))) [6];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
             ((r :'a->bool) (s :'a))))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (r :'a->bool)) (h :'a->'a)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)))))) [7]
        proof
          assume !(s:'a). (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [8];
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [9];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [10];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)))
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (p :'a->bool)) (r :'a->bool)) (h :'a->'a)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)))) [11]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)) [12];
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (r :'a->bool)) (h :'a->'a)) (s :'a)))) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (IMP_RES_TAC UNLESS_STMT_thm1),6,10,9,8,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,9,8,12,13;
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (r :'a->bool)) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list))) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),6,10,9,8,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,9,8,14;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))))))
         ((((/\) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)) (h :'a->'a)) (s :'a)))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (r :'a->bool)) (t :('a->'a)list)))) [15]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),6,15;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

(*
  Conjunction Theorem:
               p unless q in Pr, p' unless q' in Pr
     -----------------------------------------------------------
     (p /\ p') unless (p /\ q') \/ (p' /\ q) \/ (q /\ q') in Pr
*)
let UNLESS_thm4 = prove_thm
  ("UNLESS_thm4",
   `!(p:'a->bool) q p' q' Pr.
      (((p UNLESS q) Pr) /\ ((p' UNLESS q') Pr)) ==>
        (((p /\* p') UNLESS
         (((p /\* q') \/* (p' /\* q)) \/* (q /\* q'))) Pr)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:339:4:UNLESS_thm4:0", {miz|(((!) :(('a->bool)->bool)->bool)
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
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
                (q :'a->bool)) (q' :'a->bool)))) (Pr :('a->'a)list))))))) [4]
      proof
        let q' be 'a->bool;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool)) (NIL :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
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
          by REWRITE_TAC [UNLESS];
        (((!) :(('a->'a)->bool)->bool)
         (\(h :'a->'a).
          (((!) :(('a->'a)list->bool)->bool)
           (\(t :('a->'a)list).
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list))))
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
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list))))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p' :'a->bool)) (q' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (h :'a->'a)) (t :('a->'a)list)))))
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
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p' :'a->bool)) (q' :'a->bool))
                     (t :('a->'a)list))))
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
                   (t :('a->'a)list))) [7];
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
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))))) [8]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [9];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                      (s :'a)))) [10];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [11];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))) [12];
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
                   (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))) [13]
            proof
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
                      (t :('a->'a)list)) [14];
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
                 (s :'a)))) [15]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (IMP_RES_TAC UNLESS_STMT_thm3),7,12,11,10,9,14;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,12,11,10,9,14,15;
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
                  (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),7,12,11,10,9,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,12,11,10,9,16;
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
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                  (s :'a)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))))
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
                 (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))) [17]
            by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,8;
        qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),7,17;
      qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
    qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

(*
  Disjunction Theorem:
               p unless q in Pr, p' unless q' in Pr
     -------------------------------------------------------------
     (p \/ p') unless (~p /\ q') \/ (~p' /\ q) \/ (q /\ q') in Pr
*)
let UNLESS_thm5 = prove_thm
  ("UNLESS_thm5",
   `!(p:'a->bool) q p' q' Pr.
        (((p UNLESS q) Pr) /\ ((p' UNLESS q') Pr))
      ==>
        (((p \/* p') UNLESS
	  ((((Not p) /\* q') \/* ((Not p') /\* q)) \/* (q /\* q'))) Pr)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:360:4:UNLESS_thm5:0", {miz|(((!) :(('a->bool)->bool)->bool)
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                  (q' :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                 (q :'a->bool))))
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                  (q' :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                 (q :'a->bool))))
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                  (q' :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                 (q :'a->bool))))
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                  (q' :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                 (q :'a->bool))))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool)))) (Pr :('a->'a)list))))))) [4]
      proof
        let q' be 'a->bool;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool)) (NIL :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (p' :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                (q' :'a->bool)))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
               (q :'a->bool))))
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool)))) (NIL :('a->'a)list))) [5]
          by REWRITE_TAC [UNLESS];
        (((!) :(('a->'a)->bool)->bool)
         (\(h :'a->'a).
          (((!) :(('a->'a)list->bool)->bool)
           (\(t :('a->'a)list).
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                      (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                     (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool))
                  (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                    (h :'a->'a)) (t :('a->'a)list))))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p' :'a->bool)) (q' :'a->bool))
                 (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                   (h :'a->'a)) (t :('a->'a)list)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                    (q :'a->bool))))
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
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       (p' :'a->bool)) (q' :'a->bool))
                     (t :('a->'a)list))))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                         (q' :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                        (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))))
                   (t :('a->'a)list))) [7];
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
              ((((/\) :bool->bool->bool)
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (p' :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                          (q' :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                         (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
                   (s :'a)))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                      (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                     (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))))))) [8]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p' :'a->bool)) (q' :'a->bool))
                    (t :('a->'a)list)) [9];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                      (s :'a)))) [10];
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [11];
            assume (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                      (s :'a)))) [12];
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                    (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))
             ((((/\) :bool->bool->bool)
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                         (q' :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                        (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
                  (s :'a)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                    (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))) [13]
            proof
              assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             ((Not :('a->bool)->'a->bool)
                              (p :'a->bool))) (q' :'a->bool)))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            ((Not :('a->bool)->'a->bool)
                             (p' :'a->bool))) (q :'a->bool))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool))))
                      (t :('a->'a)list)) [14];
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (p' :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                        (q' :'a->bool)))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                       (q :'a->bool))))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
                 (s :'a)))) [15]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (IMP_RES_TAC UNLESS_STMT_thm4),7,12,11,10,9,14;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,12,11,10,9,14,15;
            ((((/\) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (p' :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                        (q' :'a->bool)))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                       (q :'a->bool))))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
                 (s :'a)))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p' :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                    (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                   (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list))) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),7,12,11,10,9,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,12,11,10,9,16;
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
               (((!) :('a->bool)->bool)
                (\(s :'a).
                 ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                     (p' :'a->bool)) (q' :'a->bool)) (h :'a->'a))
                  (s :'a)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool)) (t :('a->'a)list)))))
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                       (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                      (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool)))) (h :'a->'a))
                (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (p' :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                   (q' :'a->bool)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                  (q :'a->bool))))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (q' :'a->bool)))) (t :('a->'a)list)))) [17]
            by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,8;
        qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),7,17;
      qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
    qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

(*
  Simple Conjunction Theorem:
               p unless q in Pr, p' unless q' in Pr
              -------------------------------------------
                    (p /\ p') unless (q \/ q') in Pr
*)
let UNLESS_thm6 = prove_thm
  ("UNLESS_thm6",
   `!(p:'a->bool) q p' q' Pr.
      (((p UNLESS q) Pr) /\ ((p' UNLESS q') Pr)) ==>
         (((p /\* p') UNLESS (q \/* q')) Pr)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:382:4:UNLESS_thm6:0", {miz|(((!) :(('a->bool)->bool)->bool)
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (q' :'a->bool))) (Pr :('a->'a)list))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
          (((!) :(('a->'a)list->bool)->bool)
           (\(Pr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list)))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool))) (Pr :('a->'a)list)))))))))))))) [2]
  proof
    let p p' q q' be 'a->bool;
    let Pr be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list)) [3];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (p' :'a->bool)))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (q' :'a->bool))) (Pr :('a->'a)list))) [5]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))) [6];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (p' :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q' :'a->bool)))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               (p' :'a->bool)) (q :'a->bool))))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (q' :'a->bool)))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (p' :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (q' :'a->bool))) (Pr :('a->'a)list))) [7]
      proof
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
                (Pr :('a->'a)list)) [8];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p' :'a->bool)) (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool))) (s :'a)))
             (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool)) (s :'a))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (p' :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (q' :'a->bool))) (Pr :('a->'a)list))) [9]
        proof
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q' :'a->bool)))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p' :'a->bool)) (q :'a->bool))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (q' :'a->bool))) (s :'a)))
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool)) (s :'a))))) [10];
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
                   (q :'a->bool)) (q' :'a->bool)))) (Pr :('a->'a)list)))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool)) (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))) (s :'a)))
                (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)) (s :'a)))))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (q' :'a->bool))) (Pr :('a->'a)list))) [11]
          proof
            assume ((((/\) :bool->bool->bool)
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
                    (Pr :('a->'a)list)))
                   (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (q' :'a->bool)))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p' :'a->bool)) (q :'a->bool))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool))) (s :'a)))
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool)) (s :'a)))))) [12];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "(p:'a->bool) /\\* p'";
        parse_term
          "((((p:'a->bool) /\\* q') \\/* (p' /\\* q)) \\/* (q /\\* q'))";
        parse_term "(q:'a->bool) \\/* q'";
        parse_term "Pr:('a->'a)list"] UNLESS_thm3)]),4,3,6,8,10,12;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term
           "(((p:'a->bool) /\\* p') UNLESS\n\t     (((p /\\* q') \\/* (p' /\\* q)) \\/* (q /\\* q')))Pr";
        parse_term
          "!s. ((((p:'a->bool) /\\* q') \\/* (p' /\\* q)) \\/* (q /\\* q'))s ==>\n                (q \\/* q')s"]
        AND_INTRO_THM))),4,3,6,8,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "p:'a->bool";
     parse_term "q:'a->bool";
     parse_term "p':'a->bool";
     parse_term "q':'a->bool"] IMPLY_WEAK_lemma1)),4,3,6,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC (UNDISCH_ALL (SPEC_ALL UNLESS_thm4))),4,3,6,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS q)Pr";
        parse_term "((p':'a->bool) UNLESS q')Pr"] AND_INTRO_THM))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

(*
  Simple Disjunction Theorem:
               p unless Q in Pr, p' unless q' in Pr
             ---------------------------------------
                 (p \/ p') unless (q \/ q') in Pr
*)
let UNLESS_thm7 = prove_thm
  ("UNLESS_thm7",
   `!(p:'a->bool) q p' q' Pr.
         (((p UNLESS q) Pr) /\ ((p' UNLESS q') Pr)) ==>
             (((p \/* p') UNLESS (q \/* q')) Pr)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:414:4:UNLESS_thm7:0", {miz|(((!) :(('a->bool)->bool)->bool)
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
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (q' :'a->bool))) (Pr :('a->'a)list))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
          (((!) :(('a->'a)list->bool)->bool)
           (\(Pr :('a->'a)list).
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list)))
             ((((==>) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool))) (Pr :('a->'a)list)))))))))))))) [2]
  proof
    let p p' q q' be 'a->bool;
    let Pr be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list)) [3];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (p' :'a->bool)))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (q' :'a->bool))) (Pr :('a->'a)list))) [5]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p' :'a->bool)) (q' :'a->bool)) (Pr :('a->'a)list))) [6];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (p' :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                ((Not :('a->bool)->'a->bool) (p :'a->bool)))
               (q' :'a->bool)))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
              (q :'a->bool))))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (q' :'a->bool)))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (p' :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (q' :'a->bool))) (Pr :('a->'a)list))) [7]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                      (q' :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                     (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool))))
                (Pr :('a->'a)list)) [8];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                    (q' :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                   (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool))) (s :'a)))
             (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool)) (s :'a))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (p' :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (q' :'a->bool))) (Pr :('a->'a)list))) [9]
        proof
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                           (q' :'a->bool)))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                          (q :'a->bool))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (q' :'a->bool))) (s :'a)))
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool)) (s :'a))))) [10];
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (q' :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                    (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))) (Pr :('a->'a)list)))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                       (q' :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                      (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))) (s :'a)))
                (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)) (s :'a)))))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p' :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (q' :'a->bool))) (Pr :('a->'a)list))) [11]
          proof
            assume ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (p' :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                          (q' :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((Not :('a->bool)->'a->bool) (p' :'a->bool)))
                         (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))))
                    (Pr :('a->'a)list)))
                   (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             ((Not :('a->bool)->'a->bool)
                              (p :'a->bool))) (q' :'a->bool)))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            ((Not :('a->bool)->'a->bool)
                             (p' :'a->bool))) (q :'a->bool))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool))) (s :'a)))
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool)) (s :'a)))))) [12];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (STRIP_ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "(p:'a->bool) \\/* p'";
        parse_term
          "(((Not (p:'a->bool)) /\\* q') \\/* ((Not p') /\\* q)) \\/* (q /\\* q')";
        parse_term "(q:'a->bool) \\/* q'";
        parse_term "Pr:('a->'a)list"] UNLESS_thm3))),4,3,6,8,10,12;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term
           "(((p:'a->bool) \\/* p') UNLESS\n               ((((Not p) /\\* q') \\/* ((Not p') /\\* q)) \\/* (q /\\* q')))\n               Pr";
        parse_term
          "!s. ((((Not (p:'a->bool)) /\\* q') \\/* ((Not p') /\\* q)) \\/*\n                    (q /\\* q'))s ==> (q \\/* q')s"]
        AND_INTRO_THM))),4,3,6,8,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "p:'a->bool";
     parse_term "q:'a->bool";
     parse_term "p':'a->bool";
     parse_term "q':'a->bool"] IMPLY_WEAK_lemma2)),4,3,6,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC (UNDISCH_ALL (SPEC_ALL UNLESS_thm5))),4,3,6,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS q)Pr";
        parse_term "((p':'a->bool) UNLESS q')Pr"] AND_INTRO_THM))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

(*
  Cancellation Theorem:
               p unless Q in Pr, q unless r in Pr
              ------------------------------------
                    (p \/ q) unless r in Pr
*)
let UNLESS_thm8 = prove_thm
  ("UNLESS_thm8",
   `!(p:'a->bool) q r Pr.
     (((p UNLESS q) Pr) /\ ((q UNLESS r) Pr)) ==>
     (((p \/* q) UNLESS r) Pr)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:447:4:UNLESS_thm8:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (q :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list)))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (q :'a->bool))) (r :'a->bool))
             (Pr :('a->'a)list)))))))))))) [2]
  proof
    let p q r be 'a->bool;
    let Pr be ('a->'a)list;
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list)) [3];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (q :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list))) [5]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (q :'a->bool)) (r :'a->bool)) (Pr :('a->'a)list))) [6];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (q :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                ((Not :('a->bool)->'a->bool) (p :'a->bool)))
               (r :'a->bool)))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               ((Not :('a->bool)->'a->bool) (q :'a->bool)))
              (q :'a->bool))))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool)))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list))) [7]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                      (r :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                     (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool)))) (Pr :('a->'a)list)) [8];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                    (r :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                   (q :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (s :'a)))
             ((r :'a->bool) (s :'a))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list))) [9]
        proof
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                           (r :'a->bool)))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                          (q :'a->bool))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (r :'a->bool))) (s :'a)))
                    ((r :'a->bool) (s :'a))))) [10];
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (r :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool)))) (Pr :('a->'a)list)))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                       (r :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                      (q :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))) (s :'a)))
                ((r :'a->bool) (s :'a)))))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool))) (r :'a->bool))
            (Pr :('a->'a)list))) [11]
          proof
            assume ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                          (r :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                         (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (r :'a->bool))))
                    (Pr :('a->'a)list)))
                   (((!) :('a->bool)->bool)
                   (\(s :'a).
                    ((((==>) :bool->bool->bool)
                      (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             ((Not :('a->bool)->'a->bool)
                              (p :'a->bool))) (r :'a->bool)))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                           (q :'a->bool))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (r :'a->bool))) (s :'a)))
                     ((r :'a->bool) (s :'a)))))) [12];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (STRIP_ASSUME_TAC
  (UNDISCH_ALL
     (SPEC_ALL
        (SPECL
           [parse_term "((p:'a->bool) \\/* q)";
           parse_term
             "((((Not (p:'a->bool)) /\\* r) \\/* ((Not q) /\\* q)) \\/*\n               (q /\\* r))";
           parse_term "r:'a->bool"] UNLESS_thm3)))),4,3,6,8,10,12;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term
           "(((p:'a->bool) \\/* q) UNLESS\n           ((((Not p) /\\* r) \\/* ((Not q) /\\* q)) \\/* (q /\\* r))) Pr";
        parse_term
          "!s:'a. ((((Not p) /\\* r) \\/* ((Not q) /\\* q)) \\/*\n                      (q /\\* r))s ==> r s"]
        AND_INTRO_THM))),4,3,6,8,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "p:'a->bool";
     parse_term "q:'a->bool";
     parse_term "r:'a->bool"] IMPLY_WEAK_lemma3)),4,3,6,8,9;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC_ALL
        (SPECL
           [parse_term "p:'a->bool";
           parse_term "q:'a->bool";
           parse_term "q:'a->bool";
           parse_term "r:'a->bool"] UNLESS_thm5)))),4,3,6,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS q)Pr";
        parse_term "((q:'a->bool) UNLESS r)Pr"] AND_INTRO_THM))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

(*
  Corollaries
*)
let UNLESS_cor1 = prove_thm
  ("UNLESS_cor1",
   `!(p:'a->bool) q Pr. (!s. p s ==> q s) ==> ((p UNLESS q) Pr)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:479:4:UNLESS_cor1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((q :'a->bool) (s :'a))))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))))))))) [1]
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume !(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) [2];
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))) [3]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((q :'a->bool) (s :'a)))))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))) [5]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 ((q :'a->bool) (s :'a)))))) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm3)]),2,4,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS p)Pr";
        parse_term "!s:'a. p s ==> q s"] AND_INTRO_THM))),2,4,5;
qed by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (SPEC_ALL UNLESS_thm1)),2,3;
|miz})));;

let UNLESS_cor2 = prove_thm
  ("UNLESS_cor2",
   (`!(p:'a->bool) q Pr. (!s. (Not p)s ==> q s) ==> ((p UNLESS q) Pr)`),
    (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:491:4:UNLESS_cor2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))
           ((q :'a->bool) (s :'a))))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))))))))) [1]
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  assume !(s:'a).
             (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a)
             ==> (q:'a->bool) (s:'a) [2];
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
     (Pr :('a->'a)list)))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))) [3]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (p :'a->bool)))
            (Pr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
         (Pr :('a->'a)list)))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool)
           (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))
          ((q :'a->bool) (s :'a)))))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))) [5]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                (Pr :('a->'a)list)))
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((==>) :bool->bool->bool)
                  (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))
                 ((q :'a->bool) (s :'a)))))) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC
  [UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "Not (p:'a->bool)";
        parse_term "q:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm3)]),2,4,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS (Not p))Pr";
        parse_term "!s:'a. (Not p) s ==> q s"] AND_INTRO_THM))),2,4,5;
qed by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (SPEC_ALL UNLESS_thm2)),2,3;
|miz})));;

let UNLESS_cor3a = TAC_PROOF
  (([],
   (`!(p:'a->bool) q r Pr.
          (p UNLESS (q \/* r)) Pr ==>
          ((p /\* (Not q)) UNLESS (q \/* r)) Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:505:4:UNLESS_cor3a:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (q :'a->bool))))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p q r be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       ((Not :('a->bool)->'a->bool) (q :'a->bool)))
      ((Not :('a->bool)->'a->bool)
       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
     (Pr :('a->'a)list)))
   ((((==>) :bool->bool->bool)
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (r :'a->bool))) (Pr :('a->'a)list)))
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        ((Not :('a->bool)->'a->bool) (q :'a->bool))))
      ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
       (r :'a->bool))) (Pr :('a->'a)list)))) [2]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((Not :('a->bool)->'a->bool) (q :'a->bool)))
             ((Not :('a->bool)->'a->bool)
              ((Not :('a->bool)->'a->bool) (q :'a->bool))))
            (Pr :('a->'a)list)) [3];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool))) (Pr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((Not :('a->bool)->'a->bool) (q :'a->bool))) (q :'a->bool))
        (Pr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool))) (Pr :('a->'a)list)))) [4]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)) [5];
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((Not :('a->bool)->'a->bool) (q :'a->bool)))
               (q :'a->bool)) (Pr :('a->'a)list)) [6];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((Not :('a->bool)->'a->bool) (q :'a->bool))) (q :'a->bool))
          (Pr :('a->'a)list))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           ((Not :('a->bool)->'a->bool) (q :'a->bool))))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (Pr :('a->'a)list))) [7]
      proof
        assume ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                  (q :'a->bool)) (Pr :('a->'a)list))) [8];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              ((Not :('a->bool)->'a->bool) (q :'a->bool))))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (q :'a->bool)))
           (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (q :'a->bool))))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))) [9]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool))
                     ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (r :'a->bool))) (q :'a->bool)))
                  (Pr :('a->'a)list)) [10];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q :'a->bool))) (r :'a->bool)))
             (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (q :'a->bool))))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (Pr :('a->'a)list))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [OR_OR_lemma]),6,5,8;
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool)))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (q :'a->bool))))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (Pr :('a->'a)list))) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GEN_ALL (SYM (SPEC_ALL OR_ASSOC_lemma))]),6,5,8,11;
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (q :'a->bool)))
             (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (q :'a->bool))))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (Pr :('a->'a)list))) [13] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC
  [SPECL [parse_term "(q:'a->bool) \\/* r"; parse_term "q:'a->bool"]
     OR_COMM_lemma]),6,5,8,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(((p:'a->bool) /\\* (Not q)) UNLESS\n                    ((q \\/* r) \\/* q))Pr")),6,5,8,10,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "((q:'a->bool) \\/* r)";
        parse_term "(Not (q:'a->bool))";
        parse_term "q:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm6))),6,5,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS (q \\/* r))Pr";
        parse_term "((Not (q:'a->bool)) UNLESS q)Pr"] AND_INTRO_THM))),6,5,7;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((Not :('a->bool)->'a->bool) (q :'a->bool))) (q :'a->bool))
       (Pr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (Pr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool))) (Pr :('a->'a)list)))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),4;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((Not :('a->bool)->'a->bool) (q :'a->bool)))
        ((Not :('a->bool)->'a->bool)
         ((Not :('a->bool)->'a->bool) (q :'a->bool))))
       (Pr :('a->'a)list)))
     ((((==>) :bool->bool->bool)
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (Pr :('a->'a)list)))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool))) (Pr :('a->'a)list)))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_NOT_lemma]),14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "((Not (q:'a->bool)) UNLESS (Not(Not q)))Pr")),3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC
  (SPECL [parse_term "Not (q:'a->bool)"; parse_term "Pr:('a->'a)list"]
     UNLESS_thm2)),2;
|miz})));;

let UNLESS_cor3b = TAC_PROOF
  (([],
   (`!(p:'a->bool) q r Pr.
      ((p /\* (Not q)) UNLESS (q \/* r)) Pr ==> (p UNLESS (q \/* r)) Pr`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:532:4:UNLESS_cor3b:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              ((Not :('a->bool)->'a->bool) (q :'a->bool))))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p q r be 'a->bool;
  let Pr be ('a->'a)list;
  assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (q :'a->bool))))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list)) [2];
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (q :'a->bool)))
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       (q :'a->bool))) (Pr :('a->'a)list)))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (r :'a->bool))) (Pr :('a->'a)list))) [3]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool)))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool))) (Pr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          (((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (q :'a->bool)) (s :'a))) ((q :'a->bool) (s :'a))))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (r :'a->bool))) (Pr :('a->'a)list))) [5]
    proof
      assume (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)) (s :'a)))
                ((q :'a->bool) (s :'a))))) [6];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool)))
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (q :'a->bool))) (Pr :('a->'a)list)))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((==>) :bool->bool->bool)
             (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool)) (s :'a)))
            ((q :'a->bool) (s :'a)))))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (Pr :('a->'a)list))) [7]
      proof
        assume ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list)))
                (((!) :('a->bool)->bool)
                 (\(s :'a).
                  ((((==>) :bool->bool->bool)
                    (((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (s :'a)))
                   ((q :'a->bool) (s :'a)))))) [8];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool))) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))) [9]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q :'a->bool))) (q :'a->bool))
                  (Pr :('a->'a)list)) [10];
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool))) (q :'a->bool))
              (Pr :('a->'a)list))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (Pr :('a->'a)list))) [11]
          proof
            assume ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (r :'a->bool)))
                    (Pr :('a->'a)list)))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool))) (q :'a->bool))
                   (Pr :('a->'a)list))) [12];
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool))
                    ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q :'a->bool))))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool))) (q :'a->bool)))
               (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [13]
            proof
              assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool))
                           ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q :'a->bool))))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (r :'a->bool)))
                        (q :'a->bool))) (Pr :('a->'a)list)) [14];
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (r :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list))) [15]
              proof
                assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        (p :'a->bool))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (r :'a->bool)))
                       (Pr :('a->'a)list)) [16];
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [OR_COMM_lemma]),2,4,6,8,10,12,16,16;
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q :'a->bool))) (r :'a->bool)))
                 (Pr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (r :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list))) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [OR_OR_lemma]),2,4,6,8,10,12,15;
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))))
                 (Pr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (r :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list))) [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GEN_ALL (SYM (SPEC_ALL OR_ASSOC_lemma))]),2,4,6,8,10,12,17;
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool))) (q :'a->bool)))
                 (Pr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [OR_COMM_lemma]),2,4,6,8,10,12,18;
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q :'a->bool))))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool))) (q :'a->bool)))
                 (Pr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list))) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AND_COMPL_OR_lemma]),2,4,6,8,10,12,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "((((p:'a->bool) /\\* (Not q)) \\/* (p /\\* q)) UNLESS\n        ((q \\/* r) \\/* q))Pr")),2,4,6,8,10,12,14,20;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) /\\* (Not q))";
        parse_term "((q:'a->bool) \\/* r)";
        parse_term "((p:'a->bool) /\\* q)";
        parse_term "q:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm7))),2,4,6,8,10,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "(((p:'a->bool) /\\* (Not q)) UNLESS (q \\/* r))Pr";
        parse_term "(((p:'a->bool) /\\* q) UNLESS q)Pr"] AND_INTRO_THM))),2,4,6,8,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "(p:'a->bool) /\\* q";
        parse_term "(p:'a->bool) /\\* q";
        parse_term "q:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm3))),2,4,6,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "(((p:'a->bool) /\\* q) UNLESS (p /\\* q))Pr";
        parse_term "!s:'a. (p /\\* q)s ==> q s"] AND_INTRO_THM))),2,4,6,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (SPECL [parse_term "p:'a->bool"; parse_term "q:'a->bool"]
     AND_IMPLY_WEAK_lemma)),2,4,5;
qed by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC
  (SPECL [parse_term "(p:'a->bool) /\\* q"; parse_term "Pr:('a->'a)list"]
     UNLESS_thm1)),2,3;
|miz})));;

let UNLESS_cor3 = prove_thm
  ("UNLESS_cor3",
   (`!(p:'a->bool) q r Pr.
         ((p /\* (Not q)) UNLESS (q \/* r)) Pr = (p UNLESS (q \/* r)) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:568:4:UNLESS_cor3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((=) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              ((Not :('a->bool)->'a->bool) (q :'a->bool))))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1] by REWRITE_TAC
  [IMP_ANTISYM_RULE (SPEC_ALL UNLESS_cor3b) (SPEC_ALL UNLESS_cor3a)];
|miz})));;

let UNLESS_cor4 = prove_thm
  ("UNLESS_cor4",
   (`!(p:'a->bool) q r Pr.
               ((p \/* q) UNLESS r) Pr ==> (p UNLESS (q \/* r)) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:575:4:UNLESS_cor4:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p q r be 'a->bool;
  let Pr be ('a->'a)list;
  assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list)) [2];
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       ((Not :('a->bool)->'a->bool) (q :'a->bool)))
      ((Not :('a->bool)->'a->bool)
       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
     (Pr :('a->'a)list)))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (r :'a->bool))) (Pr :('a->'a)list))) [3]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((Not :('a->bool)->'a->bool) (q :'a->bool)))
             ((Not :('a->bool)->'a->bool)
              ((Not :('a->bool)->'a->bool) (q :'a->bool))))
            (Pr :('a->'a)list)) [4];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((Not :('a->bool)->'a->bool) (q :'a->bool))) (q :'a->bool))
       (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (r :'a->bool))) (Pr :('a->'a)list))) [5]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((Not :('a->bool)->'a->bool) (q :'a->bool)))
               (q :'a->bool)) (Pr :('a->'a)list)) [6];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool))) (r :'a->bool)) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((Not :('a->bool)->'a->bool) (q :'a->bool))) (q :'a->bool))
          (Pr :('a->'a)list))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (Pr :('a->'a)list))) [7]
      proof
        assume ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q :'a->bool))) (r :'a->bool))
                  (Pr :('a->'a)list)))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                  (q :'a->bool)) (Pr :('a->'a)list))) [8];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (q :'a->bool)))
              ((Not :('a->bool)->'a->bool) (q :'a->bool))))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
             (q :'a->bool))) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))) [9]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q :'a->bool)))
                     ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (r :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list)) [10];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
              (q :'a->bool))) (Pr :('a->'a)list))) [11]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)) [12];
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC
  [SPECL [parse_term "r:'a->bool"; parse_term "q:'a->bool"] OR_COMM_lemma]),2,6,8,12,12;
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
              (q :'a->bool))) (Pr :('a->'a)list))) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNLESS_cor3]),2,6,8,11;
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (r :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (Pr :('a->'a)list))) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC
  [SPECL [parse_term "r:'a->bool"; parse_term "q:'a->bool"] OR_COMM_lemma]),2,6,8,13;
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (r :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (Pr :('a->'a)list))) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [OR_NOT_AND_lemma]),2,6,8,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "((((p:'a->bool) \\/* q) /\\* (Not q)) UNLESS\n                    (r \\/* q))Pr")),2,6,8,10,15;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC_ALL
        (SPECL
           [parse_term "((p:'a->bool) \\/* q)";
           parse_term "r:'a->bool";
           parse_term "(Not (q:'a->bool))";
           parse_term "q:'a->bool"] UNLESS_thm6)))),2,6,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC_ALL
        (SPECL
           [parse_term "(((p:'a->bool) \\/* q) UNLESS r)Pr";
           parse_term "((Not (q:'a->bool)) UNLESS q)Pr"] AND_INTRO_THM)))),2,6,7;
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((Not :('a->bool)->'a->bool) (q :'a->bool)))
        ((Not :('a->bool)->'a->bool)
         ((Not :('a->bool)->'a->bool) (q :'a->bool))))
       (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (r :'a->bool))) (Pr :('a->'a)list))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_NOT_lemma]),2,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "((Not (q:'a->bool)) UNLESS (Not(Not q)))Pr")),2,4,16;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (SPEC_ALL (SPEC (parse_term "Not (q:'a->bool)") UNLESS_thm2))),2,3;
|miz})));;

let UNLESS_cor5 = prove_thm
  ("UNLESS_cor5",
   (`!(p:'a->bool) Pr. (p UNLESS True) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:603:4:UNLESS_cor5:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (True :'a->bool)) (Pr :('a->'a)list)))))) [1]
proof
  let p be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (True :'a->bool)) (Pr :('a->'a)list))) [2]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)) [3];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
       (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (True :'a->bool)) (Pr :('a->'a)list))) [4]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (Pr :('a->'a)list)) [5];
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (Pr :('a->'a)list))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (True :'a->bool)) (Pr :('a->'a)list))) [6]
      proof
        assume ((((/\) :bool->bool->bool)
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (Pr :('a->'a)list))) [7];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (p :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             ((Not :('a->bool)->'a->bool) (p :'a->bool))))
           (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (True :'a->bool)) (Pr :('a->'a)list))) [8]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (p :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool))
                    ((Not :('a->bool)->'a->bool) (p :'a->bool))))
                  (Pr :('a->'a)list)) [9];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (p :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (p :'a->bool))))
             (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (True :'a->bool)) (Pr :('a->'a)list))) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [AND_AND_lemma; P_OR_NOT_P_lemma]),3,5,7;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(((p:'a->bool) /\\* p) UNLESS (p \\/* (Not p)))Pr")),3,5,7,9,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC_ALL
        (SPECL
           [parse_term "p:'a->bool";
           parse_term "p:'a->bool";
           parse_term "p:'a->bool";
           parse_term "(Not (p:'a->bool))"] UNLESS_thm6)))),3,5,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS p)Pr";
        parse_term "((p:'a->bool) UNLESS (Not p))Pr"] AND_INTRO_THM))),3,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (SPEC_ALL UNLESS_thm2)),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (SPEC_ALL UNLESS_thm1)),2;
|miz})));;

let UNLESS_cor6 = prove_thm
  ("UNLESS_cor6",
   (`!(p:'a->bool) Pr. (True UNLESS p) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:620:4:UNLESS_cor6:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))))) [1]
proof
  let p be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [2]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)) [3];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        ((Not :('a->bool)->'a->bool)
         ((Not :('a->bool)->'a->bool) (p :'a->bool))))
       (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [4]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((Not :('a->bool)->'a->bool) (p :'a->bool)))
               ((Not :('a->bool)->'a->bool)
                ((Not :('a->bool)->'a->bool) (p :'a->bool))))
              (Pr :('a->'a)list)) [5];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool))) (p :'a->bool))
         (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [6]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (p :'a->bool)) (Pr :('a->'a)list)) [7];
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (p :'a->bool)) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [8]
        proof
          assume ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (p :'a->bool)) (Pr :('a->'a)list)))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [9];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                (p :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p :'a->bool))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [10]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                       (p :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p :'a->bool)))
                    (Pr :('a->'a)list)) [11];
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool))))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p :'a->bool))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [OR_OR_lemma; P_OR_NOT_P_lemma]),3,7,9;
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                  (p :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p :'a->bool))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC [OR_COMM_lemma]),3,7,9,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(((Not (p:'a->bool)) \\/* p) UNLESS (p \\/* p))Pr")),3,7,9,11,13;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC_ALL
        (SPECL
           [parse_term "(Not (p:'a->bool))";
           parse_term "p:'a->bool";
           parse_term "p:'a->bool";
           parse_term "p:'a->bool"] UNLESS_thm7)))),3,7,9,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((Not (p:'a->bool)) UNLESS p)Pr";
        parse_term "((p:'a->bool) UNLESS p)Pr"] AND_INTRO_THM))),3,7,8;
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          ((Not :('a->bool)->'a->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool))))
         (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (True :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_NOT_lemma]),3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "((Not (p:'a->bool)) UNLESS (Not(Not p)))Pr")),3,5,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (SPEC_ALL (SPEC (parse_term "(Not (p:'a->bool))") UNLESS_thm2))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (SPEC_ALL UNLESS_thm1)),2;
|miz})));;

let UNLESS_cor7 = prove_thm
  ("UNLESS_cor7",
   (`!(p:'a->bool) Pr. (False UNLESS p) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:641:4:UNLESS_cor7:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))))) [1]
proof
  let p be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [2]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)) [3];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        ((Not :('a->bool)->'a->bool)
         ((Not :('a->bool)->'a->bool) (p :'a->bool))))
       (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [4]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((Not :('a->bool)->'a->bool) (p :'a->bool)))
               ((Not :('a->bool)->'a->bool)
                ((Not :('a->bool)->'a->bool) (p :'a->bool))))
              (Pr :('a->'a)list)) [5];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool))) (p :'a->bool))
         (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [6]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (p :'a->bool)) (Pr :('a->'a)list)) [7];
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (p :'a->bool)) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [8]
        proof
          assume ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (p :'a->bool)) (Pr :('a->'a)list)))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [9];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                (p :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (p :'a->bool))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [10]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                       (p :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p :'a->bool)))
                    (Pr :('a->'a)list)) [11];
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (p :'a->bool))))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p :'a->bool))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [OR_OR_lemma; P_AND_NOT_P_lemma]),3,7,9;
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                  (p :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (p :'a->bool))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC [AND_COMM_lemma]),3,7,9,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(((Not (p:'a->bool)) /\\* p) UNLESS (p \\/* p))Pr")),3,7,9,11,13;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPEC_ALL
        (SPECL
           [parse_term "(Not (p:'a->bool))";
           parse_term "p:'a->bool";
           parse_term "p:'a->bool";
           parse_term "p:'a->bool"] UNLESS_thm6)))),3,7,9,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((Not (p:'a->bool)) UNLESS p)Pr";
        parse_term "((p:'a->bool) UNLESS p)Pr"] AND_INTRO_THM))),3,7,8;
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          ((Not :('a->bool)->'a->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool))))
         (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (False :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_NOT_lemma]),3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "((Not (p:'a->bool)) UNLESS (Not(Not p)))Pr")),3,5,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (SPEC_ALL (SPEC (parse_term "(Not (p:'a->bool))") UNLESS_thm2))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (SPEC_ALL UNLESS_thm1)),2;
|miz})));;

let HeJiFeng_lemma1 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q p'.
     (!s. p s /\ ~q s) ==> (!s. p' s) ==> (!s. p s \/ q s) ==>
         (!s. p s /\ ~q s ==> p' s /\ ~q s)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:662:4:HeJiFeng_lemma1:0", {miz|!(p:'a->bool) (q:'a->bool) (p':'a->bool).
    (!(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a))
    ==> (!(s:'a). (p':'a->bool) (s:'a))
    ==> (!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
    ==> (!(s:'a).
             (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
             ==> (p':'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)) [1]
proof
  !(p:'a->bool) (q:'a->bool) (p':'a->bool) (s:'a).
      ~(q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
      ==> (!(s:'a). (p':'a->bool) (s:'a))
      ==> (!(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a))
      ==> (p':'a->bool) (s:'a) [2]
  proof
    let p q p' be 'a->bool;
    let s be 'a;
    assume ~(q:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
    assume !(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [5];
    assume !(s:'a). (p':'a->bool) (s:'a) [6];
    assume !(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a) [7];
    (p':'a->bool) (s:'a) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),7,6,5,4,3,8;
  !(s:'a) (p':'a->bool) (p:'a->bool) (q:'a->bool).
      (q:'a->bool) (s:'a)
      ==> ~(q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
      ==> (!(s:'a). (p':'a->bool) (s:'a))
      ==> (!(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a))
      ==> (F:bool) [9]
  proof
    let s be 'a;
    let p' p q be 'a->bool;
    assume (q:'a->bool) (s:'a) [10];
    assume ~(q:'a->bool) (s:'a) [11];
    assume (p:'a->bool) (s:'a) [12];
    assume !(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [13];
    assume !(s:'a). (p':'a->bool) (s:'a) [14];
    assume !(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a) [15];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (RES_TAC),15,14,13,12,11,10;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
|miz})));;

let HeJiFeng_lemma2 = TAC_PROOF
  (([],
   (`!(p:'a->bool) q p'.
     (!s. p s /\ ~q s) ==> (!s. p' s) ==> (!s. p s \/ q s) ==>
         (!s. p' s /\ ~q s ==> p s /\ ~q s)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:669:4:HeJiFeng_lemma2:0", {miz|!(p:'a->bool) (q:'a->bool) (p':'a->bool).
    (!(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a))
    ==> (!(s:'a). (p':'a->bool) (s:'a))
    ==> (!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
    ==> (!(s:'a).
             (p':'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)
             ==> (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)) [1]
proof
  !(p':'a->bool) (q:'a->bool) (p:'a->bool) (s:'a).
      ~(q:'a->bool) (s:'a)
      ==> (p':'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
      ==> (!(s:'a). (p':'a->bool) (s:'a))
      ==> (!(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a))
      ==> (p:'a->bool) (s:'a) [2]
  proof
    let p' q p be 'a->bool;
    let s be 'a;
    assume ~(q:'a->bool) (s:'a) [3];
    assume (p':'a->bool) (s:'a) [4];
    assume !(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [5];
    assume !(s:'a). (p':'a->bool) (s:'a) [6];
    assume !(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a) [7];
    (p:'a->bool) (s:'a) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RES_TAC),7,6,5,4,3,8;
  !(s:'a) (p':'a->bool) (p:'a->bool) (q:'a->bool).
      (q:'a->bool) (s:'a)
      ==> ~(q:'a->bool) (s:'a)
      ==> (p':'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
      ==> (!(s:'a). (p':'a->bool) (s:'a))
      ==> (!(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a))
      ==> (F:bool) [9]
  proof
    let s be 'a;
    let p' p q be 'a->bool;
    assume (q:'a->bool) (s:'a) [10];
    assume ~(q:'a->bool) (s:'a) [11];
    assume (p':'a->bool) (s:'a) [12];
    assume !(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [13];
    assume !(s:'a). (p':'a->bool) (s:'a) [14];
    assume !(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a) [15];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (RES_TAC),15,14,13,12,11,10;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
|miz})));;

let HeJiFeng_lemma = TAC_PROOF
  (([],
   (`!(p:'a->bool) q p'.
     (!s. p s /\ ~q s) ==> (!s. p' s) ==> (!s. p s \/ q s) ==>
         (!s. p s /\ ~q s <=> p' s /\ ~q s)`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:676:4:HeJiFeng_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           (((~) :bool->bool) ((q :'a->bool) (s :'a)))))))
       ((((==>) :bool->bool->bool)
         (((!) :('a->bool)->bool) (\(s :'a). ((p' :'a->bool) (s :'a)))))
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             ((q :'a->bool) (s :'a))))))
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((=) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
            ((((/\) :bool->bool->bool) ((p' :'a->bool) (s :'a)))
             (((~) :bool->bool) ((q :'a->bool) (s :'a)))))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a))))))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a). ((p' :'a->bool) (s :'a)))))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))))
             ((((=) :bool->bool->bool)
               ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                (((~) :bool->bool) ((q :'a->bool) (s :'a)))))
              ((((/\) :bool->bool->bool) ((p' :'a->bool) (s :'a)))
               (((~) :bool->bool) ((q :'a->bool) (s :'a)))))))))))))))) [2]
  proof
    let p p' q be 'a->bool;
    let s be 'a;
    assume !(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [3];
    assume !(s:'a). (p':'a->bool) (s:'a) [4];
    assume !(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a) [5];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [IMP_ANTISYM_RULE
     (SPEC_ALL (UNDISCH (UNDISCH (UNDISCH (SPEC_ALL HeJiFeng_lemma1)))))
     (SPEC_ALL (UNDISCH (UNDISCH (UNDISCH (SPEC_ALL HeJiFeng_lemma2)))))]),5,4,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

let HeJiFeng_lemma_f = (Miz3_inline.open_theorem 3 "@binding:Unity/mk_unless.ml:686:4:HeJiFeng_lemma_f:0" {miz|parameter p p' q be 'a->bool;
(!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
==> (!(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a))
==> (!(s:'a). (p':'a->bool) (s:'a))
==> ((\(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)) =
     (\(s:'a). (p':'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a))) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL (MK_ABS (UNDISCH_ALL (SPEC_ALL HeJiFeng_lemma))))";
|miz});;

let UNLESS_cor8 = prove_thm
  ("UNLESS_cor8",
   (`!(p:'a->bool) q p' Pr.
       (!s. p s /\ ~q s) ==> (!s. p' s) ==> (!s. p s \/ q s)
            ==> (((p  /\* (Not q)) UNLESS q) Pr =
                 ((p' /\* (Not q)) UNLESS q) Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:688:4:UNLESS_cor8:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             (((~) :bool->bool) ((q :'a->bool) (s :'a)))))))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a). ((p' :'a->bool) (s :'a)))))
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a))))))
           ((((=) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool))
                 ((Not :('a->bool)->'a->bool) (q :'a->bool))))
               (q :'a->bool)) (Pr :('a->'a)list)))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p' :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              (q :'a->bool)) (Pr :('a->'a)list)))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->'a)list->bool)->bool)
         (\(Pr :('a->'a)list).
          ((((==>) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a))))))
           ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a). ((p' :'a->bool) (s :'a)))))
            ((((==>) :bool->bool->bool)
              (((!) :('a->bool)->bool)
               (\(s :'a).
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 (((~) :bool->bool) ((q :'a->bool) (s :'a)))))))
             ((((=) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool))
                   ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                 (q :'a->bool)) (Pr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p' :'a->bool))
                  ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                (q :'a->bool)) (Pr :('a->'a)list)))))))))))))) [2]
  proof
    let p p' q be 'a->bool;
    let Pr be ('a->'a)list;
    assume !(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [3];
    assume !(s:'a). (p':'a->bool) (s:'a) [4];
    assume !(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a) [5];
    ((((=) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
     (\(s :'a).
      ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
       (((~) :bool->bool) ((q :'a->bool) (s :'a)))))) (q :'a->bool))
    (Pr :('a->'a)list)))
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
    (\(s :'a).
     ((((/\) :bool->bool->bool) ((p' :'a->bool) (s :'a)))
      (((~) :bool->bool) ((q :'a->bool) (s :'a)))))) (q :'a->bool))
    (Pr :('a->'a)list))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [HeJiFeng_lemma_f]),5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [AND_def; OR_def; NOT_def1]),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

(*
  Corollary of generalized cancellation
*)
let UNLESS_cor9 = prove_thm
  ("UNLESS_cor9",
   (`!(p:'a->bool) q p' q' r r' Pr.
     ((p \/* p') UNLESS (q \/* r)) Pr /\ ((q \/* q') UNLESS (p \/* r')) Pr ==>
            ((p \/* p' \/* q \/* q') UNLESS ((p /\* q) \/* r \/* r')) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:702:4:UNLESS_cor9:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(r :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(r' :'a->bool).
            (((!) :(('a->'a)list->bool)->bool)
             (\(Pr :('a->'a)list).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r' :'a->bool)))
                  (Pr :('a->'a)list))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p' :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool)))))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (r :'a->bool)) (r' :'a->bool))))
                (Pr :('a->'a)list))))))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p' :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          (((!) :(('a->bool)->bool)->bool)
           (\(r :'a->bool).
            (((!) :(('a->bool)->bool)->bool)
             (\(r' :'a->bool).
              (((!) :(('a->'a)list->bool)->bool)
               (\(Pr :('a->'a)list).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (p' :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (r :'a->bool)))
                     (Pr :('a->'a)list)))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (r' :'a->bool)))
                    (Pr :('a->'a)list))))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p' :'a->bool))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool)))))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (r :'a->bool)) (r' :'a->bool))))
                  (Pr :('a->'a)list))))))))))))))))) [2]
  proof
    let p' q' p q r r' be 'a->bool;
    let Pr be ('a->'a)list;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (p' :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
           (r :'a->bool))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
           (q' :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (r' :'a->bool))) (Pr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p' :'a->bool))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
           (q' :'a->bool)))))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool)))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
         (r' :'a->bool)))) (Pr :('a->'a)list))) [3]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (p' :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool))) (Pr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (q' :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (r' :'a->bool))) (Pr :('a->'a)list))) [4];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (p' :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool))))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                ((Not :('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (p' :'a->bool))))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r' :'a->bool))))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               ((Not :('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool)))))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r' :'a->bool))))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p' :'a->bool))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool)))))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (q :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
           (r' :'a->bool)))) (Pr :('a->'a)list))) [5]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (p' :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q' :'a->bool))))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool))))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (r' :'a->bool))))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (q' :'a->bool))))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (r :'a->bool)))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r' :'a->bool)))))
                (Pr :('a->'a)list)) [6];
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (p' :'a->bool))))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r' :'a->bool))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((Not :('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (q' :'a->bool))))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool)))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (r' :'a->bool)))) (s :'a)))
             (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (r :'a->bool)) (r' :'a->bool))) (s :'a))))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               (p' :'a->bool))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q' :'a->bool)))))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
             (r' :'a->bool)))) (Pr :('a->'a)list))) [7]
        proof
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((==>) :bool->bool->bool)
                     (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            ((Not :('a->bool)->'a->bool)
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (p' :'a->bool))))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (r' :'a->bool))))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           ((Not :('a->bool)->'a->bool)
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              (q :'a->bool)) (q' :'a->bool))))
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (r :'a->bool)))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (r :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (r' :'a->bool)))) (s :'a)))
                    (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (r :'a->bool)) (r' :'a->bool))) (s :'a))))) [8];
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool))))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (p' :'a->bool))))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (r' :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (q' :'a->bool))))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (r :'a->bool)))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (r :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r' :'a->bool)))))
               (Pr :('a->'a)list)))
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((==>) :bool->bool->bool)
                 (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (p' :'a->bool))))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (r' :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (q' :'a->bool))))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (r :'a->bool)))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (r :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (r' :'a->bool)))) (s :'a)))
                (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (r :'a->bool)) (r' :'a->bool))) (s :'a)))))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p' :'a->bool))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (q' :'a->bool)))))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (q :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (r :'a->bool)) (r' :'a->bool)))) (Pr :('a->'a)list))) [9]
          proof
            assume ((((/\) :bool->bool->bool)
                     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (p' :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (q' :'a->bool))))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             ((Not :('a->bool)->'a->bool)
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                (p :'a->bool)) (p' :'a->bool))))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              (p :'a->bool)) (r' :'a->bool))))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            ((Not :('a->bool)->'a->bool)
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               (q :'a->bool)) (q' :'a->bool))))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             (q :'a->bool)) (r :'a->bool)))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (r :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (r' :'a->bool)))))
                      (Pr :('a->'a)list)))
                    (((!) :('a->bool)->bool)
                     (\(s :'a).
                      ((((==>) :bool->bool->bool)
                        (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               ((Not :('a->bool)->'a->bool)
                                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (p' :'a->bool))))
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                (p :'a->bool)) (r' :'a->bool))))
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              ((Not :('a->bool)->'a->bool)
                               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                 (q :'a->bool)) (q' :'a->bool))))
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               (q :'a->bool)) (r :'a->bool)))))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              (q :'a->bool)) (r :'a->bool)))
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (r' :'a->bool)))) (s :'a)))
                       (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q :'a->bool)))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (r :'a->bool)) (r' :'a->bool))) (s :'a)))))) [10];
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (p' :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool))))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (r :'a->bool)) (r' :'a->bool)))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p' :'a->bool))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (q' :'a->bool)))))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (r :'a->bool)) (r' :'a->bool)))) (Pr :('a->'a)list))) [11]
            proof
              assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (p' :'a->bool)))
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (q' :'a->bool))))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)))
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (r :'a->bool)) (r' :'a->bool))))
                     (Pr :('a->'a)list)) [12];
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (p' :'a->bool)))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool))))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (r :'a->bool)) (r' :'a->bool))))
                 (Pr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p' :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (q' :'a->bool)))))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (r :'a->bool)) (r' :'a->bool))))
                (Pr :('a->'a)list))) [13]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [OR_ASSOC_lemma]),4,6,8,10;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "((((p:'a->bool) \\/* p') \\/* (q \\/* q')) UNLESS\n                ((p /\\* q) \\/* (r \\/* r')))Pr")),4,6,8,10,12,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_ASSUME_TAC
  (UNDISCH_ALL
     (SPEC_ALL
        (SPECL
           [parse_term "(((p:'a->bool) \\/* p') \\/* (q \\/* q'))";
           parse_term
             "((((Not((p:'a->bool) \\/* p')) /\\* (p \\/* r')) \\/*\n          ((Not(q \\/* q')) /\\* (q \\/* r))) \\/*\n          ((q \\/* r) /\\* (p \\/* r')))";
           parse_term "(((p:'a->bool) /\\* q) \\/* (r \\/* r'))"] UNLESS_thm3)))),4,6,8,10,11;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term
           "((((p:'a->bool) \\/* p') \\/* (q \\/* q')) UNLESS\n        ((((Not(p \\/* p')) /\\* (p \\/* r')) \\/*\n          ((Not(q \\/* q')) /\\* (q \\/* r))) \\/*\n         ((q \\/* r) /\\* (p \\/* r')))) Pr";
        parse_term
          "!s:'a. ((((Not(p \\/* p')) /\\* (p \\/* r')) \\/*\n              ((Not(q \\/* q')) /\\* (q \\/* r))) \\/*\n              ((q \\/* r) /\\* (p \\/* r'))) s ==>\n                  ((p /\\* q) \\/* (r \\/* r'))s"]
        AND_INTRO_THM))),4,6,8,9;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "p:'a->bool";
     parse_term "q:'a->bool";
     parse_term "p':'a->bool";
     parse_term "q':'a->bool";
     parse_term "r:'a->bool";
     parse_term "r':'a->bool"] IMPLY_WEAK_lemma4)),4,6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) \\/* p')";
        parse_term "((q:'a->bool) \\/* r)";
        parse_term "((q:'a->bool) \\/* q')";
        parse_term "((p:'a->bool) \\/* r')";
        parse_term "Pr:('a->'a)list"] UNLESS_thm5))),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let UNLESS_cor10 = prove_thm
  ("UNLESS_cor10",
   (`!(p:'a->bool) q Pr. (p \/* q) STABLE Pr ==> (p UNLESS q) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:738:4:UNLESS_cor10:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((STABLE) :('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))))))))) [1]
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (q :'a->bool))) (False :'a->bool)) (Pr :('a->'a)list)))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))) [2]
  proof
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
            (Pr :('a->'a)list)) [3];
    ((((==>) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (False :'a->bool))) (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))) [4]
    proof
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (False :'a->bool))) (Pr :('a->'a)list)) [5];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
           (False :'a->bool))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list))) [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [OR_False_lemma]),3;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) UNLESS (q \\/* False))Pr")),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "q:'a->bool";
        parse_term "False:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_cor4))),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),2;
|miz})));;


let UNLESS_cor11 = prove_thm
  ("UNLESS_cor11",
   (`!(p:'a->bool) Pr. (!s. (Not p)s) ==> p STABLE Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:752:4:UNLESS_cor11:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
     ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
      (Pr :('a->'a)list))))))) [1]
proof
  let p be 'a->bool;
  ((((==>) :bool->bool->bool)
    (((!) :('a->bool)->bool)
     (\(s :'a). (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      (p :'a->bool)) (False :'a->bool)) (NIL :('a->'a)list))) [2]
    by REWRITE_TAC [UNLESS];
  (((!) :(('a->'a)->bool)->bool)
   (\(h :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(t :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list))))
       ((((==>) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
          (t :('a->'a)list))))))))) [3]
  proof
    let h be 'a->'a;
    let t be ('a->'a)list;
    assume ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list))) [4];
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
     ((((/\) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
             (p :'a->bool)) (False :'a->bool)) (h :'a->'a)) (s :'a)))))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))) [5]
    proof
      assume !(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a) [6];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (p :'a->bool)) (False :'a->bool)) (h :'a->'a)) (s :'a)))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)))) [7]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool)) (False :'a->bool)) (t :('a->'a)list)) [8];
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
              (p :'a->bool)) (False :'a->bool)) (h :'a->'a)) (s :'a)))) [9]
        proof
          let s be 'a;
          ~(p:'a->bool) (s:'a)
          ==> (p:'a->bool) (s:'a)
          ==> (p:'a->bool) ((h:'a->'a) (s:'a)) [10]
          proof
            assume ~(p:'a->bool) (s:'a) [11];
            (p:'a->bool) (s:'a) ==> (p:'a->bool) ((h:'a->'a) (s:'a)) [12]
            proof
              assume (p:'a->bool) (s:'a) [13];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (RES_TAC),4,6,8,11,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,6,8,11,12;
          (p:'a->bool) (s:'a) ==> (p:'a->bool) ((h:'a->'a) (s:'a)) [14] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_ASSUME_TAC
  (REWRITE_RULE [NOT_def1]
     (SPEC (parse_term "s:'a")
        (ASSUME (parse_term "!s:'a. Not (p:'a->bool) s"))))),4,6,8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [UNLESS_STMT; FALSE_def]),4,6,8,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,8,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),4,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),4,5;
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list))))) [15]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),15;
|miz})));;

let UNLESS_cor12 = prove_thm
  ("UNLESS_cor12",
   (`!(p:'a->bool) Pr. (!s. (Not p)s) ==> (Not p) STABLE Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:769:4:UNLESS_cor12:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
     ((((STABLE) :('a->bool)->('a->'a)list->bool)
       ((Not :('a->bool)->'a->bool) (p :'a->bool))) (Pr :('a->'a)list))))))) [1]
proof
  let p be 'a->bool;
  ((((==>) :bool->bool->bool)
    (((!) :('a->bool)->bool)
     (\(s :'a). (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      ((Not :('a->bool)->'a->bool) (p :'a->bool))) (False :'a->bool))
    (NIL :('a->'a)list))) [2] by REWRITE_TAC [UNLESS];
  (((!) :(('a->'a)->bool)->bool)
   (\(h :'a->'a).
    (((!) :(('a->'a)list->bool)->bool)
     (\(t :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((Not :('a->bool)->'a->bool) (p :'a->bool)))
           (False :'a->bool)) (t :('a->'a)list))))
       ((((==>) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (False :'a->bool))
         (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
          (t :('a->'a)list))))))))) [3]
  proof
    let h be 'a->'a;
    let t be ('a->'a)list;
    assume ((((==>) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (False :'a->bool)) (t :('a->'a)list))) [4];
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
     ((((/\) :bool->bool->bool)
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
             ((Not :('a->bool)->'a->bool) (p :'a->bool)))
            (False :'a->bool)) (h :'a->'a)) (s :'a)))))
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((Not :('a->bool)->'a->bool) (p :'a->bool)))
        (False :'a->bool)) (t :('a->'a)list)))) [5]
    proof
      assume !(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a) [6];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (False :'a->bool)) (t :('a->'a)list)))
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               ((Not :('a->bool)->'a->bool) (p :'a->bool)))
              (False :'a->bool)) (h :'a->'a)) (s :'a)))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
          (False :'a->bool)) (t :('a->'a)list)))) [7]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                 (False :'a->bool)) (t :('a->'a)list)) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [UNLESS_STMT]),4,6,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),4,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),4,5;
  (((!) :(('a->'a)list->bool)->bool)
   (\(Pr :('a->'a)list).
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        ((Not :('a->bool)->'a->bool) (p :'a->bool))) (False :'a->bool))
      (Pr :('a->'a)list))))) [9]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),9;
|miz})));;

let UNLESS_cor13 = prove_thm
  ("UNLESS_cor13",
   (`!(p:'a->bool) q Pr.
        (p UNLESS q) Pr /\ (q UNLESS p) Pr /\ (!s. Not (p /\* q) s) ==>
                (p \/* q) STABLE Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:780:4:UNLESS_cor13:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         ((((/\) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
          (((!) :('a->bool)->bool)
           (\(s :'a).
            (((Not :('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool))) (s :'a)))))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool)
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool))) (Pr :('a->'a)list))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            (((Not :('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool))) (s :'a)))))
         ((((==>) :bool->bool->bool)
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)))
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           ((((STABLE) :('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool))) (Pr :('a->'a)list))))))))))) [2]
  proof
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    assume (((!) :('a->bool)->bool)
            (\(s :'a).
             (((Not :('a->bool)->'a->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (q :'a->bool))) (s :'a)))) [3];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list)) [4];
    assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)) [5];
    ((((==>) :bool->bool->bool)
      ((((STABLE) :('a->bool)->('a->'a)list->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool))) (Pr :('a->'a)list)))
     ((((STABLE) :('a->bool)->('a->'a)list->bool)
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (q :'a->bool))) (Pr :('a->'a)list))) [6]
    proof
      assume ((((STABLE) :('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list)) [7];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (q :'a->bool))) (False :'a->bool)) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (False :'a->bool)) (Pr :('a->'a)list))) [8]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
                (Pr :('a->'a)list)) [9];
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (q :'a->bool))) (False :'a->bool)) (Pr :('a->'a)list))) [10]
        proof
          assume ((((/\) :bool->bool->bool)
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (q :'a->bool)) (p :'a->bool)) (Pr :('a->'a)list))) [11];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (q :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                   (p :'a->bool)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                  (q :'a->bool))))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (p :'a->bool)))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
            (Pr :('a->'a)list))) [12]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                          (p :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                         (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (p :'a->bool))))
                    (Pr :('a->'a)list)) [13];
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (p :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (p :'a->bool))) (False :'a->bool))
              (Pr :('a->'a)list))) [14]
            proof
              assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool)) (p :'a->bool)))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)))
                      (Pr :('a->'a)list)) [15];
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (p :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q :'a->bool)))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
                  (Pr :('a->'a)list))))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (p :'a->bool))) (False :'a->bool))
                (Pr :('a->'a)list))) [16]
              proof
                assume ((((/\) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (p :'a->bool)))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q :'a->bool)))
                        (Pr :('a->'a)list)))
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q :'a->bool)))
                        (False :'a->bool)) (Pr :('a->'a)list))) [17];
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         (q :'a->bool)) (p :'a->bool)))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q :'a->bool))))
                    (False :'a->bool)) (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool)) (p :'a->bool))) (False :'a->bool))
                  (Pr :('a->'a)list))) [18]
                proof
                  assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                                (q :'a->bool)) (p :'a->bool)))
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (q :'a->bool))))
                           (False :'a->bool)) (Pr :('a->'a)list)) [19];
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q :'a->bool)))
                         (q :'a->bool)))) (False :'a->bool))
                     (Pr :('a->'a)list)))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q :'a->bool)))
                     (False :'a->bool)) (Pr :('a->'a)list))) [20]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [OR_ASSOC_lemma; OR_OR_lemma; AND_AND_lemma]),5,4,3,9,11,15,17;
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (p :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          (q :'a->bool))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q :'a->bool)))))
                      (False :'a->bool)) (Pr :('a->'a)list)))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (p :'a->bool)))
                     (False :'a->bool)) (Pr :('a->'a)list))) [21]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC [OR_COMM_lemma]),5,4,3,9,11,15,17,20;
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             (q :'a->bool)) (p :'a->bool)))
                          (p :'a->bool)))
                        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            (q :'a->bool)) (p :'a->bool)))
                         (q :'a->bool)))) (False :'a->bool))
                     (Pr :('a->'a)list)))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (p :'a->bool)))
                     (False :'a->bool)) (Pr :('a->'a)list))) [22]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [OR_ASSOC_lemma; OR_OR_lemma]),5,4,3,9,11,15,17,21;
                  ((((==>) :bool->bool->bool)
                    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           (q :'a->bool)) (p :'a->bool)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q :'a->bool))))
                      (False :'a->bool)) (Pr :('a->'a)list)))
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (q :'a->bool)) (p :'a->bool)))
                     (False :'a->bool)) (Pr :('a->'a)list))) [23]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [OR_AND_DISTR_lemma]),5,4,3,9,11,15,17,22;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "((((q:'a->bool) \\/* p) \\/* (p /\\* q)) UNLESS False)Pr")),5,4,3,9,11,15,17,19,23;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((q:'a->bool) \\/* p)";
        parse_term "((p:'a->bool) /\\* q)";
        parse_term "False:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm8))),5,4,3,9,11,15,17,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "(((q:'a->bool) \\/* p) UNLESS (p /\\* q))Pr";
        parse_term "(((p:'a->bool) /\\* q) UNLESS False)Pr"] AND_INTRO_THM))),5,4,3,9,11,15,16;
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (p :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q :'a->bool))) (False :'a->bool)))
               (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (p :'a->bool))) (False :'a->bool))
              (Pr :('a->'a)list))) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [OR_False_lemma]),5,4,3,9,11,14;
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (False :'a->bool))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
              (Pr :('a->'a)list))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC [OR_COMM_lemma]),5,4,3,9,11,24;
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool))
                     ((Not :('a->bool)->'a->bool) (p :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool))
                    ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
              (Pr :('a->'a)list))) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [P_AND_NOT_P_lemma; OR_False_lemma]),5,4,3,9,11,25;
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (q :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                     (p :'a->bool)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (p :'a->bool)))) (Pr :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
              (Pr :('a->'a)list))) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (PURE_ONCE_REWRITE_TAC [AND_COMM_lemma]),5,4,3,9,11,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(((p:'a->bool) \\/* q) UNLESS\n                    ((((Not p) /\\* p) \\/* ((Not q) /\\* q)) \\/* (q /\\* p))\n                   ) Pr")),5,4,3,9,11,13,27;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "(p:'a->bool)";
        parse_term "(q:'a->bool)";
        parse_term "(q:'a->bool)";
        parse_term "(p:'a->bool)";
        parse_term "Pr:('a->'a)list"] UNLESS_thm5))),5,4,3,9,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) UNLESS q)Pr";
        parse_term "((q:'a->bool) UNLESS p)Pr"] AND_INTRO_THM))),5,4,3,9,10;
      ((((==>) :bool->bool->bool)
        ((((STABLE) :('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (Pr :('a->'a)list)))
       ((((STABLE) :('a->bool)->('a->'a)list->bool)
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool))) (Pr :('a->'a)list))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [STABLE]),5,4,3,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "((p:'a->bool) /\\* q) STABLE Pr")),5,4,3,7,28;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "((p:'a->bool) /\\* q)"; parse_term "Pr:('a->'a)list"]
        UNLESS_cor11))),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

let UNLESS_cor14 = prove_thm
  ("UNLESS_cor14",
   (`!(p:'a->bool) q Pr. (p UNLESS (Not q)) Pr /\ q STABLE Pr ==>
                               (p UNLESS (p /\* (Not q))) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:822:4:UNLESS_cor14:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (q :'a->bool)))
           (Pr :('a->'a)list)))
         ((((STABLE) :('a->bool)->('a->'a)list->bool) (q :'a->bool))
          (Pr :('a->'a)list))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
        (Pr :('a->'a)list))))))))) [1]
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
               (p :'a->bool))
              ((Not :('a->bool)->'a->bool) (q :'a->bool)))
             (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (q :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (q :'a->bool))))
          (Pr :('a->'a)list))))))))) [2]
  proof
    let p q be 'a->bool;
    let Pr be ('a->'a)list;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) ((Not :('a->bool)->'a->bool) (q :'a->bool)))
         (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (q :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (p :'a->bool))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        ((Not :('a->bool)->'a->bool) (q :'a->bool))))
      (Pr :('a->'a)list))) [3]
    proof
      assume ((((/\) :bool->bool->bool)
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                (Pr :('a->'a)list)))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (q :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list))) [4];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (q :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (False :'a->bool)))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
             ((Not :('a->bool)->'a->bool) (q :'a->bool)))
            (False :'a->bool)))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (p :'a->bool))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
        (Pr :('a->'a)list))) [5]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (q :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (False :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (q :'a->bool))
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                   (False :'a->bool)))) (Pr :('a->'a)list)) [6];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool))) (False :'a->bool)) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (q :'a->bool))))
          (Pr :('a->'a)list))) [7]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
                  (Pr :('a->'a)list)) [8];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool))
               ((Not :('a->bool)->'a->bool) (q :'a->bool))))
             (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              ((Not :('a->bool)->'a->bool) (q :'a->bool))))
            (Pr :('a->'a)list))) [9]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                    (Pr :('a->'a)list)) [10];
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (q :'a->bool))) (False :'a->bool))
                 (Pr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool))
                   ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                (Pr :('a->'a)list))))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool))))
              (Pr :('a->'a)list))) [11]
            proof
              assume ((((/\) :bool->bool->bool)
                       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool)) (q :'a->bool)))
                         (False :'a->bool)) (Pr :('a->'a)list)))
                      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool))
                          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool))
                         ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                       (Pr :('a->'a)list))) [12];
              ((((==>) :bool->bool->bool)
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool))
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q :'a->bool))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool))
                         ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                      (False :'a->bool))))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (False :'a->bool))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool))
                     ((Not :('a->bool)->'a->bool) (q :'a->bool))))))
                 (Pr :('a->'a)list)))
               (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  (p :'a->bool))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool))
                  ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                (Pr :('a->'a)list))) [13]
              proof
                assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              (p :'a->bool)) (q :'a->bool)))
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool))
                            ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                           ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                               ((Not :('a->bool)->'a->bool)
                                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                  (p :'a->bool)) (q :'a->bool))))
                              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                (p :'a->bool))
                               ((Not :('a->bool)->'a->bool)
                                (q :'a->bool)))))
                            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                              ((Not :('a->bool)->'a->bool)
                               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                                 (p :'a->bool))
                                ((Not :('a->bool)->'a->bool)
                                 (q :'a->bool))))) (False :'a->bool))))
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (False :'a->bool))
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool))
                            ((Not :('a->bool)->'a->bool) (q :'a->bool))))))
                        (Pr :('a->'a)list)) [14];
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (p :'a->bool))
                     ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [15]
                proof
                  assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                          (p :'a->bool))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool))
                          ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                         (Pr :('a->'a)list)) [16];
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AND_COMM_lemma]),4,8,10,12,16,16;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                     (False :'a->bool))) (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [17]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [OR_False_lemma]),4,8,10,12,15;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (False :'a->bool))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [OR_COMM_lemma]),4,8,10,12,17;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                       (False :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_False_lemma]),4,8,10,12,18;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (False :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AND_COMM_OR_lemma]),4,8,10,12,19;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool))
                         ((Not :('a->bool)->'a->bool) (p :'a->bool))))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [P_AND_NOT_P_lemma]),4,8,10,12,20;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GEN_ALL (SYM (SPEC_ALL AND_ASSOC_lemma))]),4,8,10,12,21;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                        ((Not :('a->bool)->'a->bool) (p :'a->bool)))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AND_AND_COMM_lemma]),4,8,10,12,22;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                        ((Not :('a->bool)->'a->bool) (p :'a->bool)))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (p :'a->bool))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_AND_lemma]),4,8,10,12,23;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool))
                         ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                       ((Not :('a->bool)->'a->bool) (p :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_ASSOC_lemma]),4,8,10,12,24;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool) (p :'a->bool)))
                      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_OR_DISTR_lemma]),4,8,10,12,25;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                     ((Not :('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q :'a->bool)))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_AND_OR_NOT_lemma]),4,8,10,12,26;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool))
                         ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                       ((Not :('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q :'a->bool)))))
                     (False :'a->bool))) (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [OR_False_lemma]),4,8,10,12,27;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      (False :'a->bool))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                      ((Not :('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q :'a->bool))))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [OR_COMM_lemma]),4,8,10,12,28;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool))
                         ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                       (False :'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                      ((Not :('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q :'a->bool))))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((Not :('a->bool)->'a->bool) (q :'a->bool)))
                    (p :'a->bool))) (Pr :('a->'a)list))) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_False_lemma]),4,8,10,12,29;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     (p :'a->bool))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (False :'a->bool))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool))
                    ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                  (Pr :('a->'a)list))) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AND_COMM_lemma]),4,8,10,12,30;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (q :'a->bool))))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (False :'a->bool))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((Not :('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          (p :'a->bool)) (q :'a->bool))))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool))
                    ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                  (Pr :('a->'a)list))) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_COMPL_OR_lemma]),4,8,10,12,31;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        ((Not :('a->bool)->'a->bool)
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool)) (q :'a->bool))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool))
                        ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (False :'a->bool))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool))
                    ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                  (Pr :('a->'a)list))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [OR_COMM_lemma]),4,8,10,12,32;
                ((((==>) :bool->bool->bool)
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         (p :'a->bool)) (q :'a->bool)))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                    ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((Not :('a->bool)->'a->bool)
                           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                             (p :'a->bool)) (q :'a->bool))))
                         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                           (p :'a->bool))
                          ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                         ((Not :('a->bool)->'a->bool)
                          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                            (p :'a->bool))
                           ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
                        (False :'a->bool))))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (False :'a->bool))
                      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool))
                       ((Not :('a->bool)->'a->bool) (q :'a->bool))))))
                   (Pr :('a->'a)list)))
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool))
                    ((Not :('a->bool)->'a->bool) (q :'a->bool))))
                  (Pr :('a->'a)list))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_False_lemma; OR_False_lemma]),4,8,10,12,33;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "((((p:'a->bool) /\\* q) \\/* (p /\\* (Not q))) UNLESS\n                 ((((Not(p /\\* q)) /\\* (p /\\* (Not q))) \\/*\n                   ((Not(p /\\* (Not q))) /\\* False)) \\/*\n                    (False /\\* (p /\\* (Not q)))))Pr")),4,8,10,12,14,34;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "(p:'a->bool) /\\* q";
        parse_term "False:'a->bool";
        parse_term "(p:'a->bool) /\\* (Not q)";
        parse_term "(p:'a->bool) /\\* (Not q)";
        parse_term "Pr:('a->'a)list"] UNLESS_thm5))),4,8,10,12,13;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "(((p:'a->bool) /\\* q) UNLESS False)Pr";
        parse_term "(((p:'a->bool) /\\* (Not q)) UNLESS (p /\\* (Not q)))Pr"]
        AND_INTRO_THM))),4,8,10,11;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "(p:'a->bool) /\\* (Not q)"; parse_term "Pr:('a->'a)list"]
     UNLESS_thm1)),4,8,9;
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (q :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (False :'a->bool)))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool))
                ((Not :('a->bool)->'a->bool) (q :'a->bool)))))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               ((Not :('a->bool)->'a->bool) (q :'a->bool)))
              (False :'a->bool)))) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (p :'a->bool))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            ((Not :('a->bool)->'a->bool) (q :'a->bool))))
          (Pr :('a->'a)list))) [35]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [AND_False_lemma; P_AND_NOT_P_lemma; OR_False_lemma]),4,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(((p:'a->bool) /\\* q) UNLESS\n                     (((p /\\* False) \\/* (q /\\* (Not q))) \\/*\n                      ((Not q) /\\* False)))Pr")),4,6,35;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "Not (q:'a->bool)";
        parse_term "q:'a->bool";
        parse_term "False:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm4))),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),2;
|miz})));;

let UNLESS_cor15_lem1 = TAC_PROOF
  (([],
   (`!p q. p /\ (~p \/ ~q) <=> p /\ ~q`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:875:4:UNLESS_cor15_lem1:0", {miz|(((!) :(bool->bool)->bool)
 (\(p :bool).
  (((!) :(bool->bool)->bool)
   (\(q :bool).
    ((((=) :bool->bool->bool)
      ((((/\) :bool->bool->bool) (p :bool))
       ((((\/) :bool->bool->bool) (((~) :bool->bool) (p :bool)))
        (((~) :bool->bool) (q :bool)))))
     ((((/\) :bool->bool->bool) (p :bool))
      (((~) :bool->bool) (q :bool)))))))) [1]
proof
  let p q be bool;
  ~(p:bool) ==> (p:bool) ==> (p:bool) [2]
  proof
    assume ~(p:bool) [3];
    assume (p:bool) [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (then_ RES_TAC (ASM_REWRITE_TAC [])),4,3;
  (q:bool) ==> ~(p:bool) ==> (p:bool) ==> (F:bool) [5]
  proof
    assume (q:bool) [6];
    assume ~(p:bool) [7];
    assume (p:bool) [8];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (then_ RES_TAC (ASM_REWRITE_TAC [])),8,7,6;
  ~(q:bool) ==> (p:bool) ==> (p:bool) [9]
  proof
    assume ~(q:bool) [10];
    assume (p:bool) [11];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (then_ RES_TAC (ASM_REWRITE_TAC [])),11,10;
  (q:bool) ==> ~(q:bool) ==> (p:bool) ==> (F:bool) [12]
  proof
    assume (q:bool) [13];
    assume ~(q:bool) [14];
    assume (p:bool) [15];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""] (then_ RES_TAC (ASM_REWRITE_TAC [])),15,14,13;
  (p:bool) /\ (~(p:bool) \/ ~(q:bool)) ==> (p:bool) /\ ~(q:bool) [16]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,5,9,12;
  ~(q:bool) ==> (p:bool) ==> ~(p:bool) \/ ~(q:bool) [17]
  proof
    assume ~(q:bool) [18];
    assume (p:bool) [19];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (then_ RES_TAC (ASM_REWRITE_TAC [])),19,18;
  (p:bool) /\ ~(q:bool) ==> (p:bool) /\ (~(p:bool) \/ ~(q:bool)) [20]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),9,17;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),16,20;
|miz})));;

let UNLESS_cor15_lem2 = TAC_PROOF
  (([],
   (`!p q. p \/ (p /\ q) <=> p`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:883:4:UNLESS_cor15_lem2:0", {miz|(((!) :(bool->bool)->bool)
 (\(p :bool).
  (((!) :(bool->bool)->bool)
   (\(q :bool).
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool) (p :bool))
       ((((/\) :bool->bool->bool) (p :bool)) (q :bool)))) (p :bool)))))) [1]
proof
  (((!) :(bool->bool)->bool)
   (\(q :bool).
    (((!) :(bool->bool)->bool)
     (\(p :bool).
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool) (p :bool))
         ((((/\) :bool->bool->bool) (p :bool)) (q :bool)))) (p :bool)))))) [2]
  proof
    let q p be bool;
    (p:bool) \/ (p:bool) /\ (q:bool) ==> (p:bool) [3]
      by REPEAT STRIP_TAC;
    (p:bool) ==> (p:bool) \/ (p:bool) /\ (q:bool) [4]
    proof
      assume (p:bool) [5];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let UNLESS_cor15_lem3 = TAC_PROOF
  (([],
   (`!P Q. (!(i:num). (P i) /\ (Q i)) <=> ((!i. P i) /\ (!i. Q i))`)),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:891:4:UNLESS_cor15_lem3:0", {miz|(((!) :((num->bool)->bool)->bool)
 (\(P :num->bool).
  (((!) :((num->bool)->bool)->bool)
   (\(Q :num->bool).
    ((((=) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((/\) :bool->bool->bool) ((P :num->bool) (i :num)))
         ((Q :num->bool) (i :num))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(i :num). ((P :num->bool) (i :num)))))
      (((!) :(num->bool)->bool) (\(i :num). ((Q :num->bool) (i :num)))))))))) [1]
proof
  let P Q be num->bool;
  !(i:num).
      (!(i:num). (P:num->bool) (i:num) /\ (Q:num->bool) (i:num))
      ==> (P:num->bool) (i:num) [2]
  proof
    let i be num;
    assume !(i:num). (P:num->bool) (i:num) /\ (Q:num->bool) (i:num) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(i:num).
      (!(i:num). (P:num->bool) (i:num) /\ (Q:num->bool) (i:num))
      ==> (Q:num->bool) (i:num) [4]
  proof
    let i be num;
    assume !(i:num). (P:num->bool) (i:num) /\ (Q:num->bool) (i:num) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  (!(i:num). (P:num->bool) (i:num) /\ (Q:num->bool) (i:num))
  ==> (!(i:num). (P:num->bool) (i:num)) /\
      (!(i:num). (Q:num->bool) (i:num)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,4;
  !(i:num).
      (!(i:num). (Q:num->bool) (i:num))
      ==> (!(i:num). (P:num->bool) (i:num))
      ==> (P:num->bool) (i:num) [7]
  proof
    let i be num;
    assume !(i:num). (Q:num->bool) (i:num) [8];
    assume !(i:num). (P:num->bool) (i:num) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),9,8;
  !(i:num).
      (!(i:num). (Q:num->bool) (i:num))
      ==> (!(i:num). (P:num->bool) (i:num))
      ==> (Q:num->bool) (i:num) [10]
  proof
    let i be num;
    assume !(i:num). (Q:num->bool) (i:num) [11];
    assume !(i:num). (P:num->bool) (i:num) [12];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),12,11;
  (!(i:num). (P:num->bool) (i:num)) /\
  (!(i:num). (Q:num->bool) (i:num))
  ==> (!(i:num). (P:num->bool) (i:num) /\ (Q:num->bool) (i:num)) [13]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),7,10;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),6,13;
|miz})));;

(*
   MESON_TAC is powerful, but I should change this proof to not use
   MESON_TAC as a detailed proof will better show why the UNLESS_STMT
   property holds
*)
let UNLESS_STMT_cor15 = prove_thm
  ("UNLESS_STMT_cor15",
   `!(P:num->('a->bool)) Q st.
            (!i s. (P i UNLESS_STMT P i /\* Q i) st s) ==>
               (!s. ((!*) P UNLESS_STMT (!*) P /\* (?*) Q) st s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:904:4:UNLESS_STMT_cor15:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :((num->'a->bool)->bool)->bool)
   (\(Q :num->'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                ((P :num->'a->bool) (i :num)))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 ((P :num->'a->bool) (i :num)))
                ((Q :num->'a->bool) (i :num)))) (st :'a->'a)) (s :'a)))))))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
             (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
              (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
             (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
           (st :'a->'a)) (s :'a))))))))))) [1]
proof
  let P Q be num->'a->bool;
  let st be 'a->'a;
  (!(i:num) (s:'a).
       (P:num->'a->bool) (i:num) (s:'a) /\
       ~((P:num->'a->bool) (i:num) (s:'a) /\
         (Q:num->'a->bool) (i:num) (s:'a))
       ==> (P:num->'a->bool) (i:num) ((st:'a->'a) (s:'a)) \/
           (P:num->'a->bool) (i:num) ((st:'a->'a) (s:'a)) /\
           (Q:num->'a->bool) (i:num) ((st:'a->'a) (s:'a)))
  ==> (!(s:'a).
           (!(x:num). (P:num->'a->bool) (x:num) (s:'a)) /\
           ~((!(x:num). (P:num->'a->bool) (x:num) (s:'a)) /\
             (?(x:num). (Q:num->'a->bool) (x:num) (s:'a)))
           ==> (!(x:num).
                    (P:num->'a->bool) (x:num) ((st:'a->'a) (s:'a))) \/
               (!(x:num).
                    (P:num->'a->bool) (x:num) ((st:'a->'a) (s:'a))) /\
               (?(x:num).
                    (Q:num->'a->bool) (x:num) ((st:'a->'a) (s:'a)))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_def; EXISTS_def; UNLESS_STMT; AND_def]),2;
|miz})));;

let UNLESS_cor15 = prove_thm
  ("UNLESS_cor15",
   `!(P:num->('a->bool)) Q Pr.
       (!i. ((P i) UNLESS ((P i) /\* (Q i))) Pr) ==>
           (((!*) P) UNLESS (((!*) P) /\* ((?*) Q))) Pr`,
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:914:4:UNLESS_cor15:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :((num->'a->bool)->bool)->bool)
   (\(Q :num->'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((P :num->'a->bool) (i :num)))
            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
              ((P :num->'a->bool) (i :num)))
             ((Q :num->'a->bool) (i :num)))) (Pr :('a->'a)list)))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
           (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
          (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
        (Pr :('a->'a)list))))))))) [1]
proof
  let P be num->'a->bool;
  (((!) :((num->'a->bool)->bool)->bool)
   (\(Q :num->'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((P :num->'a->bool) (i :num)))
            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
              ((P :num->'a->bool) (i :num)))
             ((Q :num->'a->bool) (i :num)))) (Pr :('a->'a)list)))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
           (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
          (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
        (Pr :('a->'a)list))))))) [2]
  proof
    let Q be num->'a->bool;
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(i :num).
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((P :num->'a->bool) (i :num)))
          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
            ((P :num->'a->bool) (i :num)))
           ((Q :num->'a->bool) (i :num)))) (NIL :('a->'a)list)))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
         (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
        (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
      (NIL :('a->'a)list))) [3] by REWRITE_TAC [UNLESS];
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(i :num).
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((P :num->'a->bool) (i :num)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  ((P :num->'a->bool) (i :num)))
                 ((Q :num->'a->bool) (i :num)))) (t :('a->'a)list)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
              (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
            (t :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(i :num).
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((P :num->'a->bool) (i :num)))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 ((P :num->'a->bool) (i :num)))
                ((Q :num->'a->bool) (i :num))))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
              (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
             (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))))))) [4]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(i :num).
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((P :num->'a->bool) (i :num)))
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     ((P :num->'a->bool) (i :num)))
                    ((Q :num->'a->bool) (i :num)))) (t :('a->'a)list)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (((!*) :(num->'a->bool)->'a->bool)
                   (P :num->'a->bool)))
                 (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
               (t :('a->'a)list))) [5];
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  ((P :num->'a->bool) (i :num)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   ((P :num->'a->bool) (i :num)))
                  ((Q :num->'a->bool) (i :num)))) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((P :num->'a->bool) (i :num)))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               ((P :num->'a->bool) (i :num)))
              ((Q :num->'a->bool) (i :num)))) (t :('a->'a)list))))))
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
               (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
             (h :'a->'a)) (s :'a)))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
            (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
           (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
         (t :('a->'a)list)))) [6]
      proof
        assume (((!) :(num->bool)->bool)
                (\(i :num).
                 ((((/\) :bool->bool->bool)
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         ((P :num->'a->bool) (i :num)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((P :num->'a->bool) (i :num)))
                         ((Q :num->'a->bool) (i :num)))) (h :'a->'a))
                      (s :'a)))))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((P :num->'a->bool) (i :num)))
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      ((P :num->'a->bool) (i :num)))
                     ((Q :num->'a->bool) (i :num)))) (t :('a->'a)list))))) [7];
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(i :num).
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((P :num->'a->bool) (i :num)))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                ((P :num->'a->bool) (i :num)))
               ((Q :num->'a->bool) (i :num)))) (t :('a->'a)list)))))
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(i :num).
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   ((P :num->'a->bool) (i :num)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((P :num->'a->bool) (i :num)))
                   ((Q :num->'a->bool) (i :num)))) (h :'a->'a))
                (s :'a)))))))
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (((!*) :(num->'a->bool)->'a->bool)
                   (P :num->'a->bool)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (((!*) :(num->'a->bool)->'a->bool)
                    (P :num->'a->bool)))
                  (((?*) :(num->'a->bool)->'a->bool)
                   (Q :num->'a->bool)))) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
              (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
            (t :('a->'a)list))))) [8]
        proof
          assume (((!) :(num->bool)->bool)
                  (\(i :num).
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((P :num->'a->bool) (i :num)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       ((P :num->'a->bool) (i :num)))
                      ((Q :num->'a->bool) (i :num))))
                    (t :('a->'a)list)))) [9];
          assume (((!) :(num->bool)->bool)
                  (\(i :num).
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         ((P :num->'a->bool) (i :num)))
                        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                          ((P :num->'a->bool) (i :num)))
                         ((Q :num->'a->bool) (i :num)))) (h :'a->'a))
                      (s :'a)))))) [10];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
               (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
             (t :('a->'a)list)))
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (((!*) :(num->'a->bool)->'a->bool)
                    (P :num->'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (((!*) :(num->'a->bool)->'a->bool)
                     (P :num->'a->bool)))
                   (((?*) :(num->'a->bool)->'a->bool)
                    (Q :num->'a->bool)))) (h :'a->'a)) (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
               (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
             (t :('a->'a)list)))) [11]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (((!*) :(num->'a->bool)->'a->bool)
                       (P :num->'a->bool)))
                     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                       (((!*) :(num->'a->bool)->'a->bool)
                        (P :num->'a->bool)))
                      (((?*) :(num->'a->bool)->'a->bool)
                       (Q :num->'a->bool)))) (t :('a->'a)list)) [12];
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (((!*) :(num->'a->bool)->'a->bool)
                   (P :num->'a->bool)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (((!*) :(num->'a->bool)->'a->bool)
                    (P :num->'a->bool)))
                  (((?*) :(num->'a->bool)->'a->bool)
                   (Q :num->'a->bool)))) (h :'a->'a)) (s :'a)))) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (IMP_RES_TAC UNLESS_STMT_cor15),5,7,10,9,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,7,10,9,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),5,7,10,9,11;
        ((((/\) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
                (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
              (h :'a->'a)) (s :'a)))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool)
             (((!*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
            (((?*) :(num->'a->bool)->'a->bool) (Q :num->'a->bool))))
          (t :('a->'a)list))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_ASSUME_TAC
  (REWRITE_RULE [UNLESS_cor15_lem3]
     (ASSUME
        (parse_term
           "!i:num. (!s:'a. (P i UNLESS_STMT P i /\\* Q i) h s) /\\\n                  (P i UNLESS P i /\\* Q i) t")))),5,7,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),5,7,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),5,6;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let UNLESS_cor16 = prove_thm
  ("UNLESS_cor16",
   `!(P:num->('a->bool)) Q Pr.
    (!i. ((P i) UNLESS (Q i))Pr) ==>
      (!i. ((/<=\* P i) UNLESS (\<=/* Q i))Pr)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:932:4:UNLESS_cor16:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :((num->'a->bool)->bool)->bool)
   (\(Q :num->'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((P :num->'a->bool) (i :num)))
            ((Q :num->'a->bool) (i :num))) (Pr :('a->'a)list)))))
       (((!) :(num->bool)->bool)
        (\(i :num).
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (((/<=\* :(num->'a->bool)->num->'a->bool)
              (P :num->'a->bool)) (i :num)))
           (((\<=/* :(num->'a->bool)->num->'a->bool)
             (Q :num->'a->bool)) (i :num))) (Pr :('a->'a)list))))))))))) [1]
proof
  let P Q be num->'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(i :num).
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((P :num->'a->bool) (i :num))) ((Q :num->'a->bool) (i :num)))
       (Pr :('a->'a)list)))))
   (((!) :(num->bool)->bool)
    (\(i :num).
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (((/<=\* :(num->'a->bool)->num->'a->bool) (P :num->'a->bool))
         (i :num)))
       (((\<=/* :(num->'a->bool)->num->'a->bool) (Q :num->'a->bool))
        (i :num))) (Pr :('a->'a)list))))) [2]
  proof
    assume (((!) :(num->bool)->bool)
            (\(i :num).
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((P :num->'a->bool) (i :num)))
               ((Q :num->'a->bool) (i :num))) (Pr :('a->'a)list)))) [3];
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (((/<=\* :(num->'a->bool)->num->'a->bool) (P :num->'a->bool))
        ((NUMERAL :num->num) (_0 :num))))
      (((\<=/* :(num->'a->bool)->num->'a->bool) (Q :num->'a->bool))
       ((NUMERAL :num->num) (_0 :num)))) (Pr :('a->'a)list)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [AND_LE_N_def; OR_LE_N_def]),3;
    (((!) :(num->bool)->bool)
     (\(i :num).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (((/<=\* :(num->'a->bool)->num->'a->bool)
             (P :num->'a->bool)) (i :num)))
          (((\<=/* :(num->'a->bool)->num->'a->bool) (Q :num->'a->bool))
           (i :num))) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (((/<=\* :(num->'a->bool)->num->'a->bool) (P :num->'a->bool))
           ((SUC :num->num) (i :num))))
         (((\<=/* :(num->'a->bool)->num->'a->bool) (Q :num->'a->bool))
          ((SUC :num->num) (i :num)))) (Pr :('a->'a)list))))) [5]
    proof
      let i be num;
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (((/<=\* :(num->'a->bool)->num->'a->bool)
                  (P :num->'a->bool)) (i :num)))
               (((\<=/* :(num->'a->bool)->num->'a->bool)
                 (Q :num->'a->bool)) (i :num))) (Pr :('a->'a)list)) [6];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((P :num->'a->bool) ((SUC :num->num) (i :num))))
          ((Q :num->'a->bool) ((SUC :num->num) (i :num))))
         (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
            (((/<=\* :(num->'a->bool)->num->'a->bool)
              (P :num->'a->bool)) (i :num)))
           ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
           (((\<=/* :(num->'a->bool)->num->'a->bool)
             (Q :num->'a->bool)) (i :num)))
          ((Q :num->'a->bool) ((SUC :num->num) (i :num)))))
        (Pr :('a->'a)list))) [7]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((P :num->'a->bool) ((SUC :num->num) (i :num))))
                 ((Q :num->'a->bool) ((SUC :num->num) (i :num))))
                (Pr :('a->'a)list)) [8];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (STRIP_ASSUME_TAC
  (UNDISCH_ALL
     (hd
        (IMP_CANON
           (SPECL
              [parse_term "/<=\\* (P:num->('a->bool)) i";
              parse_term "\\<=/* (Q:num->('a->bool)) i";
              parse_term "(P:num->('a->bool))(SUC i)";
              parse_term "(Q:num->('a->bool))(SUC i)";
              parse_term "Pr:('a->'a)list"] UNLESS_thm6))))),3,6,8;
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
           (((/<=\* :(num->'a->bool)->num->'a->bool)
             (P :num->'a->bool)) (i :num)))
          ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
          (((\<=/* :(num->'a->bool)->num->'a->bool) (Q :num->'a->bool))
           (i :num))) ((Q :num->'a->bool) ((SUC :num->num) (i :num)))))
       (Pr :('a->'a)list)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (SPEC (parse_term "SUC i")
     (ASSUME (parse_term "!i. (((P:num->('a->bool)) i) UNLESS (Q i))Pr")))),3,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [AND_LE_N_def; OR_LE_N_def]),3,6,9;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz})));;

let UNLESS_cor17 = prove_thm
  ("UNLESS_cor17",
   (`!(P:num->('a->bool)) q Pr.
       (!i. ((P i) UNLESS q)Pr) ==> (!i. ((/<=\* P i) UNLESS q)Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:954:4:UNLESS_cor17:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((P :num->'a->bool) (i :num))) (q :'a->bool))
           (Pr :('a->'a)list)))))
       (((!) :(num->bool)->bool)
        (\(i :num).
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (((/<=\* :(num->'a->bool)->num->'a->bool)
              (P :num->'a->bool)) (i :num))) (q :'a->bool))
          (Pr :('a->'a)list))))))))))) [1]
proof
  let P be num->'a->bool;
  let q be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(i :num).
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((P :num->'a->bool) (i :num))) (q :'a->bool))
       (Pr :('a->'a)list)))))
   (((!) :(num->bool)->bool)
    (\(i :num).
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (((/<=\* :(num->'a->bool)->num->'a->bool) (P :num->'a->bool))
         (i :num))) (q :'a->bool)) (Pr :('a->'a)list))))) [2]
  proof
    assume (((!) :(num->bool)->bool)
            (\(i :num).
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((P :num->'a->bool) (i :num))) (q :'a->bool))
              (Pr :('a->'a)list)))) [3];
    (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
       (((/<=\* :(num->'a->bool)->num->'a->bool) (P :num->'a->bool))
        ((NUMERAL :num->num) (_0 :num)))) (q :'a->bool))
     (Pr :('a->'a)list)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [AND_LE_N_def; OR_LE_N_def]),3;
    (((!) :(num->bool)->bool)
     (\(i :num).
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (((/<=\* :(num->'a->bool)->num->'a->bool)
             (P :num->'a->bool)) (i :num))) (q :'a->bool))
         (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (((/<=\* :(num->'a->bool)->num->'a->bool) (P :num->'a->bool))
           ((SUC :num->num) (i :num)))) (q :'a->bool))
        (Pr :('a->'a)list))))) [5]
    proof
      let i be num;
      assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (((/<=\* :(num->'a->bool)->num->'a->bool)
                  (P :num->'a->bool)) (i :num))) (q :'a->bool))
              (Pr :('a->'a)list)) [6];
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((P :num->'a->bool) ((SUC :num->num) (i :num))))
          (q :'a->bool)) (Pr :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
            (((/<=\* :(num->'a->bool)->num->'a->bool)
              (P :num->'a->bool)) (i :num)))
           ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
         (q :'a->bool)) (Pr :('a->'a)list))) [7]
      proof
        assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                  ((P :num->'a->bool) ((SUC :num->num) (i :num))))
                 (q :'a->bool)) (Pr :('a->'a)list)) [8];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool)
               (((/<=\* :(num->'a->bool)->num->'a->bool)
                 (P :num->'a->bool)) (i :num)))
              ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q :'a->bool))) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool)
              (((/<=\* :(num->'a->bool)->num->'a->bool)
                (P :num->'a->bool)) (i :num)))
             ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
           (q :'a->bool)) (Pr :('a->'a)list))) [9]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (((/<=\* :(num->'a->bool)->num->'a->bool)
                        (P :num->'a->bool)) (i :num)))
                     ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (q :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list)) [10];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (((/<=\* :(num->'a->bool)->num->'a->bool)
                   (P :num->'a->bool)) (i :num)))
                ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (q :'a->bool))) (Pr :('a->'a)list)))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (((/<=\* :(num->'a->bool)->num->'a->bool)
                  (P :num->'a->bool)) (i :num)))
               ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
             (q :'a->bool)) (Pr :('a->'a)list))) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [OR_OR_lemma]),3,6,8;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_ONE_TAC),3,6,8,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASSUME_TAC
  (UNDISCH_ALL
     (hd
        (IMP_CANON
           (SPECL
              [parse_term "/<=\\* (P:num->('a->bool)) i";
              parse_term "q:'a->bool";
              parse_term "(P:num->('a->bool))(SUC i)";
              parse_term "q:'a->bool";
              parse_term "Pr:('a->'a)list"] UNLESS_thm6))))),3,6,8,9;
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
           (((/<=\* :(num->'a->bool)->num->'a->bool)
             (P :num->'a->bool)) (i :num)))
          ((P :num->'a->bool) ((SUC :num->num) (i :num)))))
        (q :'a->bool)) (Pr :('a->'a)list)) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASSUME_TAC
  (SPEC (parse_term "SUC i")
     (ASSUME (parse_term "!i. (((P:num->('a->bool)) i) UNLESS q)Pr")))),3,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [AND_LE_N_def; OR_LE_N_def]),3,6,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz})));;

(*
   MESON_TAC is powerful, but I should change this proof to not use
   MESON_TAC as a detailed proof will better show why the UNLESS_STMT
   property holds
*)
let UNLESS_STMT_cor18 = prove_thm
  ("UNLESS_STMT_cor18",
   `!(P:num->('a->bool)) Q st.
         (!i s. ((P i) UNLESS_STMT q) st s) ==>
            (!s. (((?*) P) UNLESS_STMT q) st s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:981:4:UNLESS_STMT_cor18:0", {miz|parameter q be 'a->bool;
(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :(?152635->bool)->bool)
   (\(Q :?152635).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                ((P :num->'a->bool) (i :num))) (q :'a->bool))
              (st :'a->'a)) (s :'a)))))))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
             (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
            (q :'a->bool)) (st :'a->'a)) (s :'a))))))))))) [1]
proof
  (((!) :((num->'a->bool)->bool)->bool)
   (\(P :num->'a->bool).
    (((!) :(('a->'a)->bool)->bool)
     (\(st :'a->'a).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                ((P :num->'a->bool) (i :num))) (q :'a->bool))
              (st :'a->'a)) (s :'a)))))))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
             (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
            (q :'a->bool)) (st :'a->'a)) (s :'a))))))))) [2]
  proof
    let P be num->'a->bool;
    let st be 'a->'a;
    (!(i:num) (s:'a).
     (P:num->'a->bool) (i:num) (s:'a) /\ ~(q:'a->bool) (s:'a)
     ==> (P:num->'a->bool) (i:num) ((st:'a->'a) (s:'a)) \/
         (q:'a->bool) ((st:'a->'a) (s:'a)))
    ==> (!(s:'a).
         (?(x:num). (P:num->'a->bool) (x:num) (s:'a)) /\
         ~(q:'a->bool) (s:'a)
         ==> (?(x:num). (P:num->'a->bool) (x:num) ((st:'a->'a) (s:'a))) \/
             (q:'a->bool) ((st:'a->'a) (s:'a))) [3] by MESON_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_def; EXISTS_def; UNLESS_STMT; AND_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let UNLESS_cor18 = prove_thm
  ("UNLESS_cor18",
   (`!(P:num->('a->bool)) q Pr.
        (!m. ((P m) UNLESS q) Pr) ==> (((?*) P) UNLESS q) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:991:4:UNLESS_cor18:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(m :num).
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((P :num->'a->bool) (m :num))) (q :'a->bool))
           (Pr :('a->'a)list)))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
         (q :'a->bool)) (Pr :('a->'a)list))))))))) [1]
proof
  let P be num->'a->bool;
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(m :num).
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((P :num->'a->bool) (m :num))) (q :'a->bool))
           (Pr :('a->'a)list)))))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
         (q :'a->bool)) (Pr :('a->'a)list))))))) [2]
  proof
    let q be 'a->bool;
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(m :num).
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           ((P :num->'a->bool) (m :num))) (q :'a->bool))
         (NIL :('a->'a)list)))))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
       (q :'a->bool)) (NIL :('a->'a)list))) [3] by REWRITE_TAC [UNLESS];
    (((!) :(('a->'a)->bool)->bool)
     (\(h :'a->'a).
      (((!) :(('a->'a)list->bool)->bool)
       (\(t :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(m :num).
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 ((P :num->'a->bool) (m :num))) (q :'a->bool))
               (t :('a->'a)list)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
             (q :'a->bool)) (t :('a->'a)list))))
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(m :num).
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((P :num->'a->bool) (m :num))) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
            (q :'a->bool))
           (((CONS :('a->'a)->('a->'a)list->('a->'a)list) (h :'a->'a))
            (t :('a->'a)list))))))))) [4]
    proof
      let h be 'a->'a;
      let t be ('a->'a)list;
      assume ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(m :num).
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    ((P :num->'a->bool) (m :num))) (q :'a->bool))
                  (t :('a->'a)list)))))
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
                (q :'a->bool)) (t :('a->'a)list))) [5];
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(m :num).
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  ((P :num->'a->bool) (m :num))) (q :'a->bool))
                (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((P :num->'a->bool) (m :num))) (q :'a->bool))
            (t :('a->'a)list))))))
       ((((/\) :bool->bool->bool)
         (((!) :('a->bool)->bool)
          (\(s :'a).
           ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
               (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
              (q :'a->bool)) (h :'a->'a)) (s :'a)))))
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
          (q :'a->bool)) (t :('a->'a)list)))) [6]
      proof
        assume (((!) :(num->bool)->bool)
                (\(m :num).
                 ((((/\) :bool->bool->bool)
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         ((P :num->'a->bool) (m :num))) (q :'a->bool))
                       (h :'a->'a)) (s :'a)))))
                  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                     ((P :num->'a->bool) (m :num))) (q :'a->bool))
                   (t :('a->'a)list))))) [7];
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(m :num).
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((P :num->'a->bool) (m :num))) (q :'a->bool))
             (t :('a->'a)list)))))
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(m :num).
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   ((P :num->'a->bool) (m :num))) (q :'a->bool))
                 (h :'a->'a)) (s :'a)))))))
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (((?*) :(num->'a->bool)->'a->bool)
                   (P :num->'a->bool))) (q :'a->bool)) (h :'a->'a))
               (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
             (q :'a->bool)) (t :('a->'a)list))))) [8]
        proof
          assume (((!) :(num->bool)->bool)
                  (\(m :num).
                   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((P :num->'a->bool) (m :num))) (q :'a->bool))
                    (t :('a->'a)list)))) [9];
          assume (((!) :(num->bool)->bool)
                  (\(m :num).
                   (((!) :('a->bool)->bool)
                    (\(s :'a).
                     ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                         ((P :num->'a->bool) (m :num))) (q :'a->bool))
                       (h :'a->'a)) (s :'a)))))) [10];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
              (q :'a->bool)) (t :('a->'a)list)))
           ((((/\) :bool->bool->bool)
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   (((?*) :(num->'a->bool)->'a->bool)
                    (P :num->'a->bool))) (q :'a->bool)) (h :'a->'a))
                (s :'a)))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
              (q :'a->bool)) (t :('a->'a)list)))) [11]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      (((?*) :(num->'a->bool)->'a->bool)
                       (P :num->'a->bool))) (q :'a->bool))
                    (t :('a->'a)list)) [12];
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (((?*) :(num->'a->bool)->'a->bool)
                   (P :num->'a->bool))) (q :'a->bool)) (h :'a->'a))
               (s :'a)))) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (IMP_RES_TAC UNLESS_STMT_cor18),5,7,10,9,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,7,10,9,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RES_TAC),5,7,10,9,11;
        ((((/\) :bool->bool->bool)
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
               (q :'a->bool)) (h :'a->'a)) (s :'a)))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
           (q :'a->bool)) (t :('a->'a)list))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_ASSUME_TAC
  (REWRITE_RULE [UNLESS_cor15_lem3]
     (ASSUME
        (parse_term
           "!m:num. (!s:'a. (P m UNLESS_STMT q) h s) /\\ (P m UNLESS q) t")))),5,7,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,7,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),5,6;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let UNLESS_cor19 = prove_thm
  ("UNLESS_cor19",
   (`!Pr. (False:'a->bool) STABLE Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:1006:4:UNLESS_cor19:0", {miz|(((!) :(('a->'a)list->bool)->bool)
 (\(Pr :('a->'a)list).
  ((((STABLE) :('a->bool)->('a->'a)list->bool) (False :'a->bool))
   (Pr :('a->'a)list)))) [1]
proof
  let Pr be ('a->'a)list;
  (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
     (False :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list)) [2]
    by REWRITE_TAC [UNLESS_thm1];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),2;
|miz})));;

let UNLESS_cor20 = prove_thm
  ("UNLESS_cor20",
   (`!(p:'a->bool) q Pr.
        (p STABLE Pr) /\ (q STABLE Pr) ==> ((p /\* q) STABLE Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:1013:4:UNLESS_cor20:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
           (Pr :('a->'a)list)))
         ((((STABLE) :('a->bool)->('a->'a)list->bool) (q :'a->bool))
          (Pr :('a->'a)list))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool))) (Pr :('a->'a)list))))))))) [1]
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (q :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list))))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       (q :'a->bool))) (False :'a->bool)) (Pr :('a->'a)list))) [2] by ACCEPT_TAC
  (REWRITE_RULE [AND_False_lemma; OR_False_lemma]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "False:'a->bool";
        parse_term "q:'a->bool";
        parse_term "False:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm4));
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),2;
|miz})));;

let UNLESS_cor21 = prove_thm
  ("UNLESS_cor21",
   (`!(p:'a->bool) q Pr.
        (p STABLE Pr) /\ (q STABLE Pr) ==> ((p \/* q) STABLE Pr)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:1024:4:UNLESS_cor21:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->'a)list->bool)->bool)
     (\(Pr :('a->'a)list).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((STABLE) :('a->bool)->('a->'a)list->bool) (p :'a->bool))
           (Pr :('a->'a)list)))
         ((((STABLE) :('a->bool)->('a->'a)list->bool) (q :'a->bool))
          (Pr :('a->'a)list))))
       ((((STABLE) :('a->bool)->('a->'a)list->bool)
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool))) (Pr :('a->'a)list))))))))) [1]
proof
  let p q be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (q :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list))))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       (q :'a->bool))) (False :'a->bool)) (Pr :('a->'a)list))) [2] by ACCEPT_TAC
  (REWRITE_RULE [AND_False_lemma; OR_False_lemma]
     (SPECL
        [parse_term "p:'a->bool";
        parse_term "False:'a->bool";
        parse_term "q:'a->bool";
        parse_term "False:'a->bool";
        parse_term "Pr:('a->'a)list"] UNLESS_thm7));
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),2;
|miz})));;

let UNLESS_cor22 = prove_thm
  ("UNLESS_cor22",
   (`!(p:'a->bool) q r Pr.
          (p UNLESS q) Pr /\ (r STABLE Pr) ==>
          ((p /\* r) UNLESS (q /\* r))Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:1035:4:UNLESS_cor22:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
           ((((STABLE) :('a->bool)->('a->'a)list->bool) (r :'a->bool))
            (Pr :('a->'a)list))))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))))))) [1]
proof
  let p q r be 'a->bool;
  let Pr be ('a->'a)list;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
         (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
     (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
        (r :'a->bool)) (False :'a->bool)) (Pr :('a->'a)list))))
   (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       (r :'a->bool)))
     ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (r :'a->bool))) (Pr :('a->'a)list))) [2] by ACCEPT_TAC
  (REWRITE_RULE [OR_False_lemma]
     (ONCE_REWRITE_RULE [OR_COMM_lemma]
        (ONCE_REWRITE_RULE [OR_AND_COMM_lemma]
           (REWRITE_RULE [AND_False_lemma; OR_False_lemma]
              (SPECL
                 [parse_term "p:'a->bool";
                 parse_term "q:'a->bool";
                 parse_term "r:'a->bool";
                 parse_term "False:'a->bool";
                 parse_term "Pr:('a->'a)list"] UNLESS_thm4)))));
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [STABLE]),2;
|miz})));;

let UNLESS_cor23 = prove_thm
  ("UNLESS_cor23",
   (`!(p:'a->bool) q r Pr.
         ((p UNLESS q) Pr) ==> ((p \/* r) UNLESS (q \/* r)) Pr`),
   (Miz3_inline.tactic ("@binding:Unity/mk_unless.ml:1049:4:UNLESS_cor23:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->'a)list->bool)->bool)
       (\(Pr :('a->'a)list).
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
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
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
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
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (Pr :('a->'a)list)))
         (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (Pr :('a->'a)list))))))) [3]
    proof
      let r be 'a->bool;
      ((((==>) :bool->bool->bool)
        (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
           (p :'a->bool)) (q :'a->bool)) (NIL :('a->'a)list)))
       (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (r :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (NIL :('a->'a)list))) [4]
        by REWRITE_TAC [UNLESS];
      (((!) :(('a->'a)->bool)->bool)
       (\(h :'a->'a).
        (((!) :(('a->'a)list->bool)->bool)
         (\(t :('a->'a)list).
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                 (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (r :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list))))
           ((((==>) :bool->bool->bool)
             (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                (p :'a->bool)) (q :'a->bool))
              (((CONS :('a->'a)->('a->'a)list->('a->'a)list)
                (h :'a->'a)) (t :('a->'a)list))))
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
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
                 (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
                (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list))) [6];
        ((((==>) :bool->bool->bool)
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)))
         ((((==>) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool))) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (p :'a->bool)) (r :'a->bool)))
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
              (r :'a->bool))) (t :('a->'a)list))))) [7]
        proof
          assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                    (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list)) [8];
          assume (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                       (p :'a->bool)) (q :'a->bool)) (h :'a->'a))
                    (s :'a)))) [9];
          ((((==>) :bool->bool->bool)
            (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (p :'a->bool)) (r :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))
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
                (q :'a->bool)) (r :'a->bool))) (t :('a->'a)list)))) [10]
          proof
            assume (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
                      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                        (p :'a->bool)) (r :'a->bool)))
                     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                       (q :'a->bool)) (r :'a->bool)))
                    (t :('a->'a)list)) [11];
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
             (((!) :('a->bool)->bool)
              (\(s :'a).
               ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                   ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                     (p :'a->bool)) (r :'a->bool)))
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (q :'a->bool)) (r :'a->bool))) (h :'a->'a))
                (s :'a))))) [12]
            proof
              assume (((!) :(('a->bool)->bool)->bool)
                      (\(r :'a->bool).
                       (((!) :('a->bool)->bool)
                        (\(s :'a).
                         ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                             ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                               (p :'a->bool)) (r :'a->bool)))
                            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                              (q :'a->bool)) (r :'a->bool)))
                           (h :'a->'a)) (s :'a)))))) [13];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,9,8,11,13;
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (r :'a->bool)))
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (q :'a->bool)) (r :'a->bool))) (h :'a->'a)) (s :'a)))) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (IMP_RES_TAC UNLESS_STMT_thm6),6,9,8,11,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,8,11,14;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),6,9,8,10;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :('a->bool)->bool)
             (\(s :'a).
              ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)) (h :'a->'a)) (s :'a)))))
           (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
              (p :'a->bool)) (q :'a->bool)) (t :('a->'a)list))))
         ((((/\) :bool->bool->bool)
           (((!) :('a->bool)->bool)
            (\(s :'a).
             ((((((UNLESS_STMT) :('a->bool)->('a->bool)->('a->'a)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   (p :'a->bool)) (r :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (h :'a->'a)) (s :'a)))))
          (((((UNLESS) :('a->bool)->('a->bool)->('a->'a)list->bool)
             ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (r :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (t :('a->'a)list)))) [15]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),6,7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNLESS]),6,15;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

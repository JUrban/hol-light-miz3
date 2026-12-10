(*
  File:        mk_state_logic.ml

  Description: This file defines the state abstracted logical
	       operators used in unity and some theorems valid for
	       the combination of these operators.

  Author:       (c) Copyright 1989-2008 by Flemming Andersen
  Date:         October 23, 1989
  Last Update:  December 30, 2007

*)

(* loadt"aux_definitions.ml";; *)

let FALSE_def   = new_definition (`(False:'a->bool)  = \s:'a. F`);;
let TRUE_def    = new_definition (`(True:'a->bool)   = \s:'a. T`);;
let NOT_def1    = new_definition (`Not (p:'a->bool) = \s. ~p s`);;
let NOT_def2    = new_definition (`~* (p:'a->bool)  = \s. ~p s`);;

let AND_def     = new_infix_definition
("/\*", "/\\", `/\* (p:'a->bool) (q:'a->bool) = \s. (p s) /\ (q s)`, OP_FIX);;
let OR_def      = new_infix_definition
("\/*", "\/", `\/* (p:'a->bool) (q:'a->bool) = \s. (p s) \/ (q s)`, OP_FIX);;

let FORALL_def  = new_binder_definition
   (`!* (P:'b->('a->bool)) = (\s. (!x. ((P x)s)))`) "!*";;
let EXISTS_def  = new_binder_definition
   (`?* (P:'b->('a->bool)) = (\s. (?x. ((P x)s)))`) "?*";;
let CHOICE_def  = new_binder_definition
   (`@* P = (\s:'a. (@x:'b. ((P x)s)))`) "@*";;

let IMPLIES_def = new_infix_definition
("==>*", "==>", `==>* (p:'a->bool) (q:'a->bool) = \s. (p s) ==> (q s)`, OP_FIX);;

let LESS_def = new_infix_definition
  ("<*", "<", `<* (p:'a->num) (q:'a->num) = \s. (p s) < (q s)`, OP_FIX);;
let GREATER_def = new_infix_definition
  (">*", ">", `>* (p:'a->num) (q:'a->num) = \s. (p s) > (q s)`, OP_FIX);;
let LESS_EQ_def = new_infix_definition
  ("<=*", "<=", `<=* (p:'a->num) (q:'a->num) = \s. (p s) <= (q s)`, OP_FIX);;
let GREATER_EQ_def = new_infix_definition
  (">=*", ">=", `>=* (p:'a->num) (q:'a->num) = \s. (p s) >= (q s)`, OP_FIX);;
let EQ_def = new_infix_definition
  ("=*", "=", `=* (p:'a->'b) (q:'a->'b) = \s. (p s) = (q s)`, OP_FIX);;
let NEQ_def = new_infix_definition
  ("<>*", "=", `<>* (p:'a->'b) (q:'a->'b) = \s. ~((p s) = (q s))`, OP_FIX);;
let GE_def = new_infix_definition
  ("=>*", "<=>", `=>* (p:'a->bool) (r1:'a->'b) (r2:'a->'b) =
                        \s. if (p s) then r1 s else r2 s`, OP_FIX);;
let PLUS_def = new_infix_definition
  ("+*", "+", `+* (p:'a->num) (q:'a->num) = \s. (p s) + (q s)`, OP_FIX);;
let SUB_def = new_infix_definition
  ("-*", "-", `-* (p:'a->num) (q:'a->num) = \s. (p s) - (q s)`, OP_FIX);;
let MUL_def = new_infix_definition
  ("**", "*", `(**) (p:'a->num) (q:'a->num) = \s. ((p s) * (q s))`, OP_FIX);;
let SUC_def = new_definition
  (`Suc (p:'a->num) = \s. SUC (p s)`);;
let PRE_def = new_definition
  (`Pre (p:'a->num) = \s. PRE (p s)`);;
let MOD_def = new_infix_definition
  ("%*", "MOD", `%* (p:'a->num) (q:'a->num) = \s. (p s) MOD (q s)`, OP_FIX);;
let DIV_def = new_infix_definition
  ("/*", "/", `/* (p:'a->num) (q:'a->num) = \s. (p s) DIV (q s)`, OP_FIX);;
let EXP_def = new_infix_definition
  ("***", "EXP", `*** (p:'a->num) (q:'a->num) = \s. (p s) EXP (q s)`, OP_FIX);;

(* State dependent index *)
(* Weakness in defining priority: does o have same prio as Ind? *)
let IND_def = new_infix_definition
  ("Ind", "o", `Ind (a:'a->('b->'c)) (i:'a->'b) = \s. (a s) (i s)`, OP_FIX);;

(* More State dependent operators to be defined ??? *)

(*  Be aware that (!i :: i <= m. P i) = (!i. i <= m ==> P i) *)
let FORALL_LE_def = new_definition
   (`!<=* (P:num->('a->bool)) m = (\s:'a. (!i. i <= m ==> ((P i)s)))`);;

(*  Be aware that ?i :: i <= m. P i == ?i. i <= m /\ P i *)
let EXISTS_LE_def = new_definition
   (`?<=* (P:num->('a->bool)) m = (\s:'a. (?i. i <= m /\ ((P i)s)))`);;

let EXISTS_LT_def = new_definition
   (`?<* (P:num->('a->bool)) m = (\s:'a. (?i. i < m /\ ((P i)s)))`);;

let AND_LE_N_def = new_recursive_definition
   num_RECURSION
   (`(!P. /<=\* P 0       = (P:num->('a->bool)) 0) /\
     (!P. /<=\* P (SUC i) = ((/<=\* P i) /\* (P (SUC i))))`);;

let OR_LE_N_def = new_recursive_definition
   num_RECURSION
   (`(!P. \<=/* P 0       = (P:num->('a->bool)) 0) /\
     (!P. (\<=/* P (SUC i)) = ((\<=/* P i) \/* (P (SUC i))))`);;

let AND_LT_N_def = new_recursive_definition
   num_RECURSION
   (`(!P. /<\* P 0       = (False:'a->bool)) /\
     (!P. /<\* P (SUC i) = ((/<\* P i) /\* (P i)))`);;

let OR_LT_N_def = new_recursive_definition
   num_RECURSION
   (`(!P. \</* P 0       = (False:'a->bool)) /\
     (!P. \</* P (SUC i) = ((\</* P i) \/* (P i)))`);;

(*-------------------------------------------------------------------------*)
(* Theorems valid in this theory                                           *)
(*-------------------------------------------------------------------------*)

let s  = `s:'a`;;
let p  = `p:'a->bool`;;
let q  = `q:'a->bool`;;
let r  = `r:'a->bool`;;
let i  = `i:num`;;
let P  = `P:num->('a->bool)`;;

let IMPLY_WEAK_lemma1 = prove_thm
   ("IMPLY_WEAK_lemma1",
    (`!p q p' q' (s:'a).
         ( (((p /\* q') \/* (p' /\* q)) \/* (q /\* q')) s ) ==> ((q \/* q') s)`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:117:4:IMPLY_WEAK_lemma1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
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
           (((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool)) (s :'a))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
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
                (q :'a->bool)) (q' :'a->bool)) (s :'a))))))))))))) [2]
  proof
    let p p' q q' be 'a->bool;
    let s be 'a;
    (q':'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [3]
    proof
      assume (q':'a->bool) (s:'a) [4];
      assume (p:'a->bool) (s:'a) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
    (q:'a->bool) (s:'a)
    ==> (p':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [6]
    proof
      assume (q:'a->bool) (s:'a) [7];
      assume (p':'a->bool) (s:'a) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),8,7;
    (q':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [9]
    proof
      assume (q':'a->bool) (s:'a) [10];
      assume (q:'a->bool) (s:'a) [11];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),11,10;
    (p:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a) \/
    (p':'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
    (q:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [12]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),3,6,9;
    ((p:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a) \/
     (p':'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) \/
    (q:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SYM (SPEC_ALL DISJ_ASSOC)]),12;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let IMPLY_WEAK_lemma2 = prove_thm
   ("IMPLY_WEAK_lemma2",
    `!p q p' q' (s:'a).
         ((((Not p) /\* q') \/* ((Not p') /\* q)) \/* (q /\* q'))s
       ==>
         (q \/* q')s`,
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:130:4:IMPLY_WEAK_lemma2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q' :'a->bool).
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
           (((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (q' :'a->bool)) (s :'a))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p' :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q' :'a->bool).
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
                (q :'a->bool)) (q' :'a->bool)) (s :'a))))))))))))) [2]
  proof
    let p p' q q' be 'a->bool;
    let s be 'a;
    (q':'a->bool) (s:'a)
    ==> ~(p:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [3]
    proof
      assume (q':'a->bool) (s:'a) [4];
      assume ~(p:'a->bool) (s:'a) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
    (q:'a->bool) (s:'a)
    ==> ~(p':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [6]
    proof
      assume (q:'a->bool) (s:'a) [7];
      assume ~(p':'a->bool) (s:'a) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),8,7;
    (q':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [9]
    proof
      assume (q':'a->bool) (s:'a) [10];
      assume (q:'a->bool) (s:'a) [11];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),11,10;
    ~(p:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a) \/
    ~(p':'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
    (q:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [12]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),3,6,9;
    (~(p:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a) \/
     ~(p':'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) \/
    (q:'a->bool) (s:'a) /\ (q':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a) [13] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GEN_ALL (SYM (SPEC_ALL CONJ_ASSOC));
  SYM (SPEC_ALL DISJ_ASSOC);
  NOT_CLAUSES;
  DE_MORGAN_THM]),12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; AND_def; OR_def]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let IMPLY_WEAK_lemma3 = prove_thm
   ("IMPLY_WEAK_lemma3",
    `!p q r (s:'a).
         ((((Not p) /\* r) \/* ((Not q) /\* q)) \/* (q /\* r))s
       ==>
         r s`,
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:148:4:IMPLY_WEAK_lemma3:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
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
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
             (r :'a->bool))) (s :'a))) ((r :'a->bool) (s :'a))))))))))) [1]
proof
  let p q r be 'a->bool;
  let s be 'a;
  (q:'a->bool) (s:'a) ==> ~(q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [2]
  proof
    assume (q:'a->bool) (s:'a) [3];
    assume ~(q:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (RES_TAC),4,3;
  ~(p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
  ~(q:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
  (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)
  ==> (r:'a->bool) (s:'a) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (~(p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
   ~(q:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) \/
  (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)
  ==> (r:'a->bool) (s:'a) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SYM (SPEC_ALL DISJ_ASSOC)]),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; AND_def; OR_def]),6;
|miz})));;

let IMPLY_WEAK_lemma4 = prove_thm
  ("IMPLY_WEAK_lemma4",
   `!p q p' q' r r' (s:'a).
        ((((Not(p \/* p')) /\* (p \/* r')) \/*
          ((Not(q \/* q')) /\* (q \/* r))) \/*
         ((q \/* r) /\* (p \/* r')))s
      ==>
        ((p /\* q) \/* r \/* r')s`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:161:4:IMPLY_WEAK_lemma4:0", {miz|(((!) :(('a->bool)->bool)->bool)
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
                   (r :'a->bool)) (r' :'a->bool))) (s :'a))))))))))))))))) [1]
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
                     (r :'a->bool)) (r' :'a->bool))) (s :'a))))))))))))))))) [2]
  proof
    let p' q' p q r r' be 'a->bool;
    let s be 'a;
    (p:'a->bool) (s:'a)
    ==> ~(p':'a->bool) (s:'a)
    ==> ~(p:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [3]
    proof
      assume (p:'a->bool) (s:'a) [4];
      assume ~(p':'a->bool) (s:'a) [5];
      assume ~(p:'a->bool) (s:'a) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),6,5,4;
    (r':'a->bool) (s:'a)
    ==> ~(p':'a->bool) (s:'a)
    ==> ~(p:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [7]
    proof
      assume (r':'a->bool) (s:'a) [8];
      assume ~(p':'a->bool) (s:'a) [9];
      assume ~(p:'a->bool) (s:'a) [10];
      (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
      (r:'a->bool) (s:'a) \/
      (r':'a->bool) (s:'a) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),10,9,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),10,9,8,11;
    (q:'a->bool) (s:'a)
    ==> ~(q':'a->bool) (s:'a)
    ==> ~(q:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [12]
    proof
      assume (q:'a->bool) (s:'a) [13];
      assume ~(q':'a->bool) (s:'a) [14];
      assume ~(q:'a->bool) (s:'a) [15];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),15,14,13;
    (r:'a->bool) (s:'a)
    ==> ~(q':'a->bool) (s:'a)
    ==> ~(q:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [16]
    proof
      assume (r:'a->bool) (s:'a) [17];
      assume ~(q':'a->bool) (s:'a) [18];
      assume ~(q:'a->bool) (s:'a) [19];
      (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
      (r:'a->bool) (s:'a) \/
      (r':'a->bool) (s:'a) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),19,18,17;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),19,18,17,20;
    (p:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [21]
    proof
      assume (p:'a->bool) (s:'a) [22];
      assume (q:'a->bool) (s:'a) [23];
      (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
      (r:'a->bool) (s:'a) \/
      (r':'a->bool) (s:'a) [24]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),23,22;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),23,22,24;
    (r':'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [25]
    proof
      assume (r':'a->bool) (s:'a) [26];
      assume (q:'a->bool) (s:'a) [27];
      (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
      (r:'a->bool) (s:'a) \/
      (r':'a->bool) (s:'a) [28]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),27,26;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),27,26,28;
    (p:'a->bool) (s:'a)
    ==> (r:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [29]
    proof
      assume (p:'a->bool) (s:'a) [30];
      assume (r:'a->bool) (s:'a) [31];
      (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
      (r:'a->bool) (s:'a) \/
      (r':'a->bool) (s:'a) [32]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),31,30;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),31,30,32;
    (r':'a->bool) (s:'a)
    ==> (r:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [33]
    proof
      assume (r':'a->bool) (s:'a) [34];
      assume (r:'a->bool) (s:'a) [35];
      (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
      (r:'a->bool) (s:'a) \/
      (r':'a->bool) (s:'a) [36]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),35,34;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),35,34,36;
    ~(p:'a->bool) (s:'a) /\
    ~(p':'a->bool) (s:'a) /\
    ((p:'a->bool) (s:'a) \/ (r':'a->bool) (s:'a)) \/
    ~(q:'a->bool) (s:'a) /\
    ~(q':'a->bool) (s:'a) /\
    ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) \/
    ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\
    ((p:'a->bool) (s:'a) \/ (r':'a->bool) (s:'a))
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [37]
      by MIZ3_HOL_BRANCHES [] 8 (REPEAT STRIP_TAC),3,7,12,16,21,25,29,33;
    (~((p:'a->bool) (s:'a) \/ (p':'a->bool) (s:'a)) /\
     ((p:'a->bool) (s:'a) \/ (r':'a->bool) (s:'a)) \/
     ~((q:'a->bool) (s:'a) \/ (q':'a->bool) (s:'a)) /\
     ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))) \/
    ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\
    ((p:'a->bool) (s:'a) \/ (r':'a->bool) (s:'a))
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (r':'a->bool) (s:'a) [38] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [SYM (SPEC_ALL DISJ_ASSOC);
  GEN_ALL (SYM (SPEC_ALL CONJ_ASSOC));
  NOT_CLAUSES;
  DE_MORGAN_THM]),37;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; AND_def; OR_def]),38;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let IMPLY_WEAK_lemma5 = prove_thm
  ("IMPLY_WEAK_lemma5",
   `!p q r (s:'a).
        ((p /\* r) \/* (((p \/* q) /\* (q \/* r)) \/* r)) s
      ==>
        (q \/* r) s`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:179:4:IMPLY_WEAK_lemma5:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          (((((\/*) :('a->bool)->('a->bool)->'a->bool)
             ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
              (r :'a->bool)))
            ((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (q :'a->bool)))
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 (q :'a->bool)) (r :'a->bool)))) (r :'a->bool)))
           (s :'a)))
         (((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
           (r :'a->bool)) (s :'a))))))))))) [1]
proof
  let p q r be 'a->bool;
  let s be 'a;
  (r:'a->bool) (s:'a)
  ==> (p:'a->bool) (s:'a)
  ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [2]
  proof
    assume (r:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
    (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),4,3,5;
  (q:'a->bool) (s:'a)
  ==> (p:'a->bool) (s:'a)
  ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [6]
  proof
    assume (q:'a->bool) (s:'a) [7];
    assume (p:'a->bool) (s:'a) [8];
    (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),8,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),8,7,9;
  (q:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [10]
  proof
    assume (q:'a->bool) (s:'a) [11];
    (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [12]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (RES_TAC),11,12;
  (r:'a->bool) (s:'a)
  ==> (q:'a->bool) (s:'a)
  ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [13]
  proof
    assume (r:'a->bool) (s:'a) [14];
    assume (q:'a->bool) (s:'a) [15];
    (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [16]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),15,14;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),15,14,16;
  (r:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [17]
  proof
    assume (r:'a->bool) (s:'a) [18];
    (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [19]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (RES_TAC),18,19;
  (p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
  ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
  ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) \/
  (r:'a->bool) (s:'a)
  ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [20]
    by MIZ3_HOL_BRANCHES [] 6 (REPEAT STRIP_TAC),2,6,2,10,13,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),20;
|miz})));;

let IMPLY_WEAK_lemma6 = prove_thm
  ("IMPLY_WEAK_lemma6",
   `!p q b r (s:'a).
        ((r /\* q) \/* (p /\* b) \/* (b /\* q)) s
      ==>
        ((q /\* r) \/* b) s`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:191:4:IMPLY_WEAK_lemma6:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(b :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (r :'a->bool)) (q :'a->bool)))
              ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (p :'a->bool)) (b :'a->bool)))
               ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                 (b :'a->bool)) (q :'a->bool)))) (s :'a)))
           (((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (b :'a->bool)) (s :'a))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(b :'a->bool).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (r :'a->bool)) (q :'a->bool)))
                ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (p :'a->bool)) (b :'a->bool)))
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (b :'a->bool)) (q :'a->bool)))) (s :'a)))
             (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (b :'a->bool))
              (s :'a))))))))))))) [2]
  proof
    let p q r b be 'a->bool;
    let s be 'a;
    (q:'a->bool) (s:'a)
    ==> (r:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (b:'a->bool) (s:'a) [3]
    proof
      assume (q:'a->bool) (s:'a) [4];
      assume (r:'a->bool) (s:'a) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
    (b:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (b:'a->bool) (s:'a) [6]
    proof
      assume (b:'a->bool) (s:'a) [7];
      assume (p:'a->bool) (s:'a) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),8,7;
    (q:'a->bool) (s:'a)
    ==> (b:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (b:'a->bool) (s:'a) [9]
    proof
      assume (q:'a->bool) (s:'a) [10];
      assume (b:'a->bool) (s:'a) [11];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),11,10;
    (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
    (p:'a->bool) (s:'a) /\ (b:'a->bool) (s:'a) \/
    (b:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (b:'a->bool) (s:'a) [12]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),3,6,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let IMPLY_WEAK_lemma7 = prove_thm
  ("IMPLY_WEAK_lemma7",
   `!p q b r (s:'a).
        (((r /\* q) \/* ((r /\* p) /\* b)) \/* (b /\* q)) s
      ==>
        ((q /\* r) \/* b) s`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:202:4:IMPLY_WEAK_lemma7:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(b :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool)
            (((((\/*) :('a->bool)->('a->bool)->'a->bool)
               ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                   (r :'a->bool)) (q :'a->bool)))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    (r :'a->bool)) (p :'a->bool))) (b :'a->bool))))
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (b :'a->bool)) (q :'a->bool))) (s :'a)))
           (((((\/*) :('a->bool)->('a->bool)->'a->bool)
              ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                (q :'a->bool)) (r :'a->bool))) (b :'a->bool)) (s :'a))))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(b :'a->bool).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((==>) :bool->bool->bool)
              (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                 ((((\/*) :('a->bool)->('a->bool)->'a->bool)
                   ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                     (r :'a->bool)) (q :'a->bool)))
                  ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                    ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                      (r :'a->bool)) (p :'a->bool))) (b :'a->bool))))
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (b :'a->bool)) (q :'a->bool))) (s :'a)))
             (((((\/*) :('a->bool)->('a->bool)->'a->bool)
                ((((/\*) :('a->bool)->('a->bool)->'a->bool)
                  (q :'a->bool)) (r :'a->bool))) (b :'a->bool))
              (s :'a))))))))))))) [2]
  proof
    let p q r b be 'a->bool;
    let s be 'a;
    (q:'a->bool) (s:'a)
    ==> (r:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (b:'a->bool) (s:'a) [3]
    proof
      assume (q:'a->bool) (s:'a) [4];
      assume (r:'a->bool) (s:'a) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,4;
    (b:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a)
    ==> (r:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (b:'a->bool) (s:'a) [6]
    proof
      assume (b:'a->bool) (s:'a) [7];
      assume (p:'a->bool) (s:'a) [8];
      assume (r:'a->bool) (s:'a) [9];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,7;
    (q:'a->bool) (s:'a)
    ==> (b:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (b:'a->bool) (s:'a) [10]
    proof
      assume (q:'a->bool) (s:'a) [11];
      assume (b:'a->bool) (s:'a) [12];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),12,11;
    ((r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
     ((r:'a->bool) (s:'a) /\ (p:'a->bool) (s:'a)) /\
     (b:'a->bool) (s:'a)) \/
    (b:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (b:'a->bool) (s:'a) [13]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),3,6,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let CONJ_COMM_DISJ_lemma_a = TAC_PROOF
    (([],
      `!p q r (s:'a).
           (r s /\ q s) \/ p s
         ==>
	   (q s /\ r s) \/ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:213:4:CONJ_COMM_DISJ_lemma_a:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/ (p:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
        (p:'a->bool) (s:'a) [1]
proof
  !(q:'a->bool) (r:'a->bool) (p:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
          (p:'a->bool) (s:'a) [2]
  proof
    let q r p be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [3];
    assume (r:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(q:'a->bool) (r:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/
          (p:'a->bool) (s:'a) [5]
  proof
    let q r p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
|miz})));;

let CONJ_COMM_DISJ_lemma_b = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (q s /\ r s) \/ p s
       ==>
         (r s /\ q s) \/ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:222:4:CONJ_COMM_DISJ_lemma_b:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/ (p:'a->bool) (s:'a)
    ==> (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (p:'a->bool) (s:'a) [1]
proof
  !(r:'a->bool) (q:'a->bool) (p:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
          (p:'a->bool) (s:'a) [2]
  proof
    let r q p be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [3];
    assume (q:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(r:'a->bool) (q:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
          (p:'a->bool) (s:'a) [5]
  proof
    let r q p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
|miz})));;

let CONJ_COMM_DISJ_lemma = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (r s /\ q s) \/ p s
       <=> (q s /\ r s) \/ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:231:4:CONJ_COMM_DISJ_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((r :'a->bool) (s :'a)))
             ((q :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a))))
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
            ((r :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((=) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((r :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a))))
           ((((\/) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a)))))))))))) [2]
  proof
    let q r p be 'a->bool;
    let s be 'a;
  qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL CONJ_COMM_DISJ_lemma_a)
     (SPEC_ALL CONJ_COMM_DISJ_lemma_b));
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let AND_COMM_OR_lemma = prove_thm
  ("AND_COMM_OR_lemma",
   `!(p:'a->bool) q r. ((r /\* q) \/* p) = ((q /\* r) \/* p)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:241:4:AND_COMM_OR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
           (q :'a->bool))) (p :'a->bool)))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (p :'a->bool))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        ((((=) :('a->bool)->('a->bool)->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
             (q :'a->bool))) (p :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (p :'a->bool))))))))) [2]
  proof
    let q r p be 'a->bool;
    (\(s:'a).
     (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/ (p:'a->bool) (s:'a)) =
    (\(s:'a).
     (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) \/ (p:'a->bool) (s:'a)) [3]
      by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] CONJ_COMM_DISJ_lemma));
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let CONJ_DISJ_COMM_lemma_a = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (p s /\ (r s \/ q s))
       ==>
         (p s /\ (q s \/ r s))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:249:4:CONJ_DISJ_COMM_lemma_a:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
    ==> (p:'a->bool) (s:'a) /\
        ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) [1]
proof
  !(r:'a->bool) (p:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [2]
  proof
    let r p be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [5]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [6];
    assume (p:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
  !(q:'a->bool) (p:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [8]
  proof
    let q p be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [9];
    assume (p:'a->bool) (s:'a) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [11]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [12];
    assume (p:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),13,12;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,5,8,11;
|miz})));;

let CONJ_DISJ_COMM_lemma_b = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (p s /\ (q s \/ r s))
        ==>
         (p s /\ (r s \/ q s))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:259:4:CONJ_DISJ_COMM_lemma_b:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))
    ==> (p:'a->bool) (s:'a) /\
        ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) [1]
proof
  !(q:'a->bool) (p:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [2]
  proof
    let q p be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [5]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [6];
    assume (p:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
  !(r:'a->bool) (p:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [8]
  proof
    let r p be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [9];
    assume (p:'a->bool) (s:'a) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [11]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [12];
    assume (p:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),13,12;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,5,8,11;
|miz})));;

let CONJ_DISJ_COMM_lemma = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (p s /\ (r s \/ q s))
       = (p s /\ (q s \/ r s))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:269:4:CONJ_DISJ_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((((\/) :bool->bool->bool) ((r :'a->bool) (s :'a)))
            ((q :'a->bool) (s :'a)))))
         ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
           ((r :'a->bool) (s :'a))))))))))))) [1]
proof
  let p q r be 'a->bool;
  let s be 'a;
qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL CONJ_DISJ_COMM_lemma_a)
     (SPEC_ALL CONJ_DISJ_COMM_lemma_b));
|miz})));;

let AND_OR_COMM_lemma = prove_thm
  ("AND_OR_COMM_lemma",
   `!(p:'a->bool) q r.
        p /\* (r \/* q)
      = p /\* (q \/* r)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:279:4:AND_OR_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
          (q :'a->bool))))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool)))))))))) [1]
proof
  let p q r be 'a->bool;
  (\(s:'a).
       (p:'a->bool) (s:'a) /\
       ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))) =
  (\(s:'a).
       (p:'a->bool) (s:'a) /\
       ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))) [2]
    by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] CONJ_DISJ_COMM_lemma));
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),2;
|miz})));;

let DISJ_COMM_CONJ_lemma_a = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (r s \/ q s) /\ p s
       ==>
         (q s \/ r s) /\ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:289:4:DISJ_COMM_CONJ_lemma_a:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\ (p:'a->bool) (s:'a)
    ==> ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\
        (p:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [2]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
    assume (r:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(r:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [5]
  proof
    let r p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [6];
    assume (r:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [8]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [9];
    assume (q:'a->bool) (s:'a) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
  !(q:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [11]
  proof
    let q p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [12];
    assume (q:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),13,12;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,5,8,11;
|miz})));;

let DISJ_COMM_CONJ_lemma_b = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (q s \/ r s) /\ p s
       ==>
         (r s \/ q s) /\ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:299:4:DISJ_COMM_CONJ_lemma_b:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\ (p:'a->bool) (s:'a)
    ==> ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
        (p:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [2]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
    assume (q:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(q:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [5]
  proof
    let q p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [6];
    assume (q:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [8]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [9];
    assume (r:'a->bool) (s:'a) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
  !(r:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [11]
  proof
    let r p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [12];
    assume (r:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),13,12;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,5,8,11;
|miz})));;

let DISJ_COMM_CONJ_lemma = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (r s \/ q s) /\ p s
       <=> (q s \/ r s) /\ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:309:4:DISJ_COMM_CONJ_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((\/) :bool->bool->bool) ((r :'a->bool) (s :'a)))
             ((q :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a))))
         ((((/\) :bool->bool->bool)
           ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
            ((r :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((=) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((\/) :bool->bool->bool) ((r :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a))))
           ((((/\) :bool->bool->bool)
             ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a)))))))))))) [2]
  proof
    let q r p be 'a->bool;
    let s be 'a;
  qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL DISJ_COMM_CONJ_lemma_a)
     (SPEC_ALL DISJ_COMM_CONJ_lemma_b));
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let OR_COMM_AND_lemma = prove_thm
  ("OR_COMM_AND_lemma",
   `!(p:'a->bool) q r.
        (r \/* q) /\* p
      = (q \/* r) /\* p`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:319:4:OR_COMM_AND_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
           (q :'a->bool))) (p :'a->bool)))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (p :'a->bool))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        ((((=) :('a->bool)->('a->bool)->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
             (q :'a->bool))) (p :'a->bool)))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (p :'a->bool))))))))) [2]
  proof
    let q r p be 'a->bool;
    (\(s:'a).
     ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
     (p:'a->bool) (s:'a)) =
    (\(s:'a).
     ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) /\
     (p:'a->bool) (s:'a)) [3]
      by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] DISJ_COMM_CONJ_lemma));
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let DISJ_COMM_DISJ_lemma_a = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (r s \/ q s) \/ p s
       ==>
         (q s \/ r s) \/ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:329:4:DISJ_COMM_DISJ_lemma_a:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) \/ (p:'a->bool) (s:'a)
    ==> ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) \/
        (p:'a->bool) (s:'a) [1]
proof
  !(q:'a->bool) (r:'a->bool) (p:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) \/
          (p:'a->bool) (s:'a) [2]
  proof
    let q r p be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(q:'a->bool) (r:'a->bool) (p:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) \/
          (p:'a->bool) (s:'a) [4]
  proof
    let q r p be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  !(q:'a->bool) (r:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) \/
          (p:'a->bool) (s:'a) [6]
  proof
    let q r p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),7;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,4,6;
|miz})));;

let DISJ_COMM_DISJ_lemma_b = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (q s \/ r s) \/ p s
       ==>
         (r s \/ q s) \/ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:338:4:DISJ_COMM_DISJ_lemma_b:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) \/ (p:'a->bool) (s:'a)
    ==> ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) \/
        (p:'a->bool) (s:'a) [1]
proof
  !(r:'a->bool) (q:'a->bool) (p:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) \/
          (p:'a->bool) (s:'a) [2]
  proof
    let r q p be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(r:'a->bool) (q:'a->bool) (p:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) \/
          (p:'a->bool) (s:'a) [4]
  proof
    let r q p be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  !(r:'a->bool) (q:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) \/
          (p:'a->bool) (s:'a) [6]
  proof
    let r q p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),7;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,4,6;
|miz})));;

let DISJ_COMM_DISJ_lemma = TAC_PROOF
  (([],
    `!(p:'a->bool) q r s. (r s \/ q s) \/ p s <=> (q s \/ r s) \/ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:347:4:DISJ_COMM_DISJ_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((\/) :bool->bool->bool) ((r :'a->bool) (s :'a)))
             ((q :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a))))
         ((((\/) :bool->bool->bool)
           ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
            ((r :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((=) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              ((((\/) :bool->bool->bool) ((r :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a))))
           ((((\/) :bool->bool->bool)
             ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a)))))))))))) [2]
  proof
    let q r p be 'a->bool;
    let s be 'a;
  qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL DISJ_COMM_DISJ_lemma_a)
     (SPEC_ALL DISJ_COMM_DISJ_lemma_b));
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let OR_COMM_OR_lemma = prove_thm
  ("OR_COMM_OR_lemma",
   `!(p:'a->bool) q r. (r \/* q) \/* p = (q \/* r) \/* p`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:355:4:OR_COMM_OR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
           (q :'a->bool))) (p :'a->bool)))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (p :'a->bool))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        ((((=) :('a->bool)->('a->bool)->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool)
            ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
             (q :'a->bool))) (p :'a->bool)))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (p :'a->bool))))))))) [2]
  proof
    let q r p be 'a->bool;
    (\(s:'a).
     ((r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) \/
     (p:'a->bool) (s:'a)) =
    (\(s:'a).
     ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) \/
     (p:'a->bool) (s:'a)) [3]
      by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] DISJ_COMM_DISJ_lemma));
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let DISJ_DISJ_COMM_lemma_a = TAC_PROOF
  (([], `!p q r (s:'a). p s \/ (r s \/ q s) ==> p s \/ (q s \/ r s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:363:4:DISJ_DISJ_COMM_lemma_a:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) \/
        (q:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) \/
          (r:'a->bool) (s:'a) [2]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) \/
          (r:'a->bool) (s:'a) [4]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) \/
          (r:'a->bool) (s:'a) [6]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),7;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,4,6;
|miz})));;

let DISJ_DISJ_COMM_lemma_b = TAC_PROOF
  (([], `!p q r (s:'a). p s \/ (q s \/ r s) ==> p s \/ (r s \/ q s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:368:4:DISJ_DISJ_COMM_lemma_b:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) \/
        (q:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (r:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) [2]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (r:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) [4]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (r:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) [6]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),7;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,4,6;
|miz})));;

let DISJ_DISJ_COMM_lemma = TAC_PROOF
  (([], `!p q r (s:'a). p s \/ (r s \/ q s) <=> p s \/ (q s \/ r s) `),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:373:4:DISJ_DISJ_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((((\/) :bool->bool->bool) ((r :'a->bool) (s :'a)))
            ((q :'a->bool) (s :'a)))))
         ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
           ((r :'a->bool) (s :'a))))))))))))) [1]
proof
  let p q r be 'a->bool;
  let s be 'a;
qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL DISJ_DISJ_COMM_lemma_a)
     (SPEC_ALL DISJ_DISJ_COMM_lemma_b));
|miz})));;

let OR_OR_COMM_lemma = prove_thm
  ("OR_OR_COMM_lemma",
   (`!(p:'a->bool) q r. p \/* (r \/* q) = p \/* (q \/* r)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:380:4:OR_OR_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
          (q :'a->bool))))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool)))))))))) [1]
proof
  let p q r be 'a->bool;
  (\(s:'a).
       (p:'a->bool) (s:'a) \/
       (r:'a->bool) (s:'a) \/
       (q:'a->bool) (s:'a)) =
  (\(s:'a).
       (p:'a->bool) (s:'a) \/
       (q:'a->bool) (s:'a) \/
       (r:'a->bool) (s:'a)) [2]
    by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] DISJ_DISJ_COMM_lemma));
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def]),2;
|miz})));;

let CONJ_COMM_CONJ_lemma_a = TAC_PROOF
  (([], `!p q r (s:'a). (r s /\ q s) /\ p s ==> (q s /\ r s) /\ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:388:4:CONJ_COMM_CONJ_lemma_a:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    ((r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) /\ (p:'a->bool) (s:'a)
    ==> ((q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)) /\
        (p:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) [2]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
    assume (q:'a->bool) (s:'a) [4];
    assume (r:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) [6]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [7];
    assume (q:'a->bool) (s:'a) [8];
    assume (r:'a->bool) (s:'a) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,7;
  !(q:'a->bool) (r:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [10]
  proof
    let q r p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [11];
    assume (q:'a->bool) (s:'a) [12];
    assume (r:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),13,12,11;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,6,10;
|miz})));;

let CONJ_COMM_CONJ_lemma_b = TAC_PROOF
  (([], `!p q r (s:'a). (q s /\ r s) /\ p s ==> (r s /\ q s) /\ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:392:4:CONJ_COMM_CONJ_lemma_b:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    ((q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)) /\ (p:'a->bool) (s:'a)
    ==> ((r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) /\
        (p:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) [2]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
    assume (r:'a->bool) (s:'a) [4];
    assume (q:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) [6]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [7];
    assume (r:'a->bool) (s:'a) [8];
    assume (q:'a->bool) (s:'a) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,7;
  !(r:'a->bool) (q:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [10]
  proof
    let r q p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [11];
    assume (r:'a->bool) (s:'a) [12];
    assume (q:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),13,12,11;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,6,10;
|miz})));;

let CONJ_COMM_CONJ_lemma = TAC_PROOF
  (([], `!p q r (s:'a). (r s /\ q s) /\ p s <=> (q s /\ r s) /\ p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:396:4:CONJ_COMM_CONJ_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((r :'a->bool) (s :'a)))
             ((q :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a))))
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
            ((r :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a)))))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((=) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((r :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((r :'a->bool) (s :'a)))) ((p :'a->bool) (s :'a)))))))))))) [2]
  proof
    let q r p be 'a->bool;
    let s be 'a;
  qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL CONJ_COMM_CONJ_lemma_a)
     (SPEC_ALL CONJ_COMM_CONJ_lemma_b));
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let AND_COMM_AND_lemma = prove_thm
  ("AND_COMM_AND_lemma",
   `!(p:'a->bool) q r. (r /\* q) /\* p = (q /\* r) /\* p`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:403:4:AND_COMM_AND_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
           (q :'a->bool))) (p :'a->bool)))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))) (p :'a->bool))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        ((((=) :('a->bool)->('a->bool)->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool)
            ((((/\*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
             (q :'a->bool))) (p :'a->bool)))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))) (p :'a->bool))))))))) [2]
  proof
    let q r p be 'a->bool;
    (\(s:'a).
     ((r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) /\
     (p:'a->bool) (s:'a)) =
    (\(s:'a).
     ((q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)) /\
     (p:'a->bool) (s:'a)) [3]
      by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] CONJ_COMM_CONJ_lemma));
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let CONJ_CONJ_COMM_lemma_a = TAC_PROOF
  (([], `!p q r (s:'a). p s /\ (r s /\ q s) ==> p s /\ (q s /\ r s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:411:4:CONJ_CONJ_COMM_lemma_a:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\
        (q:'a->bool) (s:'a) /\
        (r:'a->bool) (s:'a) [1]
proof
  !(q:'a->bool) (r:'a->bool) (p:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [2]
  proof
    let q r p be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [3];
    assume (r:'a->bool) (s:'a) [4];
    assume (p:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
  !(r:'a->bool) (p:'a->bool) (q:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) [6]
  proof
    let r p q be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [7];
    assume (r:'a->bool) (s:'a) [8];
    assume (p:'a->bool) (s:'a) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,7;
  !(q:'a->bool) (p:'a->bool) (r:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) [10]
  proof
    let q p r be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [11];
    assume (r:'a->bool) (s:'a) [12];
    assume (p:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),13,12,11;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,6,10;
|miz})));;

let CONJ_CONJ_COMM_lemma_b = TAC_PROOF
  (([], `!p q r (s:'a). p s /\ (q s /\ r s) ==> p s /\ (r s /\ q s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:415:4:CONJ_CONJ_COMM_lemma_b:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\
        (r:'a->bool) (s:'a) /\
        (q:'a->bool) (s:'a) [1]
proof
  !(r:'a->bool) (q:'a->bool) (p:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [2]
  proof
    let r q p be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [3];
    assume (q:'a->bool) (s:'a) [4];
    assume (p:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
  !(q:'a->bool) (p:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a) [6]
  proof
    let q p r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [7];
    assume (q:'a->bool) (s:'a) [8];
    assume (p:'a->bool) (s:'a) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),9,8,7;
  !(r:'a->bool) (p:'a->bool) (q:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) [10]
  proof
    let r p q be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [11];
    assume (q:'a->bool) (s:'a) [12];
    assume (p:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),13,12,11;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,6,10;
|miz})));;

let CONJ_CONJ_COMM_lemma = TAC_PROOF
  (([], `!p q r (s:'a). p s /\ (r s /\ q s) <=> p s /\ (q s /\ r s) `),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:419:4:CONJ_CONJ_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((((/\) :bool->bool->bool) ((r :'a->bool) (s :'a)))
            ((q :'a->bool) (s :'a)))))
         ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
           ((r :'a->bool) (s :'a))))))))))))) [1]
proof
  let p q r be 'a->bool;
  let s be 'a;
qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL CONJ_CONJ_COMM_lemma_a)
     (SPEC_ALL CONJ_CONJ_COMM_lemma_b));
|miz})));;

let AND_AND_COMM_lemma = prove_thm
  ("AND_AND_COMM_lemma",
   `!(p:'a->bool) q r. p /\* (r /\* q) = p /\* (q /\* r)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:426:4:AND_AND_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
          (q :'a->bool))))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool)))))))))) [1]
proof
  let p q r be 'a->bool;
  (\(s:'a).
       (p:'a->bool) (s:'a) /\
       (r:'a->bool) (s:'a) /\
       (q:'a->bool) (s:'a)) =
  (\(s:'a).
       (p:'a->bool) (s:'a) /\
       (q:'a->bool) (s:'a) /\
       (r:'a->bool) (s:'a)) [2]
    by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] CONJ_CONJ_COMM_lemma));
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def]),2;
|miz})));;

let DISJ_CONJ_COMM_lemma_a = TAC_PROOF
  (([], `!p q r (s:'a). p s \/ (r s /\ q s) ==> p s \/ (q s /\ r s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:434:4:DISJ_CONJ_COMM_lemma_a:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) \/
        (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [2]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [4]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [5];
    assume (r:'a->bool) (s:'a) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,5;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,4;
|miz})));;

let DISJ_CONJ_COMM_lemma_b = TAC_PROOF
  (([], `!p q r (s:'a). p s \/ (q s /\ r s) ==> p s \/ (r s /\ q s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:439:4:DISJ_CONJ_COMM_lemma_b:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) \/
        (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) [2]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(p:'a->bool) (r:'a->bool) (q:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) [4]
  proof
    let p r q be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [5];
    assume (q:'a->bool) (s:'a) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,5;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,4;
|miz})));;

let DISJ_CONJ_COMM_lemma = TAC_PROOF
  (([], `!p q r (s:'a). p s \/ (r s /\ q s) <=> p s \/ (q s /\ r s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:444:4:DISJ_CONJ_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((((/\) :bool->bool->bool) ((r :'a->bool) (s :'a)))
            ((q :'a->bool) (s :'a)))))
         ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
           ((r :'a->bool) (s :'a))))))))))))) [1]
proof
  let p q r be 'a->bool;
  let s be 'a;
qed by STRIP_ASSUME_TAC
  (IMP_ANTISYM_RULE (SPEC_ALL DISJ_CONJ_COMM_lemma_a)
     (SPEC_ALL DISJ_CONJ_COMM_lemma_b));
|miz})));;

let OR_AND_COMM_lemma = prove_thm
  ("OR_AND_COMM_lemma",
   `!(p:'a->bool) q r. p \/* (r /\* q) = p \/* (q /\* r)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:451:4:OR_AND_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (r :'a->bool))
          (q :'a->bool))))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool)))))))))) [1]
proof
  let p q r be 'a->bool;
  (\(s:'a).
       (p:'a->bool) (s:'a) \/
       (r:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) =
  (\(s:'a).
       (p:'a->bool) (s:'a) \/
       (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)) [2]
    by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] DISJ_CONJ_COMM_lemma));
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),2;
|miz})));;

let NOT_NOT_lemma = prove_thm
   ("NOT_NOT_lemma",
    `!(p:'a->bool). (Not (Not p)) = p`,
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:459:4:NOT_NOT_lemma:0", {miz|!(p:'a->bool).
    (Not:('a->bool)->'a->bool)
    ((Not:('a->bool)->'a->bool) (p:'a->bool)) =
    (p:'a->bool) [1]
proof
  !(p:'a->bool). (\(s:'a). (p:'a->bool) (s:'a)) = (p:'a->bool) [2]
    by REWRITE_TAC [NOT_CLAUSES; ETA_AX];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1]),2;
|miz})));;

let DISJ_COMM_lemma = TAC_PROOF
   (([], `!p q (s:'a). p s \/ q s <=> q s \/ p s`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:466:4:DISJ_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         ((q :'a->bool) (s :'a))))
       ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
        ((p :'a->bool) (s :'a)))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((q :'a->bool) (s :'a))))
         ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
          ((p :'a->bool) (s :'a)))))))))) [2]
  proof
    let q p be 'a->bool;
    let s be 'a;
  qed by STRIP_ASSUME_TAC
  (SPECL [parse_term "(p (s:'a)):bool"; parse_term "(q (s:'a)):bool"]
     DISJ_SYM);
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

let OR_COMM_lemma = prove_thm
   ("OR_COMM_lemma",
    `!(p:'a->bool) q. (p \/* q) = (q \/* p)`,
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:472:4:OR_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       (q :'a->bool)))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (p :'a->bool))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool)))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (p :'a->bool))))))) [2]
  proof
    let q p be 'a->bool;
    ((((==>) :bool->bool->bool)
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((=) :bool->bool->bool)
              ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a))))
             ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((p :'a->bool) (s :'a)))))))))))
     ((((=) :('a->bool)->('a->bool)->bool)
       (\(s :'a).
        ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         ((q :'a->bool) (s :'a)))))
      (\(s :'a).
       ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
        ((p :'a->bool) (s :'a)))))) [3]
    proof
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q :'a->bool).
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((=) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((p :'a->bool) (s :'a)))
                      ((q :'a->bool) (s :'a))))
                    ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                     ((p :'a->bool) (s :'a)))))))))) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (STRIP_ASSUME_TAC
  (MK_ABS
     (SPECL [p; q]
        (ASSUME (parse_term "!(p:'a->bool) q s. p s \\/ q s <=> q s \\/ p s"))))),4;
    (\(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) =
    (\(s:'a). (q:'a->bool) (s:'a) \/ (p:'a->bool) (s:'a)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC DISJ_COMM_lemma),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

let OR_OR_lemma = prove_thm
   ("OR_OR_lemma",
    `!p:'a->bool. p \/* p = p`,
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:482:4:OR_OR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     (p :'a->bool))) (p :'a->bool)))) [1]
proof
  let p be 'a->bool;
qed by REWRITE_TAC [OR_def; ETA_AX];
|miz})));;

let DISJ_ASSOC_lemma = TAC_PROOF
   (([], `!p q  r (s:'a). ((p s \/ q s) \/ r s) <=> (p s \/ (q s \/ r s))`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:487:4:DISJ_ASSOC_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             ((q :'a->bool) (s :'a)))) ((r :'a->bool) (s :'a))))
         ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
           ((r :'a->bool) (s :'a))))))))))))) [1] by REWRITE_TAC [SYM (SPEC_ALL DISJ_ASSOC)];
|miz})));;

let OR_ASSOC_lemma = prove_thm
   ("OR_ASSOC_lemma",
    (`!(p:'a->bool) q r. (p \/* q) \/* r = p \/* (q \/* r)`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:491:4:OR_ASSOC_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (r :'a->bool)))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool)))))))))) [1]
proof
  let p q r be 'a->bool;
  ((((==>) :bool->bool->bool)
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(r :'a->bool).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((=) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 ((q :'a->bool) (s :'a)))) ((r :'a->bool) (s :'a))))
             ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
               ((r :'a->bool) (s :'a))))))))))))))
   ((((=) :('a->bool)->('a->bool)->bool)
     (\(s :'a).
      ((((\/) :bool->bool->bool)
        ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         ((q :'a->bool) (s :'a)))) ((r :'a->bool) (s :'a)))))
    (\(s :'a).
     ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
      ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
       ((r :'a->bool) (s :'a))))))) [2]
  proof
    assume (((!) :(('a->bool)->bool)->bool)
            (\(p :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(q :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(r :'a->bool).
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((=) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((((\/) :bool->bool->bool)
                         ((p :'a->bool) (s :'a)))
                        ((q :'a->bool) (s :'a))))
                      ((r :'a->bool) (s :'a))))
                    ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     ((((\/) :bool->bool->bool)
                       ((q :'a->bool) (s :'a)))
                      ((r :'a->bool) (s :'a))))))))))))) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (STRIP_ASSUME_TAC
  (MK_ABS
     (SPECL [p; q; r]
        (ASSUME
           (parse_term
              "!p q r (s:'a).\n                    ((p s \\/ q s) \\/ r s) <=> (p s \\/ (q s \\/ r s))"))))),3;
  (\(s:'a).
       ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) \/
       (r:'a->bool) (s:'a)) =
  (\(s:'a).
       (p:'a->bool) (s:'a) \/
       (q:'a->bool) (s:'a) \/
       (r:'a->bool) (s:'a)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC DISJ_ASSOC_lemma),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def]),4;
|miz})));;

let CONJ_WEAK_lemma = TAC_PROOF
  (([], `!p q (s:'a). p s /\ q s ==> q s`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:502:4:CONJ_WEAK_lemma:0", {miz|!(p:'a->bool) (q:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) [1] by REPEAT STRIP_TAC;
|miz})));;

let AND_IMPLY_WEAK_lemma = prove_thm
  ("AND_IMPLY_WEAK_lemma",
    `!p q (s:'a). (p /\* q) s ==> q s`,
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:506:4:AND_IMPLY_WEAK_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool)
        (((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool)) (s :'a))) ((q :'a->bool) (s :'a))))))))) [1]
proof
  !(p:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) [2] by REWRITE_TAC [CONJ_WEAK_lemma];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def]),2;
|miz})));;

let SYM_CONJ_WEAK_lemma = TAC_PROOF
  (([], `!p q (s:'a). p s /\ q s ==> p s`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:513:4:SYM_CONJ_WEAK_lemma:0", {miz|!(p:'a->bool) (q:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [1] by REPEAT STRIP_TAC;
|miz})));;

let SYM_AND_IMPLY_WEAK_lemma = prove_thm
  ("SYM_AND_IMPLY_WEAK_lemma",
    `!p q (s:'a). (p /\* q) s ==> p s`,
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:517:4:SYM_AND_IMPLY_WEAK_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool)
        (((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool)) (s :'a))) ((p :'a->bool) (s :'a))))))))) [1]
proof
  !(p:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [2] by REWRITE_TAC [SYM_CONJ_WEAK_lemma];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def]),2;
|miz})));;

let OR_IMPLY_WEAK_lemma = prove_thm
  ("OR_IMPLY_WEAK_lemma",
   `!p q (s:'a). p s ==> (p \/* q) s`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:524:4:OR_IMPLY_WEAK_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
       (((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool)) (s :'a))))))))) [1]
proof
  !(p:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [2]
  proof
    let p q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def]),2;
|miz})));;

let SYM_OR_IMPLY_WEAK_lemma = prove_thm
  ("SYM_OR_IMPLY_WEAK_lemma",
   `!p q (s:'a). p s ==> (q \/* p) s`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:532:4:SYM_OR_IMPLY_WEAK_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
       (((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (p :'a->bool)) (s :'a))))))))) [1]
proof
  !(q:'a->bool) (p:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) \/ (p:'a->bool) (s:'a) [2]
  proof
    let q p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(p:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) \/ (p:'a->bool) (s:'a) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def]),4;
|miz})));;

let IMPLY_WEAK_AND_lemma = prove_thm
  ("IMPLY_WEAK_AND_lemma",
   `!(p:'a->bool) q r.
        (!s. p s ==> q s)
      ==>
        (!s. (p /\* r) s ==> (q /\* r) s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:540:4:IMPLY_WEAK_AND_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((q :'a->bool) (s :'a))))))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool)
           (((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)) (s :'a)))
          (((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool)) (s :'a)))))))))))) [1]
proof
  !(r:'a->bool) (p:'a->bool) (q:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a))
      ==> (q:'a->bool) (s:'a) [2]
  proof
    let r p q be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
    assume !(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),5,4,3;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a))
      ==> (r:'a->bool) (s:'a) [6]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [7];
    assume (p:'a->bool) (s:'a) [8];
    assume !(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) [9];
    (q:'a->bool) (s:'a) ==> (r:'a->bool) (s:'a) [10]
    proof
      assume (q:'a->bool) (s:'a) [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),9,8,7,11;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RES_TAC),9,8,7,10;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool).
      (!(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a))
      ==> (!(s:'a).
               (p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)
               ==> (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def]),12;
|miz})));;

let IMPLY_WEAK_OR_lemma = prove_thm
  ("IMPLY_WEAK_OR_lemma",
   `!(p:'a->bool) q r.
        (!s. p s ==> q s)
      ==>
        (!s. (p \/* r) s ==> (q \/* r) s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:553:4:IMPLY_WEAK_OR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((==>) :bool->bool->bool)
        (((!) :('a->bool)->bool)
         (\(s :'a).
          ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((q :'a->bool) (s :'a))))))
       (((!) :('a->bool)->bool)
        (\(s :'a).
         ((((==>) :bool->bool->bool)
           (((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
             (r :'a->bool)) (s :'a)))
          (((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool)) (s :'a)))))))))))) [1]
proof
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a))
      ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [2]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
    assume !(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) [4];
    (q:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [5]
    proof
      assume (q:'a->bool) (s:'a) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RES_TAC),4,3,5;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a))
      ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [7]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [8];
    assume !(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),9,8;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool).
      (!(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a))
      ==> (!(s:'a).
               (p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)
               ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def]),10;
|miz})));;

let AND_AND_lemma = prove_thm
  ("AND_AND_lemma",
   `!p:'a->bool. p /\* p = p`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:566:4:AND_AND_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     (p :'a->bool))) (p :'a->bool)))) [1] by REWRITE_TAC [AND_def; ETA_AX];
|miz})));;

let CONJ_COMM_lemma = TAC_PROOF
  (([],
    `!p q (s:'a). (p s /\ q s) <=> (q s /\ p s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:571:4:CONJ_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((=) :bool->bool->bool)
        ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         ((q :'a->bool) (s :'a))))
       ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
        ((p :'a->bool) (s :'a)))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((q :'a->bool) (s :'a))))
         ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
          ((p :'a->bool) (s :'a)))))))))) [2]
  proof
    let q p be 'a->bool;
    let s be 'a;
  qed
    by STRIP_ASSUME_TAC
  (SPECL [parse_term "(p:'a->bool) s"; parse_term "(q:'a->bool) s"] CONJ_SYM);
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let AND_COMM_lemma = prove_thm
   ("AND_COMM_lemma",
   (`!(p:'a->bool) q. (p /\* q) = (q /\* p)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:577:4:AND_COMM_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       (q :'a->bool)))
     ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (p :'a->bool))))))) [1]
proof
  !(q:'a->bool) (p:'a->bool).
      (\(s:'a). (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) =
      (\(s:'a). (q:'a->bool) (s:'a) /\ (p:'a->bool) (s:'a)) [2]
  proof
    let q p be 'a->bool;
    ((((==>) :bool->bool->bool)
      (((!) :(('a->bool)->bool)->bool)
       (\(p :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(q :'a->bool).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((=) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
               ((q :'a->bool) (s :'a))))
             ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
              ((p :'a->bool) (s :'a)))))))))))
     ((((=) :('a->bool)->('a->bool)->bool)
       (\(s :'a).
        ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         ((q :'a->bool) (s :'a)))))
      (\(s :'a).
       ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
        ((p :'a->bool) (s :'a)))))) [3]
    proof
      assume (((!) :(('a->bool)->bool)->bool)
              (\(p :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(q :'a->bool).
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((=) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((p :'a->bool) (s :'a)))
                      ((q :'a->bool) (s :'a))))
                    ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
                     ((p :'a->bool) (s :'a)))))))))) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (STRIP_ASSUME_TAC
  (MK_ABS
     (SPECL [p; q]
        (ASSUME (parse_term "!p q (s:'a). p s /\\ q s <=> q s /\\ p s"))))),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC CONJ_COMM_lemma),3;
  !(p:'a->bool) (q:'a->bool).
      (\(s:'a). (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) =
      (\(s:'a). (q:'a->bool) (s:'a) /\ (p:'a->bool) (s:'a)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def]),5;
|miz})));;

let CONJ_ASSOC_lemma = TAC_PROOF
  (([],
    `!p q r (s:'a). ((p s /\ q s) /\ r s) <=> (p s /\ (q s /\ r s))`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:587:4:CONJ_ASSOC_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
             ((q :'a->bool) (s :'a)))) ((r :'a->bool) (s :'a))))
         ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
           ((r :'a->bool) (s :'a))))))))))))) [1] by REWRITE_TAC [GEN_ALL (SYM (SPEC_ALL CONJ_ASSOC))];
|miz})));;

let AND_ASSOC_lemma = prove_thm
   ("AND_ASSOC_lemma",
    `!(p:'a->bool) q r. (p /\* q) /\* r = p /\* (q /\* r)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:592:4:AND_ASSOC_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (r :'a->bool)))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
         (r :'a->bool)))))))))) [1]
proof
  let p q r be 'a->bool;
  ((((==>) :bool->bool->bool)
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(q :'a->bool).
        (((!) :(('a->bool)->bool)->bool)
         (\(r :'a->bool).
          (((!) :('a->bool)->bool)
           (\(s :'a).
            ((((=) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                 ((q :'a->bool) (s :'a)))) ((r :'a->bool) (s :'a))))
             ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
              ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
               ((r :'a->bool) (s :'a))))))))))))))
   ((((=) :('a->bool)->('a->bool)->bool)
     (\(s :'a).
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         ((q :'a->bool) (s :'a)))) ((r :'a->bool) (s :'a)))))
    (\(s :'a).
     ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
      ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
       ((r :'a->bool) (s :'a))))))) [2]
  proof
    assume (((!) :(('a->bool)->bool)->bool)
            (\(p :'a->bool).
             (((!) :(('a->bool)->bool)->bool)
              (\(q :'a->bool).
               (((!) :(('a->bool)->bool)->bool)
                (\(r :'a->bool).
                 (((!) :('a->bool)->bool)
                  (\(s :'a).
                   ((((=) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((p :'a->bool) (s :'a)))
                        ((q :'a->bool) (s :'a))))
                      ((r :'a->bool) (s :'a))))
                    ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
                     ((((/\) :bool->bool->bool)
                       ((q :'a->bool) (s :'a)))
                      ((r :'a->bool) (s :'a))))))))))))) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (STRIP_ASSUME_TAC
  (MK_ABS
     (SPECL [p; q; r]
        (ASSUME
           (parse_term
              "!p q  r (s:'a).\n                 ((p s /\\ q s) /\\ r s) <=> (p s /\\ (q s /\\ r s))"))))),3;
  (\(s:'a).
       ((p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) /\
       (r:'a->bool) (s:'a)) =
  (\(s:'a).
       (p:'a->bool) (s:'a) /\
       (q:'a->bool) (s:'a) /\
       (r:'a->bool) (s:'a)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC CONJ_ASSOC_lemma),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def]),4;
|miz})));;

let NOT_True_lemma = prove_thm
   ("NOT_True_lemma",
    `Not (True:'a->bool) = False`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:603:4:NOT_True_lemma:0", {miz|(Not:('a->bool)->'a->bool) (True:'a->bool) = (False:'a->bool) [1] by REWRITE_TAC [NOT_def1; TRUE_def; FALSE_def; ETA_AX];
|miz})));;

let NOT_False_lemma = prove_thm
   ("NOT_False_lemma",
    `Not (False:'a->bool) = True`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:608:4:NOT_False_lemma:0", {miz|(Not:('a->bool)->'a->bool) (False:'a->bool) = (True:'a->bool) [1] by REWRITE_TAC [NOT_def1; TRUE_def; FALSE_def; ETA_AX];
|miz})));;

let AND_True_lemma = prove_thm
   ("AND_True_lemma",
    `!p:'a->bool. p /\* True = p`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:613:4:AND_True_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     (True :'a->bool))) (p :'a->bool)))) [1] by REWRITE_TAC [AND_def; TRUE_def; ETA_AX];
|miz})));;

let OR_True_lemma = prove_thm
   ("OR_True_lemma",
    `!p:'a->bool. p \/* True = True`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:618:4:OR_True_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     (True :'a->bool))) (True :'a->bool)))) [1] by REWRITE_TAC [OR_def; TRUE_def; ETA_AX];
|miz})));;

let AND_False_lemma = prove_thm
   ("AND_False_lemma",
    `!p:'a->bool. p /\* False = False`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:623:4:AND_False_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     (False :'a->bool))) (False :'a->bool)))) [1] by REWRITE_TAC [AND_def; FALSE_def; ETA_AX];
|miz})));;

let OR_False_lemma = prove_thm
   ("OR_False_lemma",
    `!p:'a->bool. p \/* False = p`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:628:4:OR_False_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     (False :'a->bool))) (p :'a->bool)))) [1] by REWRITE_TAC [OR_def; FALSE_def; ETA_AX];
|miz})));;

let P_OR_NOT_P_lemma = prove_thm
   ("P_OR_NOT_P_lemma",
    `!p:'a->bool. p \/* (Not p) = True`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:633:4:P_OR_NOT_P_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     ((Not :('a->bool)->'a->bool) (p :'a->bool)))) (True :'a->bool)))) [1]
proof
  !(p:'a->bool).
      (\(s:'a). (p:'a->bool) (s:'a) \/ ~(p:'a->bool) (s:'a)) =
      (\(s:'a). (T:bool)) [2]
    by REWRITE_TAC [EXCLUDED_MIDDLE; OR_CLAUSES; NOT_CLAUSES; ETA_AX];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_def; NOT_def1; TRUE_def]),2;
|miz})));;

let P_AND_NOT_P_lemma = prove_thm
   ("P_AND_NOT_P_lemma",
    `!p:'a->bool. p /\* (Not p) = False`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:640:4:P_AND_NOT_P_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     ((Not :('a->bool)->'a->bool) (p :'a->bool)))) (False :'a->bool)))) [1]
proof
  !(p:'a->bool).
      (\(s:'a). (p:'a->bool) (s:'a) /\ ~(p:'a->bool) (s:'a)) =
      (\(s:'a). (F:bool)) [2]
    by REWRITE_TAC [NOT_AND; AND_CLAUSES; NOT_CLAUSES; ETA_AX];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; NOT_def1; FALSE_def]),2;
|miz})));;

let CONJ_COMPL_DISJ_lemma1 = TAC_PROOF
  (([],
    `!p q. p /\ ~q \/ p /\ q ==> p`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:647:4:CONJ_COMPL_DISJ_lemma1:0", {miz|!(p:bool) (q:bool).
    (p:bool) /\ ~(q:bool) \/ (p:bool) /\ (q:bool) ==> (p:bool) [1] by REPEAT STRIP_TAC;
|miz})));;

let CONJ_COMPL_DISJ_lemma2 = TAC_PROOF
  (([],
    `!p q. p ==> p /\ ~q \/ p /\ q`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:652:4:CONJ_COMPL_DISJ_lemma2:0", {miz|!(p:bool) (q:bool).
    (p:bool) ==> (p:bool) /\ ~(q:bool) \/ (p:bool) /\ (q:bool) [1]
proof
  let p q be bool;
  assume (p:bool) [2];
  (q:bool) \/ ~(q:bool) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EXCLUDED_MIDDLE]),2;
  ~(q:bool) \/ (q:bool) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (PURE_ONCE_REWRITE_TAC [DISJ_SYM]),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),2,4;
|miz})));;

let CONJ_COMPL_DISJ_lemma = TAC_PROOF
  (([],
    `!p q. p /\ ~q \/ p /\ q <=> p`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:660:4:CONJ_COMPL_DISJ_lemma:0", {miz|(((!) :(bool->bool)->bool)
 (\(p :bool).
  (((!) :(bool->bool)->bool)
   (\(q :bool).
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool) (p :bool))
         (((~) :bool->bool) (q :bool))))
       ((((/\) :bool->bool->bool) (p :bool)) (q :bool)))) (p :bool)))))) [1] by REWRITE_TAC
  [IMP_ANTISYM_RULE (SPEC_ALL CONJ_COMPL_DISJ_lemma1)
     (SPEC_ALL CONJ_COMPL_DISJ_lemma2)];
|miz})));;

let AND_COMPL_OR_lemma = prove_thm
   ("AND_COMPL_OR_lemma",
    `!(p:'a->bool) q. ((p /\* (Not q)) \/* (p /\* q)) = p`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:667:4:AND_COMPL_OR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((Not :('a->bool)->'a->bool) (q :'a->bool))))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (q :'a->bool)))) (p :'a->bool)))))) [1]
proof
  !(p:'a->bool) (q:'a->bool).
      (\(s:'a).
           (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a) \/
           (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a)) =
      (p:'a->bool) [2] by REWRITE_TAC [CONJ_COMPL_DISJ_lemma; ETA_AX];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; AND_def; OR_def]),2;
|miz})));;

let DISJ_NOT_CONJ_lemma1 = TAC_PROOF
  (([],
    `!p q. (p \/ q) /\ ~q ==> p /\ ~q`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:674:4:DISJ_NOT_CONJ_lemma1:0", {miz|!(p:bool) (q:bool).
    ((p:bool) \/ (q:bool)) /\ ~(q:bool) ==> (p:bool) /\ ~(q:bool) [1]
proof
  !(q:bool) (p:bool). ~(q:bool) ==> (p:bool) ==> (p:bool) [2]
  proof
    let q p be bool;
    assume ~(q:bool) [3];
    assume (p:bool) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(q:bool) (p:bool). (q:bool) ==> ~(q:bool) ==> (p:bool) ==> (F:bool) [5]
  proof
    let q p be bool;
    assume (q:bool) [6];
    assume ~(q:bool) [7];
    assume (p:bool) [8];
    (F:bool) [9] by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),8,7,6;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,9;
  !(q:bool) (p:bool). ~(q:bool) ==> (q:bool) ==> (p:bool) [10]
  proof
    let q p be bool;
    assume ~(q:bool) [11];
    assume (q:bool) [12];
    (p:bool) [13] by MIZ3_HOL_CONTEXT [""; ""] (RES_TAC),12,11;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),12,11,13;
  !(q:bool). ~(q:bool) ==> (q:bool) ==> (F:bool) [14]
  proof
    let q be bool;
    assume ~(q:bool) [15];
    assume (q:bool) [16];
    (F:bool) [17] by MIZ3_HOL_CONTEXT [""; ""] (RES_TAC),16,15;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),16,15,17;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,5,10,14;
|miz})));;

let DISJ_NOT_CONJ_lemma2 = TAC_PROOF
  (([],
    `!p q. p /\ ~q ==> (p \/ q) /\ ~q`),
    (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:679:4:DISJ_NOT_CONJ_lemma2:0", {miz|!(p:bool) (q:bool).
    (p:bool) /\ ~(q:bool) ==> ((p:bool) \/ (q:bool)) /\ ~(q:bool) [1]
proof
  !(p:bool) (q:bool). ~(q:bool) ==> (p:bool) ==> (p:bool) \/ (q:bool) [2]
  proof
    let p q be bool;
    assume ~(q:bool) [3];
    assume (p:bool) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(q:bool) (p:bool). (q:bool) ==> ~(q:bool) ==> (p:bool) ==> (F:bool) [5]
  proof
    let q p be bool;
    assume (q:bool) [6];
    assume ~(q:bool) [7];
    assume (p:bool) [8];
    (F:bool) [9] by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),8,7,6;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,9;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
|miz})));;

let DISJ_NOT_CONJ_lemma = TAC_PROOF
  (([], `!p q. (p \/ q) /\ ~q <=> p /\ ~q`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:684:4:DISJ_NOT_CONJ_lemma:0", {miz|(((!) :(bool->bool)->bool)
 (\(p :bool).
  (((!) :(bool->bool)->bool)
   (\(q :bool).
    ((((=) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((\/) :bool->bool->bool) (p :bool)) (q :bool)))
       (((~) :bool->bool) (q :bool))))
     ((((/\) :bool->bool->bool) (p :bool))
      (((~) :bool->bool) (q :bool)))))))) [1] by REWRITE_TAC
  [IMP_ANTISYM_RULE (SPEC_ALL DISJ_NOT_CONJ_lemma1)
     (SPEC_ALL DISJ_NOT_CONJ_lemma2)];
|miz})));;

let OR_NOT_AND_lemma = prove_thm
  ("OR_NOT_AND_lemma",
   `!(p:'a->bool) q. ((p \/* q) /\* (Not q)) = p /\* (Not q)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:690:4:OR_NOT_AND_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool))) ((Not :('a->bool)->'a->bool) (q :'a->bool))))
     ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))))) [1]
proof
  let p q be 'a->bool;
  (\(s:'a).
       ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
       ~(q:'a->bool) (s:'a)) =
  (\(s:'a). (p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)) [2]
    by REWRITE_TAC [DISJ_NOT_CONJ_lemma];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; AND_def; OR_def]),2;
|miz})));;

let P_CONJ_Q_DISJ_Q_lemma1 = TAC_PROOF
  (([], `!(p:'a->bool) q s. (p s /\ q s) \/ q s ==> q s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:698:4:P_CONJ_Q_DISJ_Q_lemma1:0", {miz|!(p:'a->bool) (q:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) [1] by REPEAT STRIP_TAC;
|miz})));;

let P_CONJ_Q_DISJ_Q_lemma2 = TAC_PROOF
  (([], `!(p:'a->bool) q s. q s ==> (p s /\ q s) \/ q s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:702:4:P_CONJ_Q_DISJ_Q_lemma2:0", {miz|!(p:'a->bool) (q:'a->bool) (s:'a).
    (q:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (q:'a->bool) (s:'a) [1]
proof
  let p q be 'a->bool;
  let s be 'a;
  assume (q:'a->bool) (s:'a) [2];
qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),2;
|miz})));;

let P_CONJ_Q_DISJ_Q_lemma = TAC_PROOF
  (([], `!(p:'a->bool) q s. (p s /\ q s) \/ q s <=> q s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:706:4:P_CONJ_Q_DISJ_Q_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((q :'a->bool) (s :'a)))) ((q :'a->bool) (s :'a))))
       ((q :'a->bool) (s :'a))))))))) [1] by ASM_REWRITE_TAC
  [IMP_ANTISYM_RULE (SPEC_ALL P_CONJ_Q_DISJ_Q_lemma1)
     (SPEC_ALL P_CONJ_Q_DISJ_Q_lemma2)];
|miz})));;

let P_AND_Q_OR_Q_lemma = prove_thm
  ("P_AND_Q_OR_Q_lemma",
   `!(p:'a->bool) q. (p /\* q) \/* q = q`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:712:4:P_AND_Q_OR_Q_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((((\/*) :('a->bool)->('a->bool)->'a->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool))) (q :'a->bool))) (q :'a->bool)))))) [1]
proof
  let p q be 'a->bool;
  (\(s:'a).
       (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
       (q:'a->bool) (s:'a)) =
  (q:'a->bool) [2]
    by REWRITE_TAC [GEN_ALL (MK_ABS (SPECL [p; q] P_CONJ_Q_DISJ_Q_lemma)); ETA_AX];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),2;
|miz})));;

let P_DISJ_Q_CONJ_Q_lemma1 = TAC_PROOF
  (([], `!(p:'a->bool) q s. (p s \/ q s) /\ q s ==> q s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:720:4:P_DISJ_Q_CONJ_Q_lemma1:0", {miz|!(p:'a->bool) (q:'a->bool) (s:'a).
    ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\ (q:'a->bool) (s:'a)
    ==> (q:'a->bool) (s:'a) [1] by REPEAT STRIP_TAC;
|miz})));;

let P_DISJ_Q_CONJ_Q_lemma2 = TAC_PROOF
  (([], `!(p:'a->bool) q s. q s ==> (p s \/ q s) /\ q s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:724:4:P_DISJ_Q_CONJ_Q_lemma2:0", {miz|!(p:'a->bool) (q:'a->bool) (s:'a).
    (q:'a->bool) (s:'a)
    ==> ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
        (q:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (q:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [2]
  proof
    let p q be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(q:'a->bool) (s:'a). (q:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a) [4]
  proof
    let q be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,4;
|miz})));;

let P_DISJ_Q_CONJ_Q_lemma = TAC_PROOF
  (([], `!(p:'a->bool) q s. (p s \/ q s) /\ q s <=> q s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:728:4:P_DISJ_Q_CONJ_Q_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((=) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((q :'a->bool) (s :'a)))) ((q :'a->bool) (s :'a))))
       ((q :'a->bool) (s :'a))))))))) [1] by ASM_REWRITE_TAC
  [IMP_ANTISYM_RULE (SPEC_ALL P_DISJ_Q_CONJ_Q_lemma1)
     (SPEC_ALL P_DISJ_Q_CONJ_Q_lemma2)];
|miz})));;

let P_OR_Q_AND_Q_lemma = prove_thm
  ("P_OR_Q_AND_Q_lemma",
   `!(p:'a->bool) q. (p \/* q) /\* q = q`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:734:4:P_OR_Q_AND_Q_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool))) (q :'a->bool))) (q :'a->bool)))))) [1]
proof
  let p q be 'a->bool;
  (\(s:'a).
       ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
       (q:'a->bool) (s:'a)) =
  (q:'a->bool) [2]
    by REWRITE_TAC [GEN_ALL (MK_ABS (SPECL [p; q] P_DISJ_Q_CONJ_Q_lemma)); ETA_AX];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),2;
|miz})));;

let NOT_OR_AND_NOT_lemma = prove_thm
  ("NOT_OR_AND_NOT_lemma",
   `!(p:'a->bool) q. Not (p \/* q) = (Not p) /\* (Not q)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:742:4:NOT_OR_AND_NOT_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((Not :('a->bool)->'a->bool)
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (q :'a->bool))))
     ((((/\*) :('a->bool)->('a->bool)->'a->bool)
       ((Not :('a->bool)->'a->bool) (p :'a->bool)))
      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))))) [1]
proof
  let p q be 'a->bool;
  (\(s:'a). ~((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))) =
  (\(s:'a). ~(p:'a->bool) (s:'a) /\ ~(q:'a->bool) (s:'a)) [2]
    by REWRITE_TAC [NOT_CLAUSES; DE_MORGAN_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; AND_def; OR_def]),2;
|miz})));;

let NOT_AND_OR_NOT_lemma = prove_thm
  ("NOT_AND_OR_NOT_lemma",
   `!(p:'a->bool) q. Not (p /\* q) = (Not p) \/* (Not q)`,
      (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:751:4:NOT_AND_OR_NOT_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((Not :('a->bool)->'a->bool)
       ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (q :'a->bool))))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
       ((Not :('a->bool)->'a->bool) (p :'a->bool)))
      ((Not :('a->bool)->'a->bool) (q :'a->bool)))))))) [1]
proof
  let p q be 'a->bool;
  (\(s:'a). ~((p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a))) =
  (\(s:'a). ~(p:'a->bool) (s:'a) \/ ~(q:'a->bool) (s:'a)) [2]
    by REWRITE_TAC [NOT_CLAUSES; DE_MORGAN_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; AND_def; OR_def]),2;
|miz})));;

let NOT_IMPLY_OR_lemma = prove_thm
  ("NOT_IMPLY_OR_lemma",
   `!(p:'a->bool) q.
        (!s. (Not p)s ==> q s)
      = (!s. (p \/* q)s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:760:4:NOT_IMPLY_OR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))
         ((q :'a->bool) (s :'a))))))
     (((!) :('a->bool)->bool)
      (\(s :'a).
       (((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool)) (s :'a))))))))) [1]
proof
  let p q be 'a->bool;
  (!(s:'a). ~(p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a)) =
  (!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) [2]
    by REWRITE_TAC [IMP_DISJ_THM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; OR_def]),2;
|miz})));;

let IMPLY_OR_lemma = prove_thm
  ("IMPLY_OR_lemma",
   `!(p:'a->bool) q. (!s. p s ==> q s) = (!s. ((Not p) \/* q)s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:770:4:IMPLY_OR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         ((q :'a->bool) (s :'a))))))
     (((!) :('a->bool)->bool)
      (\(s :'a).
       (((((\/*) :('a->bool)->('a->bool)->'a->bool)
          ((Not :('a->bool)->'a->bool) (p :'a->bool))) (q :'a->bool))
        (s :'a))))))))) [1]
proof
  let p q be 'a->bool;
  (!(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a)) =
  (!(s:'a). ~(p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) [2]
    by REWRITE_TAC [IMP_DISJ_THM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; OR_def]),2;
|miz})));;

let OR_IMPLY_lemma = prove_thm
  ("OR_IMPLY_lemma",
   `!(p:'a->bool) q. (!s. (p \/* q)s) = (!s. (Not p)s ==> q s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:778:4:OR_IMPLY_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool)) (s :'a)))))
     (((!) :('a->bool)->bool)
      (\(s :'a).
       ((((==>) :bool->bool->bool)
         (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))
        ((q :'a->bool) (s :'a)))))))))) [1]
proof
  let p q be 'a->bool;
  (!(s:'a). (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) =
  (!(s:'a). ~(p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a)) [2]
    by REWRITE_TAC [IMP_DISJ_THM; NOT_CLAUSES];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; OR_def]),2;
|miz})));;

let NOT_OR_IMPLY_lemma = prove_thm
  ("NOT_OR_IMPLY_lemma",
   `!(p:'a->bool) q. (!s. ((Not p) \/* q)s) = (!s. p s ==> q s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:786:4:NOT_OR_IMPLY_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((((\/*) :('a->bool)->('a->bool)->'a->bool)
           ((Not :('a->bool)->'a->bool) (p :'a->bool))) (q :'a->bool))
         (s :'a)))))
     (((!) :('a->bool)->bool)
      (\(s :'a).
       ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
        ((q :'a->bool) (s :'a)))))))))) [1]
proof
  let p q be 'a->bool;
  (!(s:'a). ~(p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) =
  (!(s:'a). (p:'a->bool) (s:'a) ==> (q:'a->bool) (s:'a)) [2]
    by REWRITE_TAC [IMP_DISJ_THM; NOT_CLAUSES];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; OR_def]),2;
|miz})));;

let DISJ_CONJ_lemma1 = TAC_PROOF
  (([],
    `!p q r (s:'a).
         (p s \/ q s /\ r s)
       ==>
         ((p s \/ q s) /\ (p s \/ r s))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:794:4:DISJ_CONJ_lemma1:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)
    ==> ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
        ((p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) [1]
proof
  !(p:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [2]
  proof
    let p q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(p:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [4]
  proof
    let p r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  !(r:'a->bool) (p:'a->bool) (q:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [6]
  proof
    let r p q be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [7];
    assume (q:'a->bool) (s:'a) [8];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),8,7;
  !(q:'a->bool) (p:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [9]
  proof
    let q p r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [10];
    assume (q:'a->bool) (s:'a) [11];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),11,10;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,4,6,9;
|miz})));;

let DISJ_CONJ_lemma2 = TAC_PROOF
  (([], `!(p:'a->bool) q r s.
             ((p s \/ q s) /\ (p s \/ r s)) ==> (p s \/ q s /\ r s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:804:4:DISJ_CONJ_lemma2:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
    ((p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))
    ==> (p:'a->bool) (s:'a) \/
        (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [1]
proof
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [2]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [4]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [5];
    assume (p:'a->bool) (s:'a) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,5;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [7]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [8];
    assume (q:'a->bool) (s:'a) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),9,8;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/
          (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [10]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [11];
    assume (q:'a->bool) (s:'a) [12];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),12,11;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,4,7,10;
|miz})));;

let DISJ_CONJ_lemma = TAC_PROOF
  (([], `!(p:'a->bool) q r s.
            (p s \/ q s /\ r s) <=> ((p s \/ q s) /\ (p s \/ r s))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:811:4:DISJ_CONJ_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((((/\) :bool->bool->bool) ((q :'a->bool) (s :'a)))
            ((r :'a->bool) (s :'a)))))
         ((((/\) :bool->bool->bool)
           ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
            ((q :'a->bool) (s :'a))))
          ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((r :'a->bool) (s :'a))))))))))))) [1] by REWRITE_TAC
  [IMP_ANTISYM_RULE (SPEC_ALL DISJ_CONJ_lemma1) (SPEC_ALL DISJ_CONJ_lemma2)];
|miz})));;

let OR_AND_DISTR_lemma = prove_thm
  ("OR_AND_DISTR_lemma",
   `!(p:'a->bool) q r. p \/* (q /\* r) = (p \/* q) /\* (p \/* r)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:818:4:OR_AND_DISTR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))))
       ((((/\*) :('a->bool)->('a->bool)->'a->bool)
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool)))
        ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (r :'a->bool)))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        ((((=) :('a->bool)->('a->bool)->bool)
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))))
         ((((/\*) :('a->bool)->('a->bool)->'a->bool)
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (q :'a->bool)))
          ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (r :'a->bool)))))))))) [2]
  proof
    let q p r be 'a->bool;
    (\(s:'a).
     (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)) =
    (\(s:'a).
     ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) /\
     ((p:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))) [3]
      by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] DISJ_CONJ_lemma));
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let CONJ_DISJ_lemma1 = TAC_PROOF
  (([], `!(p:'a->bool) q r s.
            (p s /\ (q s \/ r s)) ==> (p s /\ q s \/ p s /\ r s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:826:4:CONJ_DISJ_lemma1:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))
    ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
        (p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [1]
proof
  !(q:'a->bool) (p:'a->bool) (r:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
          (p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [2]
  proof
    let q p r be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(q:'a->bool) (p:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
          (p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a) [5]
  proof
    let q p r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [6];
    assume (p:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
|miz})));;

let CONJ_DISJ_lemma2 = TAC_PROOF
  (([], `!(p:'a->bool) q r s.
            (p s /\ q s \/ p s /\ r s) ==> (p s /\ (q s \/ r s))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:832:4:CONJ_DISJ_lemma2:0", {miz|!(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
    (p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\
        ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a)) [1]
proof
  !(q:'a->bool) (p:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [2]
  proof
    let q p be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [3];
    assume (p:'a->bool) (s:'a) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (q:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [5]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (q:'a->bool) (s:'a) [6];
    assume (p:'a->bool) (s:'a) [7];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),7,6;
  !(r:'a->bool) (p:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) [8]
  proof
    let r p be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [9];
    assume (p:'a->bool) (s:'a) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,9;
  !(p:'a->bool) (q:'a->bool) (r:'a->bool) (s:'a).
      (r:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a) [11]
  proof
    let p q r be 'a->bool;
    let s be 'a;
    assume (r:'a->bool) (s:'a) [12];
    assume (p:'a->bool) (s:'a) [13];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),13,12;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,5,8,11;
|miz})));;

let CONJ_DISJ_lemma = TAC_PROOF
  (([], `!(p:'a->bool) q r s.
            (p s /\ (q s \/ r s)) <=> (p s /\ q s \/ p s /\ r s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:839:4:CONJ_DISJ_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((((\/) :bool->bool->bool) ((q :'a->bool) (s :'a)))
            ((r :'a->bool) (s :'a)))))
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
            ((q :'a->bool) (s :'a))))
          ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
           ((r :'a->bool) (s :'a))))))))))))) [1] by REWRITE_TAC
  [IMP_ANTISYM_RULE (SPEC_ALL CONJ_DISJ_lemma1) (SPEC_ALL CONJ_DISJ_lemma2)];
|miz})));;

let AND_OR_DISTR_lemma = prove_thm
  ("AND_OR_DISTR_lemma",
   `!(p:'a->bool) q r. p /\* (q \/* r) = (p /\* q) \/* (p /\* r)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:846:4:AND_OR_DISTR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(r :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
          (r :'a->bool))))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool)
         ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool)))
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (r :'a->bool)))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      (((!) :(('a->bool)->bool)->bool)
       (\(r :'a->bool).
        ((((=) :('a->bool)->('a->bool)->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
            (r :'a->bool))))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool)
           ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
            (q :'a->bool)))
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (r :'a->bool)))))))))) [2]
  proof
    let q p r be 'a->bool;
    (\(s:'a).
     (p:'a->bool) (s:'a) /\
     ((q:'a->bool) (s:'a) \/ (r:'a->bool) (s:'a))) =
    (\(s:'a).
     (p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a) \/
     (p:'a->bool) (s:'a) /\ (r:'a->bool) (s:'a)) [3]
      by STRIP_ASSUME_TAC (MK_ABS (SPECL [p; q; r] CONJ_DISJ_lemma));
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let NOT_IMPLIES_False_lemma = prove_thm
  ("NOT_IMPLIES_False_lemma",
   `!(p:'a->bool). (!s. (Not p)s) ==> (!s. p s = False s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:854:4:NOT_IMPLIES_False_lemma:0", {miz|!(p:'a->bool).
    (!(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a))
    ==> (!(s:'a). (p:'a->bool) (s:'a) = (False:'a->bool) (s:'a)) [1] by REWRITE_TAC [FALSE_def; NOT_def1];
|miz})));;

let NOT_P_IMPLIES_P_EQ_False_lemma = prove_thm
  ("NOT_P_IMPLIES_P_EQ_False_lemma",
   `!(p:'a->bool). (!s. (Not p)s) ==> (p = False)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:861:4:NOT_P_IMPLIES_P_EQ_False_lemma:0", {miz|!(p:'a->bool).
    (!(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a))
    ==> ((p:'a->bool) = (False:'a->bool)) [1]
proof
  let p be 'a->bool;
  assume !(s:'a). (Not:('a->bool)->'a->bool) (p:'a->bool) (s:'a) [2];
  ((\(s:'a). (p:'a->bool) (s:'a)) = (\(s:'a). (False:'a->bool) (s:'a)))
  ==> ((p:'a->bool) = (False:'a->bool)) [3]
  proof
    assume (\(s:'a). (p:'a->bool) (s:'a)) =
           (\(s:'a). (False:'a->bool) (s:'a)) [4];
    ((\(s:'a). (p:'a->bool) (s:'a)) =
     (\(s:'a). (False:'a->bool) (s:'a)))
    ==> ((p:'a->bool) = (False:'a->bool)) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ETA_AX]),2;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "(\\s:'a. p s) = (\\s. False s)")),2,4,5;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (MK_ABS (UNDISCH_ALL (SPEC_ALL NOT_IMPLIES_False_lemma)))),2,3;
|miz})));;

let NOT_AND_IMPLIES_lemma = prove_thm
  ("NOT_AND_IMPLIES_lemma",
   `!(p:'a->bool) q. (!s. (Not (p /\* q))s) <=> (!s. p s ==> Not q s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:869:4:NOT_AND_IMPLIES_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (s :'a)))))
     (((!) :('a->bool)->bool)
      (\(s :'a).
       ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
        (((Not :('a->bool)->'a->bool) (q :'a->bool)) (s :'a)))))))))) [1]
proof
  !(p:'a->bool) (q:'a->bool).
      (!(s:'a). ~((p:'a->bool) (s:'a) /\ (q:'a->bool) (s:'a))) =
      (!(s:'a). (p:'a->bool) (s:'a) ==> ~(q:'a->bool) (s:'a)) [2]
    by REWRITE_TAC [DE_MORGAN_THM; NOT_CLAUSES; IMP_DISJ_THM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_def1; AND_def]),2;
|miz})));;

let NOT_AND_IMPLIES_lemma1 = prove_thm
  ("NOT_AND_IMPLIES_lemma1",
   `!(p:'a->bool) q. (!s. (Not (p /\* q))s) ==> (!s. p s ==> Not q s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:876:4:NOT_AND_IMPLIES_lemma1:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (s :'a)))))
     (((!) :('a->bool)->bool)
      (\(s :'a).
       ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
        (((Not :('a->bool)->'a->bool) (q :'a->bool)) (s :'a)))))))))) [1] by REWRITE_TAC [NOT_AND_IMPLIES_lemma];
|miz})));;

let NOT_AND_IMPLIES_lemma2 = prove_thm
  ("NOT_AND_IMPLIES_lemma2",
   `!(p:'a->bool) q. (!s. (Not (p /\* q))s) ==> (!s. q s ==> Not p s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:881:4:NOT_AND_IMPLIES_lemma2:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool)
       (\(s :'a).
        (((Not :('a->bool)->'a->bool)
          ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool))) (s :'a)))))
     (((!) :('a->bool)->bool)
      (\(s :'a).
       ((((==>) :bool->bool->bool) ((q :'a->bool) (s :'a)))
        (((Not :('a->bool)->'a->bool) (p :'a->bool)) (s :'a)))))))))) [1]
proof
  !(s:'a) (p:'a->bool) (q:'a->bool).
      (p:'a->bool) (s:'a)
      ==> (q:'a->bool) (s:'a)
      ==> (!(s:'a). (p:'a->bool) (s:'a) ==> ~(q:'a->bool) (s:'a))
      ==> (F:bool) [2]
  proof
    let s be 'a;
    let p q be 'a->bool;
    assume (p:'a->bool) (s:'a) [3];
    assume (q:'a->bool) (s:'a) [4];
    assume !(s:'a). (p:'a->bool) (s:'a) ==> ~(q:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (RES_TAC),5,4,3;
  !(p:'a->bool) (q:'a->bool).
      (!(s:'a). (p:'a->bool) (s:'a) ==> ~(q:'a->bool) (s:'a))
      ==> (!(s:'a). (q:'a->bool) (s:'a) ==> ~(p:'a->bool) (s:'a)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_AND_IMPLIES_lemma; NOT_def1]),6;
|miz})));;

let CONJ_DISJ_IMPLY_lemma1 = TAC_PROOF
   (([], `!(p:'a->bool) q s. p s /\ (p s \/ q s) ==> p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:889:4:CONJ_DISJ_IMPLY_lemma1:0", {miz|!(p:'a->bool) (q:'a->bool) (s:'a).
    (p:'a->bool) (s:'a) /\ ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))
    ==> (p:'a->bool) (s:'a) [1] by REPEAT STRIP_TAC;
|miz})));;

let CONJ_DISJ_IMPLY_lemma2 = TAC_PROOF
   (([], `!(p:'a->bool) q s. p s ==> p s /\ (p s \/ q s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:893:4:CONJ_DISJ_IMPLY_lemma2:0", {miz|!(p:'a->bool) (q:'a->bool) (s:'a).
    (p:'a->bool) (s:'a)
    ==> (p:'a->bool) (s:'a) /\
        ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a)) [1]
proof
  !(p:'a->bool) (s:'a). (p:'a->bool) (s:'a) ==> (p:'a->bool) (s:'a) [2]
  proof
    let p be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  !(p:'a->bool) (q:'a->bool) (s:'a).
      (p:'a->bool) (s:'a)
      ==> (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [4]
  proof
    let p q be 'a->bool;
    let s be 'a;
    assume (p:'a->bool) (s:'a) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,4;
|miz})));;

let CONJ_DISJ_IMPLY_lemma = TAC_PROOF
  (([], `!(p:'a->bool) q s. p s /\ (p s \/ q s) <=> p s`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:898:4:CONJ_DISJ_IMPLY_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((=) :bool->bool->bool)
        ((((/\) :bool->bool->bool) ((p :'a->bool) (s :'a)))
         ((((\/) :bool->bool->bool) ((p :'a->bool) (s :'a)))
          ((q :'a->bool) (s :'a))))) ((p :'a->bool) (s :'a))))))))) [1] by REWRITE_TAC
  [IMP_ANTISYM_RULE (SPEC_ALL CONJ_DISJ_IMPLY_lemma1)
     (SPEC_ALL CONJ_DISJ_IMPLY_lemma2)];
|miz})));;

let CONJ_DISJ_ABS_IMPLY_lemma = TAC_PROOF
  (([], `!(p:'a->bool) q.  (\s. p s /\ (p s \/ q s)) = p`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:904:4:CONJ_DISJ_ABS_IMPLY_lemma:0", {miz|!(p:'a->bool) (q:'a->bool).
    (\(s:'a).
         (p:'a->bool) (s:'a) /\
         ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))) =
    (p:'a->bool) [1]
proof
  !(q:'a->bool) (p:'a->bool).
      (\(s:'a).
           (p:'a->bool) (s:'a) /\
           ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))) =
      (p:'a->bool) [2]
  proof
    let q p be 'a->bool;
  qed by REWRITE_TAC [CONJ_DISJ_IMPLY_lemma; ETA_AX];
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let AND_OR_EQ_lemma = prove_thm
  ("AND_OR_EQ_lemma",
   `!(p:'a->bool) q. p /\* (p \/* q) = p`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:909:4:AND_OR_EQ_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
        (q :'a->bool)))) (p :'a->bool)))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(p :'a->bool).
      ((((=) :('a->bool)->('a->bool)->bool)
        ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
          (q :'a->bool)))) (p :'a->bool)))))) [2]
  proof
    let q p be 'a->bool;
    (\(s:'a).
     (p:'a->bool) (s:'a) /\
     ((p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a))) =
    (p:'a->bool) [3] by REWRITE_TAC [CONJ_DISJ_ABS_IMPLY_lemma];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_def; OR_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let AND_OR_EQ_AND_COMM_OR_lemma = prove_thm
  ("AND_OR_EQ_AND_COMM_OR_lemma",
   `!(p:'a->bool) q. p /\* (q \/* p) = p /\* (p \/* q)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:917:4:AND_OR_EQ_AND_COMM_OR_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((=) :('a->bool)->('a->bool)->bool)
      ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
        (p :'a->bool))))
     ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
      ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
       (q :'a->bool)))))))) [1]
proof
  let p q be 'a->bool;
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
      (q :'a->bool)))) (p :'a->bool)) [2]
    by REWRITE_TAC [AND_OR_EQ_lemma];
  ((((=) :('a->bool)->('a->bool)->bool)
    ((((/\*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool) (q :'a->bool))
      (p :'a->bool)))) (p :'a->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [OR_COMM_lemma]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_OR_EQ_lemma]),3;
|miz})));;

let IMPLY_WEAK_lemma = prove_thm
  ("IMPLY_WEAK_lemma",
   `!(p:'a->bool) q. (!s. p s) ==> (!s. (p \/* q) s)`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:925:4:IMPLY_WEAK_lemma:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    ((((==>) :bool->bool->bool)
      (((!) :('a->bool)->bool) (\(s :'a). ((p :'a->bool) (s :'a)))))
     (((!) :('a->bool)->bool)
      (\(s :'a).
       (((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool)) (s :'a))))))))) [1]
proof
  (((!) :(('a->bool)->bool)->bool)
   (\(p :'a->bool).
    (((!) :(('a->bool)->bool)->bool)
     (\(q :'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((==>) :bool->bool->bool)
          (((!) :('a->bool)->bool) (\(s :'a). ((p :'a->bool) (s :'a)))))
         (((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
           (q :'a->bool)) (s :'a))))))))) [2]
  proof
    let p q be 'a->bool;
    let s be 'a;
    assume !(s:'a). (p:'a->bool) (s:'a) [3];
    (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [OR_def]),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

let IMPLY_WEAK_lemma_b = prove_thm
  ("IMPLY_WEAK_lemma_b",
   `!(p:'a->bool) q s. p s ==> (p \/* q) s`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:933:4:IMPLY_WEAK_lemma_b:0", {miz|(((!) :(('a->bool)->bool)->bool)
 (\(p :'a->bool).
  (((!) :(('a->bool)->bool)->bool)
   (\(q :'a->bool).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((==>) :bool->bool->bool) ((p :'a->bool) (s :'a)))
       (((((\/*) :('a->bool)->('a->bool)->'a->bool) (p :'a->bool))
         (q :'a->bool)) (s :'a))))))))) [1]
proof
  let p q be 'a->bool;
  let s be 'a;
  assume (p:'a->bool) (s:'a) [2];
  (p:'a->bool) (s:'a) \/ (q:'a->bool) (s:'a) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),2;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [OR_def]),2,3;
|miz})));;

let ALL_AND_lemma1 = TAC_PROOF
  (([],
   `!(P:num->('a->bool)) i s. (!i. P i s) <=> (P i s /\ (!i. P i s))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:941:4:ALL_AND_lemma1:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :(num->bool)->bool)
   (\(i :num).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((=) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num). (((P :num->'a->bool) (i :num)) (s :'a)))))
       ((((/\) :bool->bool->bool)
         (((P :num->'a->bool) (i :num)) (s :'a)))
        (((!) :(num->bool)->bool)
         (\(i :num). (((P :num->'a->bool) (i :num)) (s :'a)))))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(i :num).
    (((!) :((num->'a->bool)->bool)->bool)
     (\(P :num->'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(i :num). (((P :num->'a->bool) (i :num)) (s :'a)))))
         ((((/\) :bool->bool->bool)
           (((P :num->'a->bool) (i :num)) (s :'a)))
          (((!) :(num->bool)->bool)
           (\(i :num). (((P :num->'a->bool) (i :num)) (s :'a)))))))))))) [2]
  proof
    let i be num;
    let P be num->'a->bool;
    let s be 'a;
    (!(i:num). (P:num->'a->bool) (i:num) (s:'a))
    ==> (P:num->'a->bool) (i:num) (s:'a) [3]
    proof
      assume !(i:num). (P:num->'a->bool) (i:num) (s:'a) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    (!(i:num). (P:num->'a->bool) (i:num) (s:'a))
    ==> (P:num->'a->bool) (i:num) (s:'a) /\
        (!(i:num). (P:num->'a->bool) (i:num) (s:'a)) [5]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),3,3;
    (P:num->'a->bool) (i:num) (s:'a) /\
    (!(i:num). (P:num->'a->bool) (i:num) (s:'a))
    ==> (!(i:num). (P:num->'a->bool) (i:num) (s:'a)) [6]
      from REPEAT STRIP_TAC;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})));;

let ALL_OR_lemma1 = TAC_PROOF
  (([],
   `!(P:num->('a->bool)) i s. (?i. P i s) <=> (P i s \/ (?i. P i s))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:956:4:ALL_OR_lemma1:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :(num->bool)->bool)
   (\(i :num).
    (((!) :('a->bool)->bool)
     (\(s :'a).
      ((((=) :bool->bool->bool)
        (((?) :(num->bool)->bool)
         (\(i :num). (((P :num->'a->bool) (i :num)) (s :'a)))))
       ((((\/) :bool->bool->bool)
         (((P :num->'a->bool) (i :num)) (s :'a)))
        (((?) :(num->bool)->bool)
         (\(i :num). (((P :num->'a->bool) (i :num)) (s :'a)))))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(i :num).
    (((!) :((num->'a->bool)->bool)->bool)
     (\(P :num->'a->bool).
      (((!) :('a->bool)->bool)
       (\(s :'a).
        ((((=) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(i :num). (((P :num->'a->bool) (i :num)) (s :'a)))))
         ((((\/) :bool->bool->bool)
           (((P :num->'a->bool) (i :num)) (s :'a)))
          (((?) :(num->bool)->bool)
           (\(i :num). (((P :num->'a->bool) (i :num)) (s :'a)))))))))))) [2]
  proof
    let i be num;
    let P be num->'a->bool;
    let s be 'a;
    !(i':num).
        (P:num->'a->bool) (i':num) (s:'a)
        ==> (P:num->'a->bool) (i:num) (s:'a) \/
            (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [3]
    proof
      let i' be num;
      assume (P:num->'a->bool) (i':num) (s:'a) [4];
      ?(i:num). (P:num->'a->bool) (i:num) (s:'a) [5]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "i':num")),4,4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ2_TAC),4,5;
    (?(i:num). (P:num->'a->bool) (i:num) (s:'a))
    ==> (P:num->'a->bool) (i:num) (s:'a) \/
        (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
    (P:num->'a->bool) (i:num) (s:'a)
    ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [7]
    proof
      assume (P:num->'a->bool) (i:num) (s:'a) [8];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "i:num")),8,8;
    (P:num->'a->bool) (i:num) (s:'a) \/
    (?(i:num). (P:num->'a->bool) (i:num) (s:'a))
    ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [9]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),7,7;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),6,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})));;

let ALL_OR_lemma = prove_thm
  ("ALL_OR_lemma",
   `!(P:num->('a->bool)) i. (((?*) P) = ((P i) \/* ((?*) P)))`,
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:977:4:ALL_OR_lemma:0", {miz|(((!) :((num->'a->bool)->bool)->bool)
 (\(P :num->'a->bool).
  (((!) :(num->bool)->bool)
   (\(i :num).
    ((((=) :('a->bool)->('a->bool)->bool)
      (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
       ((P :num->'a->bool) (i :num)))
      (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))))))) [1]
proof
  let P be num->'a->bool;
  (((!) :(num->bool)->bool)
   (\(i :num).
    ((((=) :('a->bool)->('a->bool)->bool)
      (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))
     ((((\/*) :('a->bool)->('a->bool)->'a->bool)
       ((P :num->'a->bool) (i :num)))
      (((?*) :(num->'a->bool)->'a->bool) (P :num->'a->bool)))))) [2]
  proof
    let i be num;
    (\(s:'a). ?(x:num). (P:num->'a->bool) (x:num) (s:'a)) =
    (\(s:'a).
    (P:num->'a->bool) (i:num) (s:'a) \/
    (?(x:num). (P:num->'a->bool) (x:num) (s:'a))) [3]
      by STRIP_ASSUME_TAC (MK_ABS (SPECL [P; i] ALL_OR_lemma1));
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_def; OR_def]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz})));;

let ALL_i_OR_lemma1 = TAC_PROOF
  (([],
    `!P (s:'a). (?i. \<=/* P i s) = (?i. P i s)`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:985:4:ALL_i_OR_lemma1:0", {miz|!(P:num->'a->bool) (s:'a).
    (?(i:num).
         (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
         (i:num)
         (s:'a)) =
    (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [1]
proof
  let P be num->'a->bool;
  let s be 'a;
  !(i:num).
      (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool) (i:num)
      (s:'a)
      ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [2]
  proof
    let i be num;
    assume (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
           (i:num)
           (s:'a) [3];
    (P:num->'a->bool) 0 (s:'a)
    ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [4]
    proof
      assume (P:num->'a->bool) 0 (s:'a) [5];
    qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),5,5;
    (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool) 0 (s:'a)
    ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_LE_N_def]),4;
    !(i:num).
        ((\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
         (i:num)
         (s:'a)
         ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)))
        ==> (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
            ((SUC:num->num) (i:num))
            (s:'a)
        ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [7]
    proof
      let i be num;
      assume (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
             (i:num)
             (s:'a)
             ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [8];
      (P:num->'a->bool) ((SUC:num->num) (i:num)) (s:'a)
      ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [9]
      proof
        assume (P:num->'a->bool) ((SUC:num->num) (i:num)) (s:'a) [10];
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "SUC i")),8,10,10;
      (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool) (i:num)
      (s:'a) \/
      (P:num->'a->bool) ((SUC:num->num) (i:num)) (s:'a)
      ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),8,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [OR_LE_N_def; OR_def]),8,11;
    !(i:num).
        (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
        (i:num)
        (s:'a)
        ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [12]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),6,7;
    (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool) (i:num)
    (s:'a)
    ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC (i, i)),12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "\\<=/* (P:num->('a->bool)) i s")),3,13;
  (?(i:num).
       (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
       (i:num)
       (s:'a))
  ==> (?(i:num). (P:num->'a->bool) (i:num) (s:'a)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  !(i:num).
      (P:num->'a->bool) (i:num) (s:'a)
      ==> (?(i:num).
               (\<=/* :(num->'a->bool)->num->'a->bool)
               (P:num->'a->bool)
               (i:num)
               (s:'a)) [15]
  proof
    let i be num;
    assume (P:num->'a->bool) (i:num) (s:'a) [16];
    (P:num->'a->bool) 0 (s:'a)
    ==> (?(i:num).
             (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
             (i:num)
             (s:'a)) [17]
    proof
      assume (P:num->'a->bool) 0 (s:'a) [18];
      (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool) 0
      (s:'a) [19]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [OR_LE_N_def]),18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "0")),18,19;
    !(i:num).
        ((P:num->'a->bool) (i:num) (s:'a)
         ==> (?(i:num).
                  (\<=/* :(num->'a->bool)->num->'a->bool)
                  (P:num->'a->bool)
                  (i:num)
                  (s:'a)))
        ==> (P:num->'a->bool) ((SUC:num->num) (i:num)) (s:'a)
        ==> (?(i:num).
                 (\<=/* :(num->'a->bool)->num->'a->bool)
                 (P:num->'a->bool)
                 (i:num)
                 (s:'a)) [20]
    proof
      let i be num;
      assume (P:num->'a->bool) (i:num) (s:'a)
             ==> (?(i:num).
                      (\<=/* :(num->'a->bool)->num->'a->bool)
                      (P:num->'a->bool)
                      (i:num)
                      (s:'a)) [21];
      (P:num->'a->bool) ((SUC:num->num) (i:num)) (s:'a)
      ==> (?(i:num).
               (\<=/* :(num->'a->bool)->num->'a->bool)
               (P:num->'a->bool)
               (i:num)
               (s:'a)) [22]
      proof
        assume (P:num->'a->bool) ((SUC:num->num) (i:num)) (s:'a) [23];
        (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
        (i:num)
        (s:'a) \/
        (P:num->'a->bool) ((SUC:num->num) (i:num)) (s:'a) [24]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),21,23;
        (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
        ((SUC:num->num) (i:num))
        (s:'a) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [OR_LE_N_def; OR_def]),21,23,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "SUC i")),21,23,25;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),21,22;
    !(i:num).
        (P:num->'a->bool) (i:num) (s:'a)
        ==> (?(i:num).
                 (\<=/* :(num->'a->bool)->num->'a->bool)
                 (P:num->'a->bool)
                 (i:num)
                 (s:'a)) [26]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),17,20;
    (P:num->'a->bool) (i:num) (s:'a)
    ==> (?(i:num).
             (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
             (i:num)
             (s:'a)) [27] by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC (i, i)),26;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "(P (i:num) (s:'a)):bool")),16,27;
  (?(i:num). (P:num->'a->bool) (i:num) (s:'a))
  ==> (?(i:num).
           (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
           (i:num)
           (s:'a)) [28] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),15;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),14,28;
|miz})));;

let ALL_i_OR_lemma = prove_thm
  ("ALL_i_OR_lemma",
   (`!P. ((\s:'a. ?i. \<=/* P i s) = ((?*) P))`),
   (Miz3_inline.tactic ("@binding:Unity/mk_state_logic.ml:1031:4:ALL_i_OR_lemma:0", {miz|!(P:num->'a->bool).
    (\(s:'a).
         ?(i:num).
             (\<=/* :(num->'a->bool)->num->'a->bool) (P:num->'a->bool)
             (i:num)
             (s:'a)) =
    ((?*):(num->'a->bool)->'a->bool) (P:num->'a->bool) [1]
proof
  !(P:num->'a->bool).
      (\(s:'a).
           ?(i:num).
               (\<=/* :(num->'a->bool)->num->'a->bool)
               (P:num->'a->bool)
               (i:num)
               (s:'a)) =
      (\(s:'a). ?(x:num). (P:num->'a->bool) (x:num) (s:'a)) [2]
  proof
    let P be num->'a->bool;
  qed by STRIP_ASSUME_TAC (MK_ABS (SPEC P ALL_i_OR_lemma1));
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_def]),2;
|miz})));;

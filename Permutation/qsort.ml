(* ========================================================================= *)
(*  Quick sort algorithm.                                                    *)
(*                                                                           *)
(*  Author: Marco Maggesi                                                    *)
(*          University of Florence, Italy                                    *)
(*          http://www.math.unifi.it/~maggesi/                               *)
(*                                                                           *)
(*          (c) Copyright, Marco Maggesi, 2005-2007                          *)
(* ========================================================================= *)

needs "Permutation/permuted.ml";;

(* ------------------------------------------------------------------------- *)
(* Ordered lists.                                                            *)
(* ------------------------------------------------------------------------- *)

let ORDERED_RULES, ORDERED_INDUCT, ORDERED_CASES = new_inductive_definition
  `(!le. ORDERED le []) /\
   (!le h t. ORDERED le t /\ ALL (le h) t ==> ORDERED le (CONS h t))`;;

let ORDERED_CONS = Miz3_inline.prove
  (`!le (h:A) t. ORDERED le (h :: t) <=> (ORDERED le t /\ ALL (le h) t)`,
   ("@binding:Permutation/qsort.ml:21:4:ORDERED_CONS:0", {miz|!(le:A->A->bool) (h:A) (t:(A)list).
    (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
    ((ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool) (t:(A)list) /\
     (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A)) (t:(A)list)) [1]
proof
  !(le:A->A->bool) (h:A) (t:(A)list).
      (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
      ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
          (t:(A)list) /\
          (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
          (t:(A)list) [2]
  proof
    let le be A->A->bool;
    let h be A;
    let t be (A)list;
    (?(h':A) (t':(A)list).
     ((h:A) = (h':A) /\ (t:(A)list) = (t':(A)list)) /\
     (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool) (t':(A)list) /\
     (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h':A))
     (t':(A)list))
    ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool) (t:(A)list) /\
    (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A)) (t:(A)list) [3]
      by MESON_TAC [];
    (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [] \/
    (?(h':A) (t':(A)list).
         (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
         (CONS:A->(A)list->(A)list) (h':A) (t':(A)list) /\
         (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
         (t':(A)list) /\
         (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h':A))
         (t':(A)list))
    ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
        (t:(A)list) /\
        (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
        (t:(A)list) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_CONS_NIL; CONS_11]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (ONCE_REWRITE_RULE [ORDERED_CASES]))),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!le (h:A) t. ORDERED le (h :: t) ==> (ORDERED le t /\\ ALL (le h) t)")
  (fun th -> MESON_TAC [th; ORDERED_RULES])),2;
|miz}));;

let ORDERED_APPEND = Miz3_inline.prove
 (`!l1 l2:A list.
      ORDERED le (APPEND l1 l2) <=>
      ORDERED le l1 /\ ORDERED le l2 /\ ALL (\x. ALL (le x) l2) l1`,
  ("@binding:Permutation/qsort.ml:30:4:ORDERED_APPEND:0", {miz|parameter le be A->A->bool;
!(l1:(A)list) (l2:(A)list).
    (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list)) =
    ((ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool) (l1:(A)list) /\
     (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool) (l2:(A)list) /\
     (ALL:(A->bool)->(A)list->bool)
     (\(x:A).
          (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
          (l2:(A)list))
     (l1:(A)list)) [1]
proof
  !(l2:(A)list).
      (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
      ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list))
      ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool) [] /\
          (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
          (l2:(A)list) /\
          (ALL:(A->bool)->(A)list->bool)
          (\(x:A).
               (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
               (l2:(A)list))
          [] [2]
    by REWRITE_TAC [APPEND; ALL; ORDERED_RULES; ORDERED_CONS];
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
           (l2:(A)list))
           ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               (t:(A)list) /\
               (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               (l2:(A)list) /\
               (ALL:(A->bool)->(A)list->bool)
               (\(x:A).
                    (ALL:(A->bool)->(A)list->bool)
                    ((le:A->A->bool) (x:A))
                    (l2:(A)list))
               (t:(A)list))
      ==> (!(l2:(A)list).
               (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (l2:(A)list))
               ==> (ORDERED:(A->A->bool)->(A)list->bool)
                   (le:A->A->bool)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
                   (ORDERED:(A->A->bool)->(A)list->bool)
                   (le:A->A->bool)
                   (l2:(A)list) /\
                   (ALL:(A->bool)->(A)list->bool)
                   (\(x:A).
                        (ALL:(A->bool)->(A)list->bool)
                        ((le:A->A->bool) (x:A))
                        (l2:(A)list))
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (l2:(A)list))
               ==> (ORDERED:(A->A->bool)->(A)list->bool)
                   (le:A->A->bool)
                   (t:(A)list) /\
                   (ORDERED:(A->A->bool)->(A)list->bool)
                   (le:A->A->bool)
                   (l2:(A)list) /\
                   (ALL:(A->bool)->(A)list->bool)
                   (\(x:A).
                        (ALL:(A->bool)->(A)list->bool)
                        ((le:A->A->bool) (x:A))
                        (l2:(A)list))
                   (t:(A)list) [4];
    !(l2:(A)list).
        (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
        ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (l2:(A)list)) /\
        (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
        (t:(A)list) /\
        (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
        (l2:(A)list)
        ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
            (t:(A)list) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [ALL_APPEND]),4;
    !(l2:(A)list).
        (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
        ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (l2:(A)list)) /\
        (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
        ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (l2:(A)list))
        ==> ((ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
             (t:(A)list) /\
             (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
             (t:(A)list)) /\
            (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
            (l2:(A)list) /\
            (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
            (l2:(A)list) /\
            (ALL:(A->bool)->(A)list->bool)
            (\(x:A).
                 (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
                 (l2:(A)list))
            (t:(A)list) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ORDERED_CONS; ALL_APPEND]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND; ALL; ORDERED_RULES; ORDERED_CONS]),4,6;
  !(l1:(A)list) (l2:(A)list).
      (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
      ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list))
      ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
          (l1:(A)list) /\
          (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
          (l2:(A)list) /\
          (ALL:(A->bool)->(A)list->bool)
          (\(x:A).
               (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
               (l2:(A)list))
          (l1:(A)list) [7]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(l2:(A)list).
      (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool) [] /\
      (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
      (l2:(A)list) /\
      (ALL:(A->bool)->(A)list->bool)
      (\(x:A).
           (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
           (l2:(A)list))
      []
      ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
          ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list)) [8]
    by REWRITE_TAC [APPEND; ALL; ORDERED_RULES; ORDERED_CONS];
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
           (t:(A)list) /\
           (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
           (l2:(A)list) /\
           (ALL:(A->bool)->(A)list->bool)
           (\(x:A).
                (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
                (l2:(A)list))
           (t:(A)list)
           ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (l2:(A)list)))
      ==> (!(l2:(A)list).
               (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
               (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               (l2:(A)list) /\
               (ALL:(A->bool)->(A)list->bool)
               (\(x:A).
                    (ALL:(A->bool)->(A)list->bool)
                    ((le:A->A->bool) (x:A))
                    (l2:(A)list))
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ==> (ORDERED:(A->A->bool)->(A)list->bool)
                   (le:A->A->bool)
                   ((APPEND:(A)list->(A)list->(A)list)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   (l2:(A)list))) [9]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               (t:(A)list) /\
               (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               (l2:(A)list) /\
               (ALL:(A->bool)->(A)list->bool)
               (\(x:A).
                    (ALL:(A->bool)->(A)list->bool)
                    ((le:A->A->bool) (x:A))
                    (l2:(A)list))
               (t:(A)list)
               ==> (ORDERED:(A->A->bool)->(A)list->bool)
                   (le:A->A->bool)
                   ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
                   (l2:(A)list)) [10];
    !(l2:(A)list).
        ((ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
         (t:(A)list) /\
         (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
         (t:(A)list)) /\
        (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
        (l2:(A)list) /\
        (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
        (l2:(A)list) /\
        (ALL:(A->bool)->(A)list->bool)
        (\(x:A).
             (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
             (l2:(A)list))
        (t:(A)list)
        ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
            ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
            (l2:(A)list)) /\
            (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
            ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
            (l2:(A)list)) [11]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ORDERED_CONS; ALL_APPEND]),10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND; ALL; ORDERED_RULES; ORDERED_CONS]),10,11;
  !(l1:(A)list) (l2:(A)list).
      (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
      (l1:(A)list) /\
      (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
      (l2:(A)list) /\
      (ALL:(A->bool)->(A)list->bool)
      (\(x:A).
           (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
           (l2:(A)list))
      (l1:(A)list)
      ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
          ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
          (l2:(A)list)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),8,9;
  (!(l1:(A)list) (l2:(A)list).
       (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
       ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list))
       ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
           (l1:(A)list) /\
           (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
           (l2:(A)list) /\
           (ALL:(A->bool)->(A)list->bool)
           (\(x:A).
                (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
                (l2:(A)list))
           (l1:(A)list)) /\
  (!(l1:(A)list) (l2:(A)list).
       (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
       (l1:(A)list) /\
       (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
       (l2:(A)list) /\
       (ALL:(A->bool)->(A)list->bool)
       (\(x:A).
            (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
            (l2:(A)list))
       (l1:(A)list)
       ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
           ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
           (l2:(A)list))) [13] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),7,12;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "(!l1 l2:A list.\n        ORDERED le (APPEND l1 l2)\n        ==> ORDERED le l1 /\\ ORDERED le l2 /\\ ALL (\\x. ALL (le x) l2) l1) /\\\n     (!l1 l2. ORDERED le l1 /\\ ORDERED le l2 /\\ ALL (\\x. ALL (le x) l2) l1\n              ==> ORDERED le (APPEND l1 l2))")
  (fun th -> MESON_TAC [th])),13;
|miz}));;

let ORDERED_PAIRWISE = Miz3_inline.prove
 (`ORDERED = PAIRWISE`,
  ("@binding:Permutation/qsort.ml:45:4:ORDERED_PAIRWISE:0", {miz|(ORDERED:(?145361->?145361->bool)->(?145361)list->bool) =
(PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool) [1]
proof
  !(x:?145361->?145361->bool) (x':(?145361)list).
      (ORDERED:(?145361->?145361->bool)->(?145361)list->bool)
      (x:?145361->?145361->bool)
      (x':(?145361)list) =
      (PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
      (x:?145361->?145361->bool)
      (x':(?145361)list) [2]
  proof
    let x be ?145361->?145361->bool;
    !(a0:?145361) (a1:(?145361)list).
    (ORDERED:(?145361->?145361->bool)->(?145361)list->bool)
    (x:?145361->?145361->bool)
    (a1:(?145361)list) =
    (PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
    (x:?145361->?145361->bool)
    (a1:(?145361)list)
    ==> ((PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
         (x:?145361->?145361->bool)
         (a1:(?145361)list) /\
         (ALL:(?145361->bool)->(?145361)list->bool)
         ((x:?145361->?145361->bool) (a0:?145361))
         (a1:(?145361)list)) =
        ((ALL:(?145361->bool)->(?145361)list->bool)
         ((x:?145361->?145361->bool) (a0:?145361))
         (a1:(?145361)list) /\
         (PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
         (x:?145361->?145361->bool)
         (a1:(?145361)list)) [3] by MESON_TAC [];
    !(a0:?145361) (a1:(?145361)list).
        (ORDERED:(?145361->?145361->bool)->(?145361)list->bool)
        (x:?145361->?145361->bool)
        (a1:(?145361)list) =
        (PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
        (x:?145361->?145361->bool)
        (a1:(?145361)list)
        ==> (ORDERED:(?145361->?145361->bool)->(?145361)list->bool)
            (x:?145361->?145361->bool)
            ((CONS:?145361->(?145361)list->(?145361)list) (a0:?145361)
            (a1:(?145361)list)) =
            ((ALL:(?145361->bool)->(?145361)list->bool)
             ((x:?145361->?145361->bool) (a0:?145361))
             (a1:(?145361)list) /\
             (PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
             (x:?145361->?145361->bool)
             (a1:(?145361)list)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ORDERED_CONS]),3;
    (ORDERED:(?145361->?145361->bool)->(?145361)list->bool)
    (x:?145361->?145361->bool)
    [] =
    (PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
    (x:?145361->?145361->bool)
    [] /\
    (!(a0:?145361) (a1:(?145361)list).
         (ORDERED:(?145361->?145361->bool)->(?145361)list->bool)
         (x:?145361->?145361->bool)
         (a1:(?145361)list) =
         (PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
         (x:?145361->?145361->bool)
         (a1:(?145361)list)
         ==> (ORDERED:(?145361->?145361->bool)->(?145361)list->bool)
             (x:?145361->?145361->bool)
             ((CONS:?145361->(?145361)list->(?145361)list) (a0:?145361)
             (a1:(?145361)list)) =
             (PAIRWISE:(?145361->?145361->bool)->(?145361)list->bool)
             (x:?145361->?145361->bool)
             ((CONS:?145361->(?145361)list->(?145361)list) (a0:?145361)
             (a1:(?145361)list))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PAIRWISE; ORDERED_RULES]),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*  Quick Sort.                                                              *)
(* ------------------------------------------------------------------------- *)

let QSORT =
  let PROVE_RECURSIVE_FUNCTION_EXISTS_TAC : tactic = fun g ->
    let th = pure_prove_recursive_function_exists (snd g) in
    MATCH_MP_TAC (DISCH_ALL th) g in
  new_specification ["QSORT"] (Miz3_inline.prove
  (`?f. (!le. f le [] = [] : A list) /\
        (!le h t. f le (CONS h t) =
                  APPEND (f le (FILTER (\x. ~le h x) t))
                  (CONS h (f le (FILTER (\x. le h x) t))))`,
   ("@binding:Permutation/qsort.ml:59:30:__miz3_local_2853:0", {miz|(((?) :(((A->A->bool)->(A)list->(A)list)->bool)->bool)
 (\(f :(A->A->bool)->(A)list->(A)list).
  ((((/\) :bool->bool->bool)
    (((!) :((A->A->bool)->bool)->bool)
     (\(le :A->A->bool).
      ((((=) :(A)list->(A)list->bool)
        (((f :(A->A->bool)->(A)list->(A)list) (le :A->A->bool))
         (NIL :(A)list))) (NIL :(A)list)))))
   (((!) :((A->A->bool)->bool)->bool)
    (\(le :A->A->bool).
     (((!) :(A->bool)->bool)
      (\(h :A).
       (((!) :((A)list->bool)->bool)
        (\(t :(A)list).
         ((((=) :(A)list->(A)list->bool)
           (((f :(A->A->bool)->(A)list->(A)list) (le :A->A->bool))
            (((CONS :A->(A)list->(A)list) (h :A)) (t :(A)list))))
          (((APPEND :(A)list->(A)list->(A)list)
            (((f :(A->A->bool)->(A)list->(A)list) (le :A->A->bool))
             (((FILTER :(A->bool)->(A)list->(A)list)
               (\(x :A).
                (((~) :bool->bool) (((le :A->A->bool) (h :A)) (x :A)))))
              (t :(A)list))))
           (((CONS :A->(A)list->(A)list) (h :A))
            (((f :(A->A->bool)->(A)list->(A)list) (le :A->A->bool))
             (((FILTER :(A->bool)->(A)list->(A)list)
               (\(x :A). (((le :A->A->bool) (h :A)) (x :A))))
              (t :(A)list)))))))))))))))
proof
  (((!) :((A->A->bool)->bool)->bool)
   (\(le :A->A->bool).
    (((?) :(((A)list->(A)list)->bool)->bool)
     (\(f :(A)list->(A)list).
      ((((/\) :bool->bool->bool)
        ((((=) :(A)list->(A)list->bool)
          ((f :(A)list->(A)list) (NIL :(A)list))) (NIL :(A)list)))
       (((!) :(A->bool)->bool)
        (\(h :A).
         (((!) :((A)list->bool)->bool)
          (\(t :(A)list).
           ((((=) :(A)list->(A)list->bool)
             ((f :(A)list->(A)list)
              (((CONS :A->(A)list->(A)list) (h :A)) (t :(A)list))))
            (((APPEND :(A)list->(A)list->(A)list)
              ((f :(A)list->(A)list)
               (((FILTER :(A->bool)->(A)list->(A)list)
                 (\(x :A).
                  (((~) :bool->bool) (((le :A->A->bool) (h :A)) (x :A)))))
                (t :(A)list))))
             (((CONS :A->(A)list->(A)list) (h :A))
              ((f :(A)list->(A)list)
               (((FILTER :(A->bool)->(A)list->(A)list)
                 (\(x :A). (((le :A->A->bool) (h :A)) (x :A))))
                (t :(A)list))))))))))))))) [sufficient]
  proof
    let le be A->A->bool;
    (((?) :(((A)list->(A)list->bool)->bool)->bool)
     (\(v :(A)list->(A)list->bool).
      ((((/\) :bool->bool->bool)
        ((WF :((A)list->(A)list->bool)->bool) (v :(A)list->(A)list->bool)))
       ((((/\) :bool->bool->bool)
         (((!) :((A->A->bool)->bool)->bool)
          (\(le :A->A->bool).
           (((!) :(A->bool)->bool)
            (\(h :A).
             (((!) :((A)list->bool)->bool)
              (\(t :(A)list).
               ((((==>) :bool->bool->bool) (T :bool))
                (((v :(A)list->(A)list->bool)
                  (((FILTER :(A->bool)->(A)list->(A)list)
                    (\(x :A).
                     (((~) :bool->bool) (((le :A->A->bool) (h :A)) (x :A)))))
                   (t :(A)list)))
                 (((CONS :A->(A)list->(A)list) (h :A)) (t :(A)list)))))))))))
        (((!) :((A->A->bool)->bool)->bool)
         (\(le :A->A->bool).
          (((!) :(A->bool)->bool)
           (\(h :A).
            (((!) :((A)list->bool)->bool)
             (\(t :(A)list).
              ((((==>) :bool->bool->bool) (T :bool))
               (((v :(A)list->(A)list->bool)
                 (((FILTER :(A->bool)->(A)list->(A)list)
                   (\(x :A). (((le :A->A->bool) (h :A)) (x :A))))
                  (t :(A)list)))
                (((CONS :A->(A)list->(A)list) (h :A)) (t :(A)list)))))))))))))) [sufficient2]
    proof
      take (MEASURE :((A)list->num)->(A)list->(A)list->bool) LENGTH;
    qed by REWRITE_TAC [WF_MEASURE; MEASURE; LENGTH; FILTER; LT_SUC_LE; LENGTH_FILTER_LE];
  qed by exec_tactic "let PROVE_RECURSIVE_FUNCTION_EXISTS_TAC g =\n  let th = pure_prove_recursive_function_exists (snd g) in\n  MATCH_MP_TAC (DISCH_ALL th) g in\nPROVE_RECURSIVE_FUNCTION_EXISTS_TAC", sufficient2;
qed by REWRITE_TAC [GSYM SKOLEM_THM; AND_FORALL_THM], sufficient;
|miz})));;

let COUNT_QSORT = Miz3_inline.prove
  (`!le x l. COUNT x (QSORT le l) = COUNT x l`,
   ("@binding:Permutation/qsort.ml:70:4:COUNT_QSORT:0", {miz|!(le:?145452->?145452->bool) (x:?145452) (l:(?145452)list).
    (COUNT:?145452->(?145452)list->num) (x:?145452)
    ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
     (le:?145452->?145452->bool)
    (l:(?145452)list)) =
    (COUNT:?145452->(?145452)list->num) (x:?145452) (l:(?145452)list) [1]
proof
  let le be ?145452->?145452->bool;
  !(x:?145452) (l:(?145452)list).
      (COUNT:?145452->(?145452)list->num) (x:?145452)
      ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
       (le:?145452->?145452->bool)
      (l:(?145452)list)) =
      (COUNT:?145452->(?145452)list->num) (x:?145452) (l:(?145452)list) [2]
  proof
    let x be ?145452;
    (!(l':(?145452)list).
         (LENGTH:(?145452)list->num) (l':(?145452)list) <
         (LENGTH:(?145452)list->num) []
         ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
             ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
              (le:?145452->?145452->bool)
             (l':(?145452)list)) =
             (COUNT:?145452->(?145452)list->num) (x:?145452)
             (l':(?145452)list))
    ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
        ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
         (le:?145452->?145452->bool)
        []) =
        (COUNT:?145452->(?145452)list->num) (x:?145452) [] [3]
      by REWRITE_TAC [QSORT; COUNT; LENGTH; LT_SUC_LE; COUNT_APPEND];
    !(h:?145452) (t:(?145452)list).
        ((!(l':(?145452)list).
              (LENGTH:(?145452)list->num) (l':(?145452)list) <
              (LENGTH:(?145452)list->num) (t:(?145452)list)
              ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
                  ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                   (le:?145452->?145452->bool)
                  (l':(?145452)list)) =
                  (COUNT:?145452->(?145452)list->num) (x:?145452)
                  (l':(?145452)list))
         ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
             ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
              (le:?145452->?145452->bool)
             (t:(?145452)list)) =
             (COUNT:?145452->(?145452)list->num) (x:?145452)
             (t:(?145452)list))
        ==> (!(l':(?145452)list).
                 (LENGTH:(?145452)list->num) (l':(?145452)list) <
                 (LENGTH:(?145452)list->num)
                 ((CONS:?145452->(?145452)list->(?145452)list)
                  (h:?145452)
                 (t:(?145452)list))
                 ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
                     ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                      (le:?145452->?145452->bool)
                     (l':(?145452)list)) =
                     (COUNT:?145452->(?145452)list->num) (x:?145452)
                     (l':(?145452)list))
        ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
            ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
             (le:?145452->?145452->bool)
            ((CONS:?145452->(?145452)list->(?145452)list) (h:?145452)
            (t:(?145452)list))) =
            (COUNT:?145452->(?145452)list->num) (x:?145452)
            ((CONS:?145452->(?145452)list->(?145452)list) (h:?145452)
            (t:(?145452)list)) [4]
    proof
      let h be ?145452;
      let t be (?145452)list;
      assume (!(l':(?145452)list).
                  (LENGTH:(?145452)list->num) (l':(?145452)list) <
                  (LENGTH:(?145452)list->num) (t:(?145452)list)
                  ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
                      ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                       (le:?145452->?145452->bool)
                      (l':(?145452)list)) =
                      (COUNT:?145452->(?145452)list->num) (x:?145452)
                      (l':(?145452)list))
             ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
                 ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                  (le:?145452->?145452->bool)
                 (t:(?145452)list)) =
                 (COUNT:?145452->(?145452)list->num) (x:?145452)
                 (t:(?145452)list) [5];
      (!(l':(?145452)list).
           (LENGTH:(?145452)list->num) (l':(?145452)list) <=
           (LENGTH:(?145452)list->num) (t:(?145452)list)
           ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
               ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                (le:?145452->?145452->bool)
               (l':(?145452)list)) =
               (COUNT:?145452->(?145452)list->num) (x:?145452)
               (l':(?145452)list))
      ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
          ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
           (le:?145452->?145452->bool)
          ((FILTER:(?145452->bool)->(?145452)list->(?145452)list)
           (\(x:?145452).
                ~(le:?145452->?145452->bool) (h:?145452) (x:?145452))
          (t:(?145452)list))) +
          (if (x:?145452) = (h:?145452)
           then (SUC:num->num)
                ((COUNT:?145452->(?145452)list->num) (x:?145452)
                ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                 (le:?145452->?145452->bool)
                ((FILTER:(?145452->bool)->(?145452)list->(?145452)list)
                 (\(x:?145452).
                      (le:?145452->?145452->bool) (h:?145452)
                      (x:?145452))
                (t:(?145452)list))))
           else (COUNT:?145452->(?145452)list->num) (x:?145452)
                ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                 (le:?145452->?145452->bool)
                ((FILTER:(?145452->bool)->(?145452)list->(?145452)list)
                 (\(x:?145452).
                      (le:?145452->?145452->bool) (h:?145452)
                      (x:?145452))
                (t:(?145452)list)))) =
          (if (x:?145452) = (h:?145452)
           then (SUC:num->num)
                ((COUNT:?145452->(?145452)list->num) (x:?145452)
                (t:(?145452)list))
           else (COUNT:?145452->(?145452)list->num) (x:?145452)
                (t:(?145452)list)) [6]
      proof
        assume !(l':(?145452)list).
                   (LENGTH:(?145452)list->num) (l':(?145452)list) <=
                   (LENGTH:(?145452)list->num) (t:(?145452)list)
                   ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
                       ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                        (le:?145452->?145452->bool)
                       (l':(?145452)list)) =
                       (COUNT:?145452->(?145452)list->num) (x:?145452)
                       (l':(?145452)list) [7];
        (le:?145452->?145452->bool) (h:?145452) (h:?145452)
        ==> (x:?145452) = (h:?145452)
        ==> ~(le:?145452->?145452->bool) (h:?145452) (x:?145452)
        ==> (SUC:num->num)
            ((COUNT:?145452->(?145452)list->num) (h:?145452)
             (t:(?145452)list) +
             (COUNT:?145452->(?145452)list->num) (h:?145452)
             (t:(?145452)list)) =
            (SUC:num->num)
            ((COUNT:?145452->(?145452)list->num) (h:?145452)
            (t:(?145452)list)) [8]
        proof
          assume (le:?145452->?145452->bool) (h:?145452) (h:?145452) [9];
          assume (x:?145452) = (h:?145452) [10];
          assume ~(le:?145452->?145452->bool) (h:?145452) (x:?145452) [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ADD_SUC]),5,7,11,10,9;
        ~(le:?145452->?145452->bool) (h:?145452) (h:?145452)
        ==> (x:?145452) = (h:?145452)
        ==> (le:?145452->?145452->bool) (h:?145452) (x:?145452)
        ==> (SUC:num->num) 0 =
            (SUC:num->num)
            ((COUNT:?145452->(?145452)list->num) (h:?145452)
            (t:(?145452)list)) [12]
        proof
          assume ~(le:?145452->?145452->bool) (h:?145452) (h:?145452) [13];
          assume (x:?145452) = (h:?145452) [14];
          assume (le:?145452->?145452->bool) (h:?145452) (x:?145452) [15];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ADD_SUC]),5,7,15,14,13;
        (if ~(le:?145452->?145452->bool) (h:?145452) (x:?145452)
         then (COUNT:?145452->(?145452)list->num) (x:?145452)
              (t:(?145452)list)
         else 0) +
        (if (x:?145452) = (h:?145452)
         then (SUC:num->num)
              (if (le:?145452->?145452->bool) (h:?145452) (h:?145452)
               then (COUNT:?145452->(?145452)list->num) (h:?145452)
                    (t:(?145452)list)
               else 0)
         else if (le:?145452->?145452->bool) (h:?145452) (x:?145452)
              then (COUNT:?145452->(?145452)list->num) (x:?145452)
                   (t:(?145452)list)
              else 0) =
        (if (x:?145452) = (h:?145452)
         then (SUC:num->num)
              ((COUNT:?145452->(?145452)list->num) (h:?145452)
              (t:(?145452)list))
         else (COUNT:?145452->(?145452)list->num) (x:?145452)
              (t:(?145452)list)) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT (then_ (ASM_REWRITE_TAC [ADD; ADD_SUC; ADD_0]) COND_CASES_TAC)),5,7,8,12;
        (COUNT:?145452->(?145452)list->num) (x:?145452)
        ((FILTER:(?145452->bool)->(?145452)list->(?145452)list)
         (\(x:?145452).
              ~(le:?145452->?145452->bool) (h:?145452) (x:?145452))
        (t:(?145452)list)) +
        (if (x:?145452) = (h:?145452)
         then (SUC:num->num)
              ((COUNT:?145452->(?145452)list->num) (h:?145452)
              ((FILTER:(?145452->bool)->(?145452)list->(?145452)list)
               (\(x:?145452).
                    (le:?145452->?145452->bool) (h:?145452) (x:?145452))
              (t:(?145452)list)))
         else (COUNT:?145452->(?145452)list->num) (x:?145452)
              ((FILTER:(?145452->bool)->(?145452)list->(?145452)list)
               (\(x:?145452).
                    (le:?145452->?145452->bool) (h:?145452) (x:?145452))
              (t:(?145452)list))) =
        (if (x:?145452) = (h:?145452)
         then (SUC:num->num)
              ((COUNT:?145452->(?145452)list->num) (h:?145452)
              (t:(?145452)list))
         else (COUNT:?145452->(?145452)list->num) (x:?145452)
              (t:(?145452)list)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COUNT_FILTER]),5,7,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [COUNT; LENGTH_FILTER_LE]),5,7,17;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [QSORT; COUNT; LENGTH; LT_SUC_LE; COUNT_APPEND]),5,6;
    !(l:(?145452)list).
        (!(l':(?145452)list).
             (LENGTH:(?145452)list->num) (l':(?145452)list) <
             (LENGTH:(?145452)list->num) (l:(?145452)list)
             ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
                 ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
                  (le:?145452->?145452->bool)
                 (l':(?145452)list)) =
                 (COUNT:?145452->(?145452)list->num) (x:?145452)
                 (l':(?145452)list))
        ==> (COUNT:?145452->(?145452)list->num) (x:?145452)
            ((QSORT:(?145452->?145452->bool)->(?145452)list->(?145452)list)
             (le:?145452->?145452->bool)
            (l:(?145452)list)) =
            (COUNT:?145452->(?145452)list->num) (x:?145452)
            (l:(?145452)list) [18]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_WF),18;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let QSORT_PERMUTED = Miz3_inline.prove
  (`!le (l:A list). QSORT le l PERMUTED l`,
   ("@binding:Permutation/qsort.ml:79:4:QSORT_PERMUTED:0", {miz|!(le:A->A->bool) (l:(A)list).
    (QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool) (l:(A)list) PERMUTED
    (l:(A)list) [1] by REWRITE_TAC [PERMUTED_COUNT; COUNT_QSORT];
|miz}));;

let ALL_QSORT = Miz3_inline.prove
  (`!P le l. ALL P (QSORT le l) <=> ALL P l`,
   ("@binding:Permutation/qsort.ml:83:4:ALL_QSORT:0", {miz|!(P:?145489->bool) (le:?145489->?145489->bool) (l:(?145489)list).
    (ALL:(?145489->bool)->(?145489)list->bool) (P:?145489->bool)
    ((QSORT:(?145489->?145489->bool)->(?145489)list->(?145489)list)
     (le:?145489->?145489->bool)
    (l:(?145489)list)) =
    (ALL:(?145489->bool)->(?145489)list->bool) (P:?145489->bool)
    (l:(?145489)list) [1] by MESON_TAC [QSORT_PERMUTED; PERMUTED_ALL];
|miz}));;

let LENGTH_QSORT = Miz3_inline.prove
  (`!le l. LENGTH (QSORT le l) =  LENGTH l`,
   ("@binding:Permutation/qsort.ml:87:4:LENGTH_QSORT:0", {miz|!(le:?145509->?145509->bool) (l:(?145509)list).
    (LENGTH:(?145509)list->num)
    ((QSORT:(?145509->?145509->bool)->(?145509)list->(?145509)list)
     (le:?145509->?145509->bool)
    (l:(?145509)list)) =
    (LENGTH:(?145509)list->num) (l:(?145509)list) [1] by MESON_TAC [QSORT_PERMUTED; PERMUTED_LENGTH];
|miz}));;

let MEM_QSORT = Miz3_inline.prove
  (`!le l x. MEM x (QSORT le l) <=> MEM x l`,
   ("@binding:Permutation/qsort.ml:91:4:MEM_QSORT:0", {miz|!(le:?145534->?145534->bool) (l:(?145534)list) (x:?145534).
    (MEM:?145534->(?145534)list->bool) (x:?145534)
    ((QSORT:(?145534->?145534->bool)->(?145534)list->(?145534)list)
     (le:?145534->?145534->bool)
    (l:(?145534)list)) =
    (MEM:?145534->(?145534)list->bool) (x:?145534) (l:(?145534)list) [1] by MESON_TAC [QSORT_PERMUTED; PERMUTED_MEM];
|miz}));;

let ORDERED_QSORT = Miz3_inline.prove
 (`!le (l:A list).
     (!x y. le x y \/ le y x) /\ (!x y z. le x y \/ le y z ==> le x z)
     ==> ORDERED le (QSORT le l)`,
   ("@binding:Permutation/qsort.ml:95:4:ORDERED_QSORT:0", {miz|!(le:A->A->bool) (l:(A)list).
    (!(x:A) (y:A).
         (le:A->A->bool) (x:A) (y:A) \/ (le:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A) (z:A).
         (le:A->A->bool) (x:A) (y:A) \/ (le:A->A->bool) (y:A) (z:A)
         ==> (le:A->A->bool) (x:A) (z:A))
    ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
        ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
        (l:(A)list)) [1]
proof
  !(le:A->A->bool).
      (!(x:A) (y:A).
           (le:A->A->bool) (x:A) (y:A) \/ (le:A->A->bool) (y:A) (x:A)) /\
      (!(x:A) (y:A) (z:A).
           (le:A->A->bool) (x:A) (y:A) \/ (le:A->A->bool) (y:A) (z:A)
           ==> (le:A->A->bool) (x:A) (z:A))
      ==> (!(l:(A)list).
               (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
               (l:(A)list))) [2]
  proof
    let le be A->A->bool;
    (!(x:A) (y:A) (z:A).
         (le:A->A->bool) (x:A) (y:A) \/ (le:A->A->bool) (y:A) (z:A)
         ==> (le:A->A->bool) (x:A) (z:A))
    ==> (!(x:A) (y:A).
             (le:A->A->bool) (x:A) (y:A) \/ (le:A->A->bool) (y:A) (x:A))
    ==> (!(l:(A)list).
             (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
             ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
             (l:(A)list))) [3]
    proof
      assume !(x:A) (y:A) (z:A).
                 (le:A->A->bool) (x:A) (y:A) \/
                 (le:A->A->bool) (y:A) (z:A)
                 ==> (le:A->A->bool) (x:A) (z:A) [4];
      assume !(x:A) (y:A).
                 (le:A->A->bool) (x:A) (y:A) \/
                 (le:A->A->bool) (y:A) (x:A) [5];
      (!(l':(A)list).
           (LENGTH:(A)list->num) (l':(A)list) <
           (LENGTH:(A)list->num) []
           ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
               ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
               (l':(A)list)))
      ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
          ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool) []) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [QSORT; LENGTH; ORDERED_RULES; LT_SUC_LE]),5,4;
      !(h:A) (t:(A)list).
          (!(l':(A)list).
               (LENGTH:(A)list->num) (l':(A)list) <
               (LENGTH:(A)list->num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ==> (ORDERED:(A->A->bool)->(A)list->bool)
                   (le:A->A->bool)
                   ((QSORT:(A->A->bool)->(A)list->(A)list)
                    (le:A->A->bool)
                   (l':(A)list)))
          ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
              ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [7]
      proof
        let h be A;
        let t be (A)list;
        (!(l':(A)list).
             (LENGTH:(A)list->num) (l':(A)list) <=
             (LENGTH:(A)list->num) (t:(A)list)
             ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
                 ((QSORT:(A->A->bool)->(A)list->(A)list)
                  (le:A->A->bool)
                 (l':(A)list)))
        ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
            ((APPEND:(A)list->(A)list->(A)list)
             ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
             ((FILTER:(A->bool)->(A)list->(A)list)
              (\(x:A). ~(le:A->A->bool) (h:A) (x:A))
             (t:(A)list)))
            ((CONS:A->(A)list->(A)list) (h:A)
            ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
            ((FILTER:(A->bool)->(A)list->(A)list)
             (\(x:A). (le:A->A->bool) (h:A) (x:A))
            (t:(A)list))))) [8]
        proof
          assume !(l':(A)list).
                     (LENGTH:(A)list->num) (l':(A)list) <=
                     (LENGTH:(A)list->num) (t:(A)list)
                     ==> (ORDERED:(A->A->bool)->(A)list->bool)
                         (le:A->A->bool)
                         ((QSORT:(A->A->bool)->(A)list->(A)list)
                          (le:A->A->bool)
                         (l':(A)list)) [9];
          (!(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((FILTER:(A->bool)->(A)list->(A)list)
                (\(x:A). (le:A->A->bool) (h:A) (x:A))
               (t:(A)list))
               ==> (le:A->A->bool) (h:A) (x:A)) /\
          (!(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((FILTER:(A->bool)->(A)list->(A)list)
                (\(x:A). ~(le:A->A->bool) (h:A) (x:A))
               (t:(A)list))
               ==> (le:A->A->bool) (x:A) (h:A) /\
                   (!(x':A).
                        (MEM:A->(A)list->bool) (x':A)
                        ((FILTER:(A->bool)->(A)list->(A)list)
                         (\(x:A). (le:A->A->bool) (h:A) (x:A))
                        (t:(A)list))
                        ==> (le:A->A->bool) (x:A) (x':A))) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),5,4,9;
          (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
          ((FILTER:(A->bool)->(A)list->(A)list)
           (\(x:A). (le:A->A->bool) (h:A) (x:A))
          (t:(A)list)) /\
          (ALL:(A->bool)->(A)list->bool)
          (\(x:A).
               (le:A->A->bool) (x:A) (h:A) /\
               (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
               ((FILTER:(A->bool)->(A)list->(A)list)
                (\(x:A). (le:A->A->bool) (h:A) (x:A))
               (t:(A)list)))
          ((FILTER:(A->bool)->(A)list->(A)list)
           (\(x:A). ~(le:A->A->bool) (h:A) (x:A))
          (t:(A)list)) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),5,4,9,10;
          (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
          ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
          ((FILTER:(A->bool)->(A)list->(A)list)
           (\(x:A). ~(le:A->A->bool) (h:A) (x:A))
          (t:(A)list))) /\
          ((ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
           ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
           ((FILTER:(A->bool)->(A)list->(A)list)
            (\(x:A). (le:A->A->bool) (h:A) (x:A))
           (t:(A)list))) /\
           (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (h:A))
           ((FILTER:(A->bool)->(A)list->(A)list)
            (\(x:A). (le:A->A->bool) (h:A) (x:A))
           (t:(A)list))) /\
          (ALL:(A->bool)->(A)list->bool)
          (\(x:A).
               (le:A->A->bool) (x:A) (h:A) /\
               (ALL:(A->bool)->(A)list->bool) ((le:A->A->bool) (x:A))
               ((FILTER:(A->bool)->(A)list->(A)list)
                (\(x:A). (le:A->A->bool) (h:A) (x:A))
               (t:(A)list)))
          ((FILTER:(A->bool)->(A)list->(A)list)
           (\(x:A). ~(le:A->A->bool) (h:A) (x:A))
          (t:(A)list)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LENGTH_FILTER_LE]),5,4,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ORDERED_APPEND; ORDERED_CONS; ALL; ALL_QSORT; ALL_T]),5,4,9,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [QSORT; LENGTH; ORDERED_RULES; LT_SUC_LE]),5,4,8;
      !(l:(A)list).
          (!(l':(A)list).
               (LENGTH:(A)list->num) (l':(A)list) <
               (LENGTH:(A)list->num) (l:(A)list)
               ==> (ORDERED:(A->A->bool)->(A)list->bool)
                   (le:A->A->bool)
                   ((QSORT:(A->A->bool)->(A)list->(A)list)
                    (le:A->A->bool)
                   (l':(A)list)))
          ==> (ORDERED:(A->A->bool)->(A)list->bool) (le:A->A->bool)
              ((QSORT:(A->A->bool)->(A)list->(A)list) (le:A->A->bool)
              (l:(A)list)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_CASES_TAC),5,4,6,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC list_WF),5,4,13;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM RIGHT_IMP_FORALL_THM]),2;
|miz}));;

(* Example:
REWRITE_CONV [QSORT; ARITH_LE; ARITH_LT; FILTER; APPEND]
  `QSORT (<=) [12;3;5;1;23;2;1]`;;
*)

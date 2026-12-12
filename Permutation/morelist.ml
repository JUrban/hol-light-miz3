(* ========================================================================= *)
(*  More definitions and theorems and tactics about lists.                   *)
(*                                                                           *)
(*  Author: Marco Maggesi                                                    *)
(*          University of Florence, Italy                                    *)
(*          http://www.math.unifi.it/~maggesi/                               *)
(*                                                                           *)
(*          (c) Copyright, Marco Maggesi, 2005-2007                          *)
(* ========================================================================= *)

parse_as_infix ("::",(23,"right"));;
override_interface("::",`CONS`);;

(* ------------------------------------------------------------------------- *)
(*  Some handy tactics.                                                      *)
(* ------------------------------------------------------------------------- *)

let ASSERT_TAC tm = SUBGOAL_THEN tm ASSUME_TAC;;

let SUFFICE_TAC thl tm =
  SUBGOAL_THEN tm (fun th -> MESON_TAC (th :: thl));;

let LIST_CASES_TAC =
  let th = Miz3_inline.prove (`!P. P [] /\ (!h t. P (h :: t)) ==> !l. P l`,
                  ("@binding:Permutation/morelist.ml:24:11:__miz3_local_1196:0", {miz|!(P:(?142955)list->bool). (P [] /\ (forall h t. P (CONS h t)) ==> (forall l. P l))
proof
  let P be (?142955)list->bool;
  assume P [] /\ (forall h t. P (CONS h t)) [hyp];
  now [step]
    let h be ?142955;
    let t be (?142955)list;
    thus P (CONS h t) by ASM_REWRITE_TAC [], hyp;
  end;
qed by LIST_INDUCT_TAC, hyp, step;
|miz}))
  in
  MATCH_MP_TAC th THEN CONJ_TAC THENL
  [ALL_TAC; GEN_TAC THEN GEN_TAC];;

(* ------------------------------------------------------------------------- *)
(*  Occasionally useful stuff.                                               *)
(* ------------------------------------------------------------------------- *)

let NULL_EQ_NIL = Miz3_inline.prove
  (`!l. NULL l <=> l = []`,
   ("@binding:Permutation/morelist.ml:35:4:NULL_EQ_NIL:0", {miz|!(l:(?142976)list).
    (NULL:(?142976)list->bool) (l:(?142976)list) =
    (l:(?142976)list) =
    [] [1]
proof
  ((((=) :bool->bool->bool)
    ((NULL :(?142976)list->bool) (NIL :(?142976)list)))
   ((((=) :(?142976)list->(?142976)list->bool) (NIL :(?142976)list))
    (NIL :(?142976)list))) [2] by REWRITE_TAC [NULL; NOT_CONS_NIL];
  !(h:?142976) (t:(?142976)list).
      (NULL:(?142976)list->bool)
      ((CONS:?142976->(?142976)list->(?142976)list) (h:?142976)
      (t:(?142976)list)) =
      (CONS:?142976->(?142976)list->(?142976)list) (h:?142976)
      (t:(?142976)list) =
      [] [3]
  proof
    let h be ?142976;
    let t be (?142976)list;
  qed by REWRITE_TAC [NULL; NOT_CONS_NIL];
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_CASES_TAC),2,3;
|miz}));;

let NULL_LENGTH = Miz3_inline.prove
  (`!l. NULL l <=> LENGTH l = 0`,
   ("@binding:Permutation/morelist.ml:39:4:NULL_LENGTH:0", {miz|!(l:(?142985)list).
    (NULL:(?142985)list->bool) (l:(?142985)list) =
    (LENGTH:(?142985)list->num) (l:(?142985)list) =
    0 [1]
proof
  (NULL:(?142985)list->bool) [] = (LENGTH:(?142985)list->num) [] = 0 [2]
    by REWRITE_TAC [NULL; LENGTH; NOT_SUC];
  !(h:?142985) (t:(?142985)list).
      (NULL:(?142985)list->bool)
      ((CONS:?142985->(?142985)list->(?142985)list) (h:?142985)
      (t:(?142985)list)) =
      (LENGTH:(?142985)list->num)
      ((CONS:?142985->(?142985)list->(?142985)list) (h:?142985)
      (t:(?142985)list)) =
      0 [3]
  proof
    let h be ?142985;
    let t be (?142985)list;
  qed by REWRITE_TAC [NULL; LENGTH; NOT_SUC];
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_CASES_TAC),2,3;
|miz}));;

let LENGTH_FILTER_LE = Miz3_inline.prove
  (`!f l:A list. LENGTH (FILTER f l) <= LENGTH l`,
   ("@binding:Permutation/morelist.ml:43:4:LENGTH_FILTER_LE:0", {miz|!(f:A->bool) (l:(A)list).
    (LENGTH:(A)list->num)
    ((FILTER:(A->bool)->(A)list->(A)list) (f:A->bool) (l:(A)list)) <=
    (LENGTH:(A)list->num) (l:(A)list) [1]
proof
  let f be A->bool;
  (LENGTH:(A)list->num)
  ((FILTER:(A->bool)->(A)list->(A)list) (f:A->bool) []) <=
  (LENGTH:(A)list->num) [] [2] by REWRITE_TAC [FILTER; LENGTH; LE_0];
  !(h:A) (t:(A)list).
      (LENGTH:(A)list->num)
      ((FILTER:(A->bool)->(A)list->(A)list) (f:A->bool) (t:(A)list)) <=
      (LENGTH:(A)list->num) (t:(A)list)
      ==> (LENGTH:(A)list->num)
          ((FILTER:(A->bool)->(A)list->(A)list) (f:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) <=
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (LENGTH:(A)list->num)
           ((FILTER:(A->bool)->(A)list->(A)list) (f:A->bool)
           (t:(A)list)) <=
           (LENGTH:(A)list->num) (t:(A)list) [4];
    (f:A->bool) (h:A)
    ==> (LENGTH:(A)list->num)
        ((CONS:A->(A)list->(A)list) (h:A)
        ((FILTER:(A->bool)->(A)list->(A)list) (f:A->bool) (t:(A)list))) <=
        (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [5]
    proof
      assume (f:A->bool) (h:A) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LENGTH; LE_SUC; ARITH_RULE (parse_term "n<=m ==> n<= SUC m")]),4,6;
    ~(f:A->bool) (h:A)
    ==> (LENGTH:(A)list->num)
        ((FILTER:(A->bool)->(A)list->(A)list) (f:A->bool) (t:(A)list)) <=
        (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [7]
    proof
      assume ~(f:A->bool) (h:A) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LENGTH; LE_SUC; ARITH_RULE (parse_term "n<=m ==> n<= SUC m")]),4,8;
    (LENGTH:(A)list->num)
    (if (f:A->bool) (h:A)
     then (CONS:A->(A)list->(A)list) (h:A)
          ((FILTER:(A->bool)->(A)list->(A)list) (f:A->bool)
          (t:(A)list))
     else (FILTER:(A->bool)->(A)list->(A)list) (f:A->bool) (t:(A)list)) <=
    (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FILTER; LENGTH; LE_0]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*  Well-founded induction on lists.                                         *)
(* ------------------------------------------------------------------------- *)

let list_WF = Miz3_inline.prove
  (`!P. (!l. (!l'. LENGTH l' < LENGTH l ==> P l') ==> P l)
        ==> (!l:A list. P l)`,
   ("@binding:Permutation/morelist.ml:53:4:list_WF:0", {miz|!(P:(A)list->bool).
    (!(l:(A)list).
         (!(l':(A)list).
              (LENGTH:(A)list->num) (l':(A)list) <
              (LENGTH:(A)list->num) (l:(A)list)
              ==> (P:(A)list->bool) (l':(A)list))
         ==> (P:(A)list->bool) (l:(A)list))
    ==> (!(l:(A)list). (P:(A)list->bool) (l:(A)list)) [1]
proof
  (WF:((A)list->(A)list->bool)->bool)
  ((MEASURE:((A)list->num)->(A)list->(A)list->bool)
  (LENGTH:(A)list->num))
  ==> (!(P:(A)list->bool).
           (!(l:(A)list).
                (!(l':(A)list).
                     (LENGTH:(A)list->num) (l':(A)list) <
                     (LENGTH:(A)list->num) (l:(A)list)
                     ==> (P:(A)list->bool) (l':(A)list))
                ==> (P:(A)list->bool) (l:(A)list))
           ==> (!(l:(A)list). (P:(A)list->bool) (l:(A)list))) [2]
    by REWRITE_TAC [WF_IND; MEASURE];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "LENGTH:A list->num") WF_MEASURE)),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*  Delete one element from a list.                                          *)
(* ------------------------------------------------------------------------- *)

let DELETE1 = define
  `(!x. DELETE1 x [] = []) /\
   (!x h t. DELETE1 x (h :: t) = if x = h then t
                                          else h :: DELETE1 x t)`;;

let DELETE1_ID = Miz3_inline.prove
  (`!x l. ~MEM x l ==> DELETE1 x l = l`,
   ("@binding:Permutation/morelist.ml:68:4:DELETE1_ID:0", {miz|!(x:?143146) (l:(?143146)list).
    ~(MEM:?143146->(?143146)list->bool) (x:?143146) (l:(?143146)list)
    ==> (DELETE1:?143146->(?143146)list->(?143146)list) (x:?143146)
        (l:(?143146)list) =
        (l:(?143146)list) [1]
proof
  let x be ?143146;
  ~(MEM:?143146->(?143146)list->bool) (x:?143146) []
  ==> (DELETE1:?143146->(?143146)list->(?143146)list) (x:?143146) [] =
      [] [2] by REWRITE_TAC [MEM; DELETE1];
  !(h:?143146) (t:(?143146)list).
      (~(MEM:?143146->(?143146)list->bool) (x:?143146)
        (t:(?143146)list)
       ==> (DELETE1:?143146->(?143146)list->(?143146)list) (x:?143146)
           (t:(?143146)list) =
           (t:(?143146)list))
      ==> ~(MEM:?143146->(?143146)list->bool) (x:?143146)
           ((CONS:?143146->(?143146)list->(?143146)list) (h:?143146)
           (t:(?143146)list))
      ==> (DELETE1:?143146->(?143146)list->(?143146)list) (x:?143146)
          ((CONS:?143146->(?143146)list->(?143146)list) (h:?143146)
          (t:(?143146)list)) =
          (CONS:?143146->(?143146)list->(?143146)list) (h:?143146)
          (t:(?143146)list) [3]
  proof
    let h be ?143146;
    let t be (?143146)list;
    assume ~(MEM:?143146->(?143146)list->bool) (x:?143146)
            (t:(?143146)list)
           ==> (DELETE1:?143146->(?143146)list->(?143146)list)
               (x:?143146)
               (t:(?143146)list) =
               (t:(?143146)list) [4];
    (x:?143146) = (h:?143146)
    ==> ~((T:bool) \/
          (MEM:?143146->(?143146)list->bool) (x:?143146)
          (t:(?143146)list))
    ==> (t:(?143146)list) =
        (CONS:?143146->(?143146)list->(?143146)list) (h:?143146)
        (t:(?143146)list) [5]
    proof
      assume (x:?143146) = (h:?143146) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; CONS_11]),4,6;
    ~((x:?143146) = (h:?143146))
    ==> ~((F:bool) \/
          (MEM:?143146->(?143146)list->bool) (x:?143146)
          (t:(?143146)list))
    ==> (CONS:?143146->(?143146)list->(?143146)list) (h:?143146)
        ((DELETE1:?143146->(?143146)list->(?143146)list) (x:?143146)
        (t:(?143146)list)) =
        (CONS:?143146->(?143146)list->(?143146)list) (h:?143146)
        (t:(?143146)list) [7]
    proof
      assume ~((x:?143146) = (h:?143146)) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL; CONS_11]),4,8;
    ~((x:?143146) = (h:?143146) \/
      (MEM:?143146->(?143146)list->bool) (x:?143146) (t:(?143146)list))
    ==> (if (x:?143146) = (h:?143146)
         then (t:(?143146)list)
         else (CONS:?143146->(?143146)list->(?143146)list) (h:?143146)
              ((DELETE1:?143146->(?143146)list->(?143146)list)
               (x:?143146)
              (t:(?143146)list))) =
        (CONS:?143146->(?143146)list->(?143146)list) (h:?143146)
        (t:(?143146)list) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; DELETE1]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let DELETE1_APPEND = Miz3_inline.prove
  (`!x l1 l2. DELETE1 x (APPEND l1 l2) =
              if MEM x l1 then APPEND (DELETE1 x l1) l2
                          else APPEND l1 (DELETE1 x l2)`,
   ("@binding:Permutation/morelist.ml:73:4:DELETE1_APPEND:0", {miz|!(x:?143187) (l1:(?143187)list) (l2:(?143187)list).
    (DELETE1:?143187->(?143187)list->(?143187)list) (x:?143187)
    ((APPEND:(?143187)list->(?143187)list->(?143187)list)
     (l1:(?143187)list)
    (l2:(?143187)list)) =
    (if (MEM:?143187->(?143187)list->bool) (x:?143187)
        (l1:(?143187)list)
     then (APPEND:(?143187)list->(?143187)list->(?143187)list)
          ((DELETE1:?143187->(?143187)list->(?143187)list) (x:?143187)
          (l1:(?143187)list))
          (l2:(?143187)list)
     else (APPEND:(?143187)list->(?143187)list->(?143187)list)
          (l1:(?143187)list)
          ((DELETE1:?143187->(?143187)list->(?143187)list) (x:?143187)
          (l2:(?143187)list))) [1]
proof
  let x be ?143187;
  !(l2:(?143187)list).
      (DELETE1:?143187->(?143187)list->(?143187)list) (x:?143187)
      ((APPEND:(?143187)list->(?143187)list->(?143187)list) []
      (l2:(?143187)list)) =
      (if (MEM:?143187->(?143187)list->bool) (x:?143187) []
       then (APPEND:(?143187)list->(?143187)list->(?143187)list)
            ((DELETE1:?143187->(?143187)list->(?143187)list)
             (x:?143187)
            [])
            (l2:(?143187)list)
       else (APPEND:(?143187)list->(?143187)list->(?143187)list) []
            ((DELETE1:?143187->(?143187)list->(?143187)list)
             (x:?143187)
            (l2:(?143187)list))) [2]
    by REWRITE_TAC [APPEND; DELETE1; MEM];
  !(h:?143187) (t:(?143187)list).
      (!(l2:(?143187)list).
           (DELETE1:?143187->(?143187)list->(?143187)list) (x:?143187)
           ((APPEND:(?143187)list->(?143187)list->(?143187)list)
            (t:(?143187)list)
           (l2:(?143187)list)) =
           (if (MEM:?143187->(?143187)list->bool) (x:?143187)
               (t:(?143187)list)
            then (APPEND:(?143187)list->(?143187)list->(?143187)list)
                 ((DELETE1:?143187->(?143187)list->(?143187)list)
                  (x:?143187)
                 (t:(?143187)list))
                 (l2:(?143187)list)
            else (APPEND:(?143187)list->(?143187)list->(?143187)list)
                 (t:(?143187)list)
                 ((DELETE1:?143187->(?143187)list->(?143187)list)
                  (x:?143187)
                 (l2:(?143187)list))))
      ==> (!(l2:(?143187)list).
               (DELETE1:?143187->(?143187)list->(?143187)list)
               (x:?143187)
               ((APPEND:(?143187)list->(?143187)list->(?143187)list)
                ((CONS:?143187->(?143187)list->(?143187)list)
                 (h:?143187)
                (t:(?143187)list))
               (l2:(?143187)list)) =
               (if (MEM:?143187->(?143187)list->bool) (x:?143187)
                   ((CONS:?143187->(?143187)list->(?143187)list)
                    (h:?143187)
                   (t:(?143187)list))
                then (APPEND:(?143187)list->(?143187)list->(?143187)list)
                     ((DELETE1:?143187->(?143187)list->(?143187)list)
                      (x:?143187)
                     ((CONS:?143187->(?143187)list->(?143187)list)
                      (h:?143187)
                     (t:(?143187)list)))
                     (l2:(?143187)list)
                else (APPEND:(?143187)list->(?143187)list->(?143187)list)
                     ((CONS:?143187->(?143187)list->(?143187)list)
                      (h:?143187)
                     (t:(?143187)list))
                     ((DELETE1:?143187->(?143187)list->(?143187)list)
                      (x:?143187)
                     (l2:(?143187)list)))) [3]
  proof
    let h be ?143187;
    let t be (?143187)list;
    assume !(l2:(?143187)list).
               (DELETE1:?143187->(?143187)list->(?143187)list)
               (x:?143187)
               ((APPEND:(?143187)list->(?143187)list->(?143187)list)
                (t:(?143187)list)
               (l2:(?143187)list)) =
               (if (MEM:?143187->(?143187)list->bool) (x:?143187)
                   (t:(?143187)list)
                then (APPEND:(?143187)list->(?143187)list->(?143187)list)
                     ((DELETE1:?143187->(?143187)list->(?143187)list)
                      (x:?143187)
                     (t:(?143187)list))
                     (l2:(?143187)list)
                else (APPEND:(?143187)list->(?143187)list->(?143187)list)
                     (t:(?143187)list)
                     ((DELETE1:?143187->(?143187)list->(?143187)list)
                      (x:?143187)
                     (l2:(?143187)list))) [4];
    !(l2:(?143187)list).
        (if (x:?143187) = (h:?143187)
         then (APPEND:(?143187)list->(?143187)list->(?143187)list)
              (t:(?143187)list)
              (l2:(?143187)list)
         else (CONS:?143187->(?143187)list->(?143187)list) (h:?143187)
              ((DELETE1:?143187->(?143187)list->(?143187)list)
               (x:?143187)
              ((APPEND:(?143187)list->(?143187)list->(?143187)list)
               (t:(?143187)list)
              (l2:(?143187)list)))) =
        (if (x:?143187) = (h:?143187) \/
            (MEM:?143187->(?143187)list->bool) (x:?143187)
            (t:(?143187)list)
         then (APPEND:(?143187)list->(?143187)list->(?143187)list)
              (if (x:?143187) = (h:?143187)
               then (t:(?143187)list)
               else (CONS:?143187->(?143187)list->(?143187)list)
                    (h:?143187)
                    ((DELETE1:?143187->(?143187)list->(?143187)list)
                     (x:?143187)
                    (t:(?143187)list)))
              (l2:(?143187)list)
         else (CONS:?143187->(?143187)list->(?143187)list) (h:?143187)
              ((APPEND:(?143187)list->(?143187)list->(?143187)list)
               (t:(?143187)list)
              ((DELETE1:?143187->(?143187)list->(?143187)list)
               (x:?143187)
              (l2:(?143187)list)))) [5]
    proof
      let l2 be (?143187)list;
      (x:?143187) = (h:?143187)
      ==> (APPEND:(?143187)list->(?143187)list->(?143187)list)
          (t:(?143187)list)
          (l2:(?143187)list) =
          (if (T:bool) \/
              (MEM:?143187->(?143187)list->bool) (x:?143187)
              (t:(?143187)list)
           then (APPEND:(?143187)list->(?143187)list->(?143187)list)
                (if (T:bool)
                 then (t:(?143187)list)
                 else (CONS:?143187->(?143187)list->(?143187)list)
                      (h:?143187)
                      ((DELETE1:?143187->(?143187)list->(?143187)list)
                       (x:?143187)
                      (t:(?143187)list)))
                (l2:(?143187)list)
           else (CONS:?143187->(?143187)list->(?143187)list)
                (h:?143187)
                ((APPEND:(?143187)list->(?143187)list->(?143187)list)
                 (t:(?143187)list)
                ((DELETE1:?143187->(?143187)list->(?143187)list)
                 (x:?143187)
                (l2:(?143187)list)))) [6]
      proof
        assume (x:?143187) = (h:?143187) [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MEM; APPEND]),4,7;
      ~((x:?143187) = (h:?143187))
      ==> (CONS:?143187->(?143187)list->(?143187)list) (h:?143187)
          ((DELETE1:?143187->(?143187)list->(?143187)list) (x:?143187)
          ((APPEND:(?143187)list->(?143187)list->(?143187)list)
           (t:(?143187)list)
          (l2:(?143187)list))) =
          (if (F:bool) \/
              (MEM:?143187->(?143187)list->bool) (x:?143187)
              (t:(?143187)list)
           then (APPEND:(?143187)list->(?143187)list->(?143187)list)
                (if (F:bool)
                 then (t:(?143187)list)
                 else (CONS:?143187->(?143187)list->(?143187)list)
                      (h:?143187)
                      ((DELETE1:?143187->(?143187)list->(?143187)list)
                       (x:?143187)
                      (t:(?143187)list)))
                (l2:(?143187)list)
           else (CONS:?143187->(?143187)list->(?143187)list)
                (h:?143187)
                ((APPEND:(?143187)list->(?143187)list->(?143187)list)
                 (t:(?143187)list)
                ((DELETE1:?143187->(?143187)list->(?143187)list)
                 (x:?143187)
                (l2:(?143187)list)))) [8]
      proof
        assume ~((x:?143187) = (h:?143187)) [9];
        (MEM:?143187->(?143187)list->bool) (x:?143187)
        (t:(?143187)list)
        ==> (CONS:?143187->(?143187)list->(?143187)list) (h:?143187)
            ((APPEND:(?143187)list->(?143187)list->(?143187)list)
             ((DELETE1:?143187->(?143187)list->(?143187)list)
              (x:?143187)
             (t:(?143187)list))
            (l2:(?143187)list)) =
            (if (T:bool)
             then (CONS:?143187->(?143187)list->(?143187)list)
                  (h:?143187)
                  ((APPEND:(?143187)list->(?143187)list->(?143187)list)
                   ((DELETE1:?143187->(?143187)list->(?143187)list)
                    (x:?143187)
                   (t:(?143187)list))
                  (l2:(?143187)list))
             else (CONS:?143187->(?143187)list->(?143187)list)
                  (h:?143187)
                  ((APPEND:(?143187)list->(?143187)list->(?143187)list)
                   (t:(?143187)list)
                  ((DELETE1:?143187->(?143187)list->(?143187)list)
                   (x:?143187)
                  (l2:(?143187)list)))) [10]
        proof
          assume (MEM:?143187->(?143187)list->bool) (x:?143187)
                 (t:(?143187)list) [11];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,9,11;
        ~(MEM:?143187->(?143187)list->bool) (x:?143187)
         (t:(?143187)list)
        ==> (CONS:?143187->(?143187)list->(?143187)list) (h:?143187)
            ((APPEND:(?143187)list->(?143187)list->(?143187)list)
             (t:(?143187)list)
            ((DELETE1:?143187->(?143187)list->(?143187)list)
             (x:?143187)
            (l2:(?143187)list))) =
            (if (F:bool)
             then (CONS:?143187->(?143187)list->(?143187)list)
                  (h:?143187)
                  ((APPEND:(?143187)list->(?143187)list->(?143187)list)
                   ((DELETE1:?143187->(?143187)list->(?143187)list)
                    (x:?143187)
                   (t:(?143187)list))
                  (l2:(?143187)list))
             else (CONS:?143187->(?143187)list->(?143187)list)
                  (h:?143187)
                  ((APPEND:(?143187)list->(?143187)list->(?143187)list)
                   (t:(?143187)list)
                  ((DELETE1:?143187->(?143187)list->(?143187)list)
                   (x:?143187)
                  (l2:(?143187)list)))) [12]
        proof
          assume ~(MEM:?143187->(?143187)list->bool) (x:?143187)
                  (t:(?143187)list) [13];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,9,13;
        (CONS:?143187->(?143187)list->(?143187)list) (h:?143187)
        (if (MEM:?143187->(?143187)list->bool) (x:?143187)
            (t:(?143187)list)
         then (APPEND:(?143187)list->(?143187)list->(?143187)list)
              ((DELETE1:?143187->(?143187)list->(?143187)list)
               (x:?143187)
              (t:(?143187)list))
              (l2:(?143187)list)
         else (APPEND:(?143187)list->(?143187)list->(?143187)list)
              (t:(?143187)list)
              ((DELETE1:?143187->(?143187)list->(?143187)list)
               (x:?143187)
              (l2:(?143187)list))) =
        (if (MEM:?143187->(?143187)list->bool) (x:?143187)
            (t:(?143187)list)
         then (CONS:?143187->(?143187)list->(?143187)list) (h:?143187)
              ((APPEND:(?143187)list->(?143187)list->(?143187)list)
               ((DELETE1:?143187->(?143187)list->(?143187)list)
                (x:?143187)
               (t:(?143187)list))
              (l2:(?143187)list))
         else (CONS:?143187->(?143187)list->(?143187)list) (h:?143187)
              ((APPEND:(?143187)list->(?143187)list->(?143187)list)
               (t:(?143187)list)
              ((DELETE1:?143187->(?143187)list->(?143187)list)
               (x:?143187)
              (l2:(?143187)list)))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,9,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MEM; APPEND]),4,9,14;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [APPEND; DELETE1; MEM]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let FILTER_DELETE1 = Miz3_inline.prove
  (`!P x l. FILTER P (DELETE1 x l) =
            if P x then DELETE1 x (FILTER P l) else FILTER P l`,
   ("@binding:Permutation/morelist.ml:81:4:FILTER_DELETE1:0", {miz|!(P:?143224->bool) (x:?143224) (l:(?143224)list).
    (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
    (P:?143224->bool)
    ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
    (l:(?143224)list)) =
    (if (P:?143224->bool) (x:?143224)
     then (DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          (l:(?143224)list))
     else (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          (l:(?143224)list)) [1]
proof
  let P be ?143224->bool;
  !(x:?143224) (l:(?143224)list).
      (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
      (P:?143224->bool)
      ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
      (l:(?143224)list)) =
      (if (P:?143224->bool) (x:?143224)
       then (DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
            ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
             (P:?143224->bool)
            (l:(?143224)list))
       else (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
            (P:?143224->bool)
            (l:(?143224)list)) [2]
  proof
    let x be ?143224;
    (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
    (P:?143224->bool)
    ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224) []) =
    (if (P:?143224->bool) (x:?143224)
     then (DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          [])
     else (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          []) [3]
      by REPEAT (then_ (REWRITE_TAC [DELETE1; FILTER]) COND_CASES_TAC);
    !(h:?143224) (t:(?143224)list).
        (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
        (P:?143224->bool)
        ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
        (t:(?143224)list)) =
        (if (P:?143224->bool) (x:?143224)
         then (DELETE1:?143224->(?143224)list->(?143224)list)
              (x:?143224)
              ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
               (P:?143224->bool)
              (t:(?143224)list))
         else (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
              (P:?143224->bool)
              (t:(?143224)list))
        ==> (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
            (P:?143224->bool)
            ((DELETE1:?143224->(?143224)list->(?143224)list)
             (x:?143224)
            ((CONS:?143224->(?143224)list->(?143224)list) (h:?143224)
            (t:(?143224)list))) =
            (if (P:?143224->bool) (x:?143224)
             then (DELETE1:?143224->(?143224)list->(?143224)list)
                  (x:?143224)
                  ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
                   (P:?143224->bool)
                  ((CONS:?143224->(?143224)list->(?143224)list)
                   (h:?143224)
                  (t:(?143224)list)))
             else (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
                  (P:?143224->bool)
                  ((CONS:?143224->(?143224)list->(?143224)list)
                   (h:?143224)
                  (t:(?143224)list))) [4]
    proof
      let h be ?143224;
      let t be (?143224)list;
      assume (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
             (P:?143224->bool)
             ((DELETE1:?143224->(?143224)list->(?143224)list)
              (x:?143224)
             (t:(?143224)list)) =
             (if (P:?143224->bool) (x:?143224)
              then (DELETE1:?143224->(?143224)list->(?143224)list)
                   (x:?143224)
                   ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
                    (P:?143224->bool)
                   (t:(?143224)list))
              else (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
                   (P:?143224->bool)
                   (t:(?143224)list)) [5];
      ~((x:?143224) = (h:?143224))
      ==> (P:?143224->bool) (h:?143224)
      ==> (P:?143224->bool) (x:?143224)
      ==> (x:?143224) = (h:?143224)
      ==> (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          (t:(?143224)list) =
          (CONS:?143224->(?143224)list->(?143224)list) (h:?143224)
          ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          (t:(?143224)list))) [6]
      proof
        assume ~((x:?143224) = (h:?143224)) [7];
        assume (P:?143224->bool) (h:?143224) [8];
        assume (P:?143224->bool) (x:?143224) [9];
        assume (x:?143224) = (h:?143224) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,10,9,8,7;
      ~(P:?143224->bool) (h:?143224)
      ==> (P:?143224->bool) (x:?143224)
      ==> (x:?143224) = (h:?143224)
      ==> (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          (t:(?143224)list) =
          (DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          (t:(?143224)list)) [11]
      proof
        assume ~(P:?143224->bool) (h:?143224) [12];
        assume (P:?143224->bool) (x:?143224) [13];
        assume (x:?143224) = (h:?143224) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,14,13,12;
      (P:?143224->bool) (h:?143224)
      ==> ~(P:?143224->bool) (x:?143224)
      ==> (x:?143224) = (h:?143224)
      ==> (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          (t:(?143224)list) =
          (CONS:?143224->(?143224)list->(?143224)list) (h:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          (t:(?143224)list)) [15]
      proof
        assume (P:?143224->bool) (h:?143224) [16];
        assume ~(P:?143224->bool) (x:?143224) [17];
        assume (x:?143224) = (h:?143224) [18];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,18,17,16;
      (x:?143224) = (h:?143224)
      ==> (P:?143224->bool) (x:?143224)
      ==> (P:?143224->bool) (h:?143224)
      ==> ~((x:?143224) = (h:?143224))
      ==> (CONS:?143224->(?143224)list->(?143224)list) (h:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          (t:(?143224)list))) =
          (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          (t:(?143224)list) [19]
      proof
        assume (x:?143224) = (h:?143224) [20];
        assume (P:?143224->bool) (x:?143224) [21];
        assume (P:?143224->bool) (h:?143224) [22];
        assume ~((x:?143224) = (h:?143224)) [23];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,23,22,21,20;
      ~((x:?143224) = (h:?143224))
      ==> (P:?143224->bool) (x:?143224)
      ==> (P:?143224->bool) (h:?143224)
      ==> ~((x:?143224) = (h:?143224))
      ==> (CONS:?143224->(?143224)list->(?143224)list) (h:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          (t:(?143224)list))) =
          (CONS:?143224->(?143224)list->(?143224)list) (h:?143224)
          ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          (t:(?143224)list))) [24]
      proof
        assume ~((x:?143224) = (h:?143224)) [25];
        assume (P:?143224->bool) (x:?143224) [26];
        assume (P:?143224->bool) (h:?143224) [27];
        assume ~((x:?143224) = (h:?143224)) [28];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,28,27,26,28;
      ~(P:?143224->bool) (x:?143224)
      ==> (P:?143224->bool) (h:?143224)
      ==> ~((x:?143224) = (h:?143224))
      ==> (CONS:?143224->(?143224)list->(?143224)list) (h:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          (t:(?143224)list))) =
          (CONS:?143224->(?143224)list->(?143224)list) (h:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          (t:(?143224)list)) [29]
      proof
        assume ~(P:?143224->bool) (x:?143224) [30];
        assume (P:?143224->bool) (h:?143224) [31];
        assume ~((x:?143224) = (h:?143224)) [32];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,32,31,30;
      (P:?143224->bool) (x:?143224)
      ==> ~(P:?143224->bool) (h:?143224)
      ==> ~((x:?143224) = (h:?143224))
      ==> (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          (t:(?143224)list)) =
          (DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          ((FILTER:(?143224->bool)->(?143224)list->(?143224)list)
           (P:?143224->bool)
          (t:(?143224)list)) [33]
      proof
        assume (P:?143224->bool) (x:?143224) [34];
        assume ~(P:?143224->bool) (h:?143224) [35];
        assume ~((x:?143224) = (h:?143224)) [36];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,36,35,34;
      ~(P:?143224->bool) (x:?143224)
      ==> ~(P:?143224->bool) (h:?143224)
      ==> ~((x:?143224) = (h:?143224))
      ==> (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          ((DELETE1:?143224->(?143224)list->(?143224)list) (x:?143224)
          (t:(?143224)list)) =
          (FILTER:(?143224->bool)->(?143224)list->(?143224)list)
          (P:?143224->bool)
          (t:(?143224)list) [37]
      proof
        assume ~(P:?143224->bool) (x:?143224) [38];
        assume ~(P:?143224->bool) (h:?143224) [39];
        assume ~((x:?143224) = (h:?143224)) [40];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,40,39,38;
    qed
      by MIZ3_HOL_BRANCHES [""] 8 (REPEAT (then_ (REWRITE_TAC [DELETE1; FILTER]) COND_CASES_TAC)),5,6,11,15,19,24,29,33,37;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let LENGTH_DELETE1 = Miz3_inline.prove
  (`!l x:A. LENGTH (DELETE1 x l) =
            if MEM x l then PRE (LENGTH l) else LENGTH l`,
   ("@binding:Permutation/morelist.ml:88:4:LENGTH_DELETE1:0", {miz|!(l:(A)list) (x:A).
    (LENGTH:(A)list->num)
    ((DELETE1:A->(A)list->(A)list) (x:A) (l:(A)list)) =
    (if (MEM:A->(A)list->bool) (x:A) (l:(A)list)
     then (PRE:num->num) ((LENGTH:(A)list->num) (l:(A)list))
     else (LENGTH:(A)list->num) (l:(A)list)) [1]
proof
  !(x:A).
      (LENGTH:(A)list->num) ((DELETE1:A->(A)list->(A)list) (x:A) []) =
      (if (MEM:A->(A)list->bool) (x:A) []
       then (PRE:num->num) ((LENGTH:(A)list->num) [])
       else (LENGTH:(A)list->num) []) [2]
    by REWRITE_TAC [MEM; LENGTH; DELETE1];
  !(h:A) (t:(A)list).
      (!(x:A).
           (LENGTH:(A)list->num)
           ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) =
           (if (MEM:A->(A)list->bool) (x:A) (t:(A)list)
            then (PRE:num->num) ((LENGTH:(A)list->num) (t:(A)list))
            else (LENGTH:(A)list->num) (t:(A)list)))
      ==> (!(x:A).
               (LENGTH:(A)list->num)
               ((DELETE1:A->(A)list->(A)list) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
               (if (MEM:A->(A)list->bool) (x:A)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                then (PRE:num->num)
                     ((LENGTH:(A)list->num)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                else (LENGTH:(A)list->num)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(x:A).
               (LENGTH:(A)list->num)
               ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) =
               (if (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                then (PRE:num->num) ((LENGTH:(A)list->num) (t:(A)list))
                else (LENGTH:(A)list->num) (t:(A)list)) [4];
    !(x:A).
        (LENGTH:(A)list->num)
        (if (x:A) = (h:A)
         then (t:(A)list)
         else (CONS:A->(A)list->(A)list) (h:A)
              ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))) =
        (if (x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)
         then (PRE:num->num)
              ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)))
         else (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))) [5]
    proof
      let x be A;
      (x:A) = (h:A)
      ==> (LENGTH:(A)list->num) (t:(A)list) =
          (if (T:bool) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)
           then (PRE:num->num)
                ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)))
           else (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))) [6]
      proof
        assume (x:A) = (h:A) [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PRE; LENGTH]),4,7;
      ~((x:A) = (h:A))
      ==> (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A)
          ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))) =
          (if (F:bool) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)
           then (PRE:num->num)
                ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)))
           else (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))) [8]
      proof
        assume ~((x:A) = (h:A)) [9];
        (MEM:A->(A)list->bool) (x:A) (t:(A)list)
        ==> (SUC:num->num)
            ((PRE:num->num) ((LENGTH:(A)list->num) (t:(A)list))) =
            (if (T:bool)
             then (LENGTH:(A)list->num) (t:(A)list)
             else (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))) [10]
        proof
          assume (MEM:A->(A)list->bool) (x:A) (t:(A)list) [11];
          ~((t:(A)list) = []) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MEM]),4,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "SUC (PRE n)=n <=> ~(n=0)"); LENGTH_EQ_NIL]),4,9,11,12;
        ~(MEM:A->(A)list->bool) (x:A) (t:(A)list)
        ==> (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) =
            (if (F:bool)
             then (LENGTH:(A)list->num) (t:(A)list)
             else (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))) [13]
        proof
          assume ~(MEM:A->(A)list->bool) (x:A) (t:(A)list) [14];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC
  [ARITH_RULE (parse_term "SUC (PRE n)=n <=> ~(n=0)"); LENGTH_EQ_NIL]),4,9,14;
        (SUC:num->num)
        (if (MEM:A->(A)list->bool) (x:A) (t:(A)list)
         then (PRE:num->num) ((LENGTH:(A)list->num) (t:(A)list))
         else (LENGTH:(A)list->num) (t:(A)list)) =
        (if (MEM:A->(A)list->bool) (x:A) (t:(A)list)
         then (LENGTH:(A)list->num) (t:(A)list)
         else (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,9,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [PRE; LENGTH]),4,9,15;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; LENGTH; DELETE1]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MEM_DELETE1_MEM_IMP = Miz3_inline.prove
  (`!h t x. MEM x (DELETE1 h t) ==> MEM x t`,
   ("@binding:Permutation/morelist.ml:96:4:MEM_DELETE1_MEM_IMP:0", {miz|!(h:?143288) (t:(?143288)list) (x:?143288).
    (MEM:?143288->(?143288)list->bool) (x:?143288)
    ((DELETE1:?143288->(?143288)list->(?143288)list) (h:?143288)
    (t:(?143288)list))
    ==> (MEM:?143288->(?143288)list->bool) (x:?143288)
        (t:(?143288)list) [1]
proof
  let h be ?143288;
  !(x:?143288).
      (MEM:?143288->(?143288)list->bool) (x:?143288)
      ((DELETE1:?143288->(?143288)list->(?143288)list) (h:?143288) [])
      ==> (MEM:?143288->(?143288)list->bool) (x:?143288) [] [2]
  proof
    let x be ?143288;
  qed by REWRITE_TAC [MEM; DELETE1];
  !(h':?143288) (t:(?143288)list).
      (!(x:?143288).
           (MEM:?143288->(?143288)list->bool) (x:?143288)
           ((DELETE1:?143288->(?143288)list->(?143288)list) (h:?143288)
           (t:(?143288)list))
           ==> (MEM:?143288->(?143288)list->bool) (x:?143288)
               (t:(?143288)list))
      ==> (!(x:?143288).
               (MEM:?143288->(?143288)list->bool) (x:?143288)
               ((DELETE1:?143288->(?143288)list->(?143288)list)
                (h:?143288)
               ((CONS:?143288->(?143288)list->(?143288)list)
                (h':?143288)
               (t:(?143288)list)))
               ==> (MEM:?143288->(?143288)list->bool) (x:?143288)
                   ((CONS:?143288->(?143288)list->(?143288)list)
                    (h':?143288)
                   (t:(?143288)list))) [3]
  proof
    let h' be ?143288;
    let t be (?143288)list;
    assume !(x:?143288).
               (MEM:?143288->(?143288)list->bool) (x:?143288)
               ((DELETE1:?143288->(?143288)list->(?143288)list)
                (h:?143288)
               (t:(?143288)list))
               ==> (MEM:?143288->(?143288)list->bool) (x:?143288)
                   (t:(?143288)list) [4];
    !(x:?143288).
        (MEM:?143288->(?143288)list->bool) (x:?143288)
        ((DELETE1:?143288->(?143288)list->(?143288)list) (h:?143288)
        ((CONS:?143288->(?143288)list->(?143288)list) (h':?143288)
        (t:(?143288)list)))
        ==> (MEM:?143288->(?143288)list->bool) (x:?143288)
            ((CONS:?143288->(?143288)list->(?143288)list) (h':?143288)
            (t:(?143288)list)) [5]
    proof
      let x be ?143288;
      (h:?143288) = (h':?143288)
      ==> (MEM:?143288->(?143288)list->bool) (x:?143288)
          (t:(?143288)list)
      ==> (x:?143288) = (h':?143288) \/
          (MEM:?143288->(?143288)list->bool) (x:?143288)
          (t:(?143288)list) [6]
      proof
        assume (h:?143288) = (h':?143288) [7];
        (MEM:?143288->(?143288)list->bool) (x:?143288)
        (t:(?143288)list)
        ==> (x:?143288) = (h':?143288) \/
            (MEM:?143288->(?143288)list->bool) (x:?143288)
            (t:(?143288)list) [8]
        proof
          assume (MEM:?143288->(?143288)list->bool) (x:?143288)
                 (t:(?143288)list) [9];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),4,7,9;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM]),4,7,8;
      ~((h:?143288) = (h':?143288))
      ==> (MEM:?143288->(?143288)list->bool) (x:?143288)
          ((CONS:?143288->(?143288)list->(?143288)list) (h':?143288)
          ((DELETE1:?143288->(?143288)list->(?143288)list) (h:?143288)
          (t:(?143288)list)))
      ==> (x:?143288) = (h':?143288) \/
          (MEM:?143288->(?143288)list->bool) (x:?143288)
          (t:(?143288)list) [10]
      proof
        assume ~((h:?143288) = (h':?143288)) [11];
        (x:?143288) = (h':?143288)
        ==> (x:?143288) = (h':?143288) \/
            (MEM:?143288->(?143288)list->bool) (x:?143288)
            (t:(?143288)list) [12]
        proof
          assume (x:?143288) = (h':?143288) [13];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),4,11,13;
        (MEM:?143288->(?143288)list->bool) (x:?143288)
        ((DELETE1:?143288->(?143288)list->(?143288)list) (h:?143288)
        (t:(?143288)list))
        ==> (x:?143288) = (h':?143288) \/
            (MEM:?143288->(?143288)list->bool) (x:?143288)
            (t:(?143288)list) [14]
        proof
          assume (MEM:?143288->(?143288)list->bool) (x:?143288)
                 ((DELETE1:?143288->(?143288)list->(?143288)list)
                  (h:?143288)
                 (t:(?143288)list)) [15];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),4,11,15;
        (x:?143288) = (h':?143288) \/
        (MEM:?143288->(?143288)list->bool) (x:?143288)
        ((DELETE1:?143288->(?143288)list->(?143288)list) (h:?143288)
        (t:(?143288)list))
        ==> (x:?143288) = (h':?143288) \/
            (MEM:?143288->(?143288)list->bool) (x:?143288)
            (t:(?143288)list) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),4,11,12,14;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM]),4,11,16;
      (MEM:?143288->(?143288)list->bool) (x:?143288)
      (if (h:?143288) = (h':?143288)
       then (t:(?143288)list)
       else (CONS:?143288->(?143288)list->(?143288)list) (h':?143288)
            ((DELETE1:?143288->(?143288)list->(?143288)list)
             (h:?143288)
            (t:(?143288)list)))
      ==> (x:?143288) = (h':?143288) \/
          (MEM:?143288->(?143288)list->bool) (x:?143288)
          (t:(?143288)list) [17]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,6,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; DELETE1]),4,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let NOT_MEM_DELETE1 = Miz3_inline.prove
  (`!t h x. ~MEM x t ==> ~MEM x (DELETE1 h t)`,
   ("@binding:Permutation/morelist.ml:102:4:NOT_MEM_DELETE1:0", {miz|!(t:(?143314)list) (h:?143314) (x:?143314).
    ~(MEM:?143314->(?143314)list->bool) (x:?143314) (t:(?143314)list)
    ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
         ((DELETE1:?143314->(?143314)list->(?143314)list) (h:?143314)
         (t:(?143314)list)) [1]
proof
  !(h:?143314) (x:?143314).
      ~(MEM:?143314->(?143314)list->bool) (x:?143314) []
      ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
           ((DELETE1:?143314->(?143314)list->(?143314)list) (h:?143314)
           []) [2]
  proof
    let h be ?143314;
    !(x:?143314).
        ~(MEM:?143314->(?143314)list->bool) (x:?143314) []
        ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
             ((DELETE1:?143314->(?143314)list->(?143314)list)
              (h:?143314)
             []) [3]
    proof
      let x be ?143314;
    qed by REWRITE_TAC [MEM; DELETE1];
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
  !(h:?143314) (t:(?143314)list).
      (!(h:?143314) (x:?143314).
           ~(MEM:?143314->(?143314)list->bool) (x:?143314)
            (t:(?143314)list)
           ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
                ((DELETE1:?143314->(?143314)list->(?143314)list)
                 (h:?143314)
                (t:(?143314)list)))
      ==> (!(h':?143314) (x:?143314).
               ~(MEM:?143314->(?143314)list->bool) (x:?143314)
                ((CONS:?143314->(?143314)list->(?143314)list)
                 (h:?143314)
                (t:(?143314)list))
               ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
                    ((DELETE1:?143314->(?143314)list->(?143314)list)
                     (h':?143314)
                    ((CONS:?143314->(?143314)list->(?143314)list)
                     (h:?143314)
                    (t:(?143314)list)))) [4]
  proof
    let h be ?143314;
    let t be (?143314)list;
    assume !(h:?143314) (x:?143314).
               ~(MEM:?143314->(?143314)list->bool) (x:?143314)
                (t:(?143314)list)
               ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
                    ((DELETE1:?143314->(?143314)list->(?143314)list)
                     (h:?143314)
                    (t:(?143314)list)) [5];
    !(h':?143314) (x:?143314).
        ~(MEM:?143314->(?143314)list->bool) (x:?143314)
         ((CONS:?143314->(?143314)list->(?143314)list) (h:?143314)
         (t:(?143314)list))
        ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
             ((DELETE1:?143314->(?143314)list->(?143314)list)
              (h':?143314)
             ((CONS:?143314->(?143314)list->(?143314)list) (h:?143314)
             (t:(?143314)list))) [6]
    proof
      let h' be ?143314;
      !(x:?143314).
          ~(MEM:?143314->(?143314)list->bool) (x:?143314)
           ((CONS:?143314->(?143314)list->(?143314)list) (h:?143314)
           (t:(?143314)list))
          ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
               ((DELETE1:?143314->(?143314)list->(?143314)list)
                (h':?143314)
               ((CONS:?143314->(?143314)list->(?143314)list)
                (h:?143314)
               (t:(?143314)list))) [7]
      proof
        let x be ?143314;
        (h':?143314) = (h:?143314)
        ==> ~((x:?143314) = (h:?143314) \/
              (MEM:?143314->(?143314)list->bool) (x:?143314)
              (t:(?143314)list))
        ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
             (t:(?143314)list) [8]
        proof
          assume (h':?143314) = (h:?143314) [9];
          ~((x:?143314) = (h:?143314)) /\
          ~(MEM:?143314->(?143314)list->bool) (x:?143314)
           (t:(?143314)list)
          ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
               (t:(?143314)list) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (STRIP_TAC),5,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM; DE_MORGAN_THM]),5,9,10;
        ~((h':?143314) = (h:?143314))
        ==> ~((x:?143314) = (h:?143314) \/
              (MEM:?143314->(?143314)list->bool) (x:?143314)
              (t:(?143314)list))
        ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
             ((CONS:?143314->(?143314)list->(?143314)list) (h:?143314)
             ((DELETE1:?143314->(?143314)list->(?143314)list)
              (h':?143314)
             (t:(?143314)list))) [11]
        proof
          assume ~((h':?143314) = (h:?143314)) [12];
          ~(MEM:?143314->(?143314)list->bool) (x:?143314)
           (t:(?143314)list)
          ==> ~((x:?143314) = (h:?143314))
          ==> ~((x:?143314) = (h:?143314)) /\
              ~(MEM:?143314->(?143314)list->bool) (x:?143314)
               ((DELETE1:?143314->(?143314)list->(?143314)list)
                (h':?143314)
               (t:(?143314)list)) [13]
          proof
            assume ~(MEM:?143314->(?143314)list->bool) (x:?143314)
                    (t:(?143314)list) [14];
            assume ~((x:?143314) = (h:?143314)) [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),5,12,15,14;
          ~((x:?143314) = (h:?143314)) /\
          ~(MEM:?143314->(?143314)list->bool) (x:?143314)
           (t:(?143314)list)
          ==> ~((x:?143314) = (h:?143314)) /\
              ~(MEM:?143314->(?143314)list->bool) (x:?143314)
               ((DELETE1:?143314->(?143314)list->(?143314)list)
                (h':?143314)
               (t:(?143314)list)) [16]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM; DE_MORGAN_THM]),5,12,16;
        ~((x:?143314) = (h:?143314) \/
          (MEM:?143314->(?143314)list->bool) (x:?143314)
          (t:(?143314)list))
        ==> ~(MEM:?143314->(?143314)list->bool) (x:?143314)
             (if (h':?143314) = (h:?143314)
              then (t:(?143314)list)
              else (CONS:?143314->(?143314)list->(?143314)list)
                   (h:?143314)
                   ((DELETE1:?143314->(?143314)list->(?143314)list)
                    (h':?143314)
                   (t:(?143314)list))) [17]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,8,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; DELETE1]),5,17;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,4;
|miz}));;

let MEM_DELETE1 = Miz3_inline.prove
  (`!l x y:A. MEM x l /\ ~(x = y) ==> MEM x (DELETE1 y l)`,
   ("@binding:Permutation/morelist.ml:109:4:MEM_DELETE1:0", {miz|!(l:(A)list) (x:A) (y:A).
    (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\ ~((x:A) = (y:A))
    ==> (MEM:A->(A)list->bool) (x:A)
        ((DELETE1:A->(A)list->(A)list) (y:A) (l:(A)list)) [1]
proof
  !(x:A) (y:A).
      (MEM:A->(A)list->bool) (x:A) [] /\ ~((x:A) = (y:A))
      ==> (MEM:A->(A)list->bool) (x:A)
          ((DELETE1:A->(A)list->(A)list) (y:A) []) [2]
    by REWRITE_TAC [MEM; DELETE1];
  !(h:A) (t:(A)list).
      (!(x:A) (y:A).
           (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\ ~((x:A) = (y:A))
           ==> (MEM:A->(A)list->bool) (x:A)
               ((DELETE1:A->(A)list->(A)list) (y:A) (t:(A)list)))
      ==> (!(x:A) (y:A).
               (MEM:A->(A)list->bool) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
               ~((x:A) = (y:A))
               ==> (MEM:A->(A)list->bool) (x:A)
                   ((DELETE1:A->(A)list->(A)list) (y:A)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(x:A) (y:A).
               (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
               ~((x:A) = (y:A))
               ==> (MEM:A->(A)list->bool) (x:A)
                   ((DELETE1:A->(A)list->(A)list) (y:A) (t:(A)list)) [4];
    !(x:A) (y:A).
        ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
        ~((x:A) = (y:A))
        ==> (MEM:A->(A)list->bool) (x:A)
            (if (y:A) = (h:A)
             then (t:(A)list)
             else (CONS:A->(A)list->(A)list) (h:A)
                  ((DELETE1:A->(A)list->(A)list) (y:A) (t:(A)list))) [5]
    proof
      let x be A;
      !(y:A).
          ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
          ~((x:A) = (y:A))
          ==> (MEM:A->(A)list->bool) (x:A)
              (if (y:A) = (h:A)
               then (t:(A)list)
               else (CONS:A->(A)list->(A)list) (h:A)
                    ((DELETE1:A->(A)list->(A)list) (y:A) (t:(A)list))) [6]
      proof
        let y be A;
        (y:A) = (h:A)
        ==> ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
            ~((x:A) = (y:A))
        ==> (MEM:A->(A)list->bool) (x:A) (t:(A)list) [7]
        proof
          assume (y:A) = (h:A) [8];
          ((x:A) = (y:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
          ~((x:A) = (y:A))
          ==> (MEM:A->(A)list->bool) (x:A) (t:(A)list) [9]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,8;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "h"),4,8,9;
        ~((y:A) = (h:A))
        ==> ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
            ~((x:A) = (y:A))
        ==> (MEM:A->(A)list->bool) (x:A)
            ((CONS:A->(A)list->(A)list) (h:A)
            ((DELETE1:A->(A)list->(A)list) (y:A) (t:(A)list))) [10]
        proof
          assume ~((y:A) = (h:A)) [11];
          ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
          ~((x:A) = (y:A))
          ==> (x:A) = (h:A) \/
              (MEM:A->(A)list->bool) (x:A)
              ((DELETE1:A->(A)list->(A)list) (y:A) (t:(A)list)) [12]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,11;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM]),4,11,12;
      qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,7,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),4,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; DELETE1]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_DELETE1_ALL_IMP = Miz3_inline.prove
  (`!P x l. P x /\ ALL P (DELETE1 x l) ==> ALL P l`,
   ("@binding:Permutation/morelist.ml:116:4:ALL_DELETE1_ALL_IMP:0", {miz|!(P:?143368->bool) (x:?143368) (l:(?143368)list).
    (P:?143368->bool) (x:?143368) /\
    (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
    ((DELETE1:?143368->(?143368)list->(?143368)list) (x:?143368)
    (l:(?143368)list))
    ==> (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
        (l:(?143368)list) [1]
proof
  let P be ?143368->bool;
  !(x:?143368) (l:(?143368)list).
      (P:?143368->bool) (x:?143368) /\
      (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
      ((DELETE1:?143368->(?143368)list->(?143368)list) (x:?143368)
      (l:(?143368)list))
      ==> (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
          (l:(?143368)list) [2]
  proof
    let x be ?143368;
    (P:?143368->bool) (x:?143368) /\
    (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
    ((DELETE1:?143368->(?143368)list->(?143368)list) (x:?143368) [])
    ==> (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool) [] [3]
      by REWRITE_TAC [ALL; DELETE1];
    !(h:?143368) (t:(?143368)list).
        ((P:?143368->bool) (x:?143368) /\
         (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
         ((DELETE1:?143368->(?143368)list->(?143368)list) (x:?143368)
         (t:(?143368)list))
         ==> (ALL:(?143368->bool)->(?143368)list->bool)
             (P:?143368->bool)
             (t:(?143368)list))
        ==> (P:?143368->bool) (x:?143368) /\
            (ALL:(?143368->bool)->(?143368)list->bool)
            (P:?143368->bool)
            ((DELETE1:?143368->(?143368)list->(?143368)list)
             (x:?143368)
            ((CONS:?143368->(?143368)list->(?143368)list) (h:?143368)
            (t:(?143368)list)))
        ==> (ALL:(?143368->bool)->(?143368)list->bool)
            (P:?143368->bool)
            ((CONS:?143368->(?143368)list->(?143368)list) (h:?143368)
            (t:(?143368)list)) [4]
    proof
      let h be ?143368;
      let t be (?143368)list;
      assume (P:?143368->bool) (x:?143368) /\
             (ALL:(?143368->bool)->(?143368)list->bool)
             (P:?143368->bool)
             ((DELETE1:?143368->(?143368)list->(?143368)list)
              (x:?143368)
             (t:(?143368)list))
             ==> (ALL:(?143368->bool)->(?143368)list->bool)
                 (P:?143368->bool)
                 (t:(?143368)list) [5];
      (x:?143368) = (h:?143368)
      ==> (P:?143368->bool) (x:?143368) /\
          (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
          (t:(?143368)list)
      ==> (P:?143368->bool) (h:?143368) /\
          (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
          (t:(?143368)list) [6]
      proof
        assume (x:?143368) = (h:?143368) [7];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ALL]),5,7;
      ~((x:?143368) = (h:?143368))
      ==> (P:?143368->bool) (x:?143368) /\
          (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
          ((CONS:?143368->(?143368)list->(?143368)list) (h:?143368)
          ((DELETE1:?143368->(?143368)list->(?143368)list) (x:?143368)
          (t:(?143368)list)))
      ==> (P:?143368->bool) (h:?143368) /\
          (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
          (t:(?143368)list) [8]
      proof
        assume ~((x:?143368) = (h:?143368)) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ALL]),5,9;
      (P:?143368->bool) (x:?143368) /\
      (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
      (if (x:?143368) = (h:?143368)
       then (t:(?143368)list)
       else (CONS:?143368->(?143368)list->(?143368)list) (h:?143368)
            ((DELETE1:?143368->(?143368)list->(?143368)list)
             (x:?143368)
            (t:(?143368)list)))
      ==> (P:?143368->bool) (h:?143368) /\
          (ALL:(?143368->bool)->(?143368)list->bool) (P:?143368->bool)
          (t:(?143368)list) [10]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,6,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; DELETE1]),5,10;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*  Counting occurrences of a given element in a list.                       *)
(* ------------------------------------------------------------------------- *)

let COUNT = define
  `(!x. COUNT x [] = 0) /\
   (!x h t. COUNT x (CONS h t) = if x=h then SUC (COUNT x t) else COUNT x t)`;;

let COUNT_LENGTH_FILTER = Miz3_inline.prove
  (`!x l. COUNT x l = LENGTH (FILTER ((=) x) l)`,
   ("@binding:Permutation/morelist.ml:130:4:COUNT_LENGTH_FILTER:0", {miz|!(x:?143476) (l:(?143476)list).
    (COUNT:?143476->(?143476)list->num) (x:?143476) (l:(?143476)list) =
    (LENGTH:(?143476)list->num)
    ((FILTER:(?143476->bool)->(?143476)list->(?143476)list)
     (((=):?143476->?143476->bool) (x:?143476))
    (l:(?143476)list)) [1]
proof
  let x be ?143476;
  (COUNT:?143476->(?143476)list->num) (x:?143476) [] =
  (LENGTH:(?143476)list->num)
  ((FILTER:(?143476->bool)->(?143476)list->(?143476)list)
   (((=):?143476->?143476->bool) (x:?143476))
  []) [2] by REWRITE_TAC [COUNT; FILTER; LENGTH];
  !(h:?143476) (t:(?143476)list).
      (COUNT:?143476->(?143476)list->num) (x:?143476) (t:(?143476)list) =
      (LENGTH:(?143476)list->num)
      ((FILTER:(?143476->bool)->(?143476)list->(?143476)list)
       (((=):?143476->?143476->bool) (x:?143476))
      (t:(?143476)list))
      ==> (COUNT:?143476->(?143476)list->num) (x:?143476)
          ((CONS:?143476->(?143476)list->(?143476)list) (h:?143476)
          (t:(?143476)list)) =
          (LENGTH:(?143476)list->num)
          ((FILTER:(?143476->bool)->(?143476)list->(?143476)list)
           (((=):?143476->?143476->bool) (x:?143476))
          ((CONS:?143476->(?143476)list->(?143476)list) (h:?143476)
          (t:(?143476)list))) [3]
  proof
    let h be ?143476;
    let t be (?143476)list;
    assume (COUNT:?143476->(?143476)list->num) (x:?143476)
           (t:(?143476)list) =
           (LENGTH:(?143476)list->num)
           ((FILTER:(?143476->bool)->(?143476)list->(?143476)list)
            (((=):?143476->?143476->bool) (x:?143476))
           (t:(?143476)list)) [4];
    (x:?143476) = (h:?143476)
    ==> (SUC:num->num)
        ((COUNT:?143476->(?143476)list->num) (x:?143476)
        (t:(?143476)list)) =
        (LENGTH:(?143476)list->num)
        (if (T:bool)
         then (CONS:?143476->(?143476)list->(?143476)list) (h:?143476)
              ((FILTER:(?143476->bool)->(?143476)list->(?143476)list)
               (((=):?143476->?143476->bool) (x:?143476))
              (t:(?143476)list))
         else (FILTER:(?143476->bool)->(?143476)list->(?143476)list)
              (((=):?143476->?143476->bool) (x:?143476))
              (t:(?143476)list)) [5]
    proof
      assume (x:?143476) = (h:?143476) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH]),4,6;
    ~((x:?143476) = (h:?143476))
    ==> (COUNT:?143476->(?143476)list->num) (x:?143476)
        (t:(?143476)list) =
        (LENGTH:(?143476)list->num)
        (if (F:bool)
         then (CONS:?143476->(?143476)list->(?143476)list) (h:?143476)
              ((FILTER:(?143476->bool)->(?143476)list->(?143476)list)
               (((=):?143476->?143476->bool) (x:?143476))
              (t:(?143476)list))
         else (FILTER:(?143476->bool)->(?143476)list->(?143476)list)
              (((=):?143476->?143476->bool) (x:?143476))
              (t:(?143476)list)) [7]
    proof
      assume ~((x:?143476) = (h:?143476)) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH]),4,8;
    (if (x:?143476) = (h:?143476)
     then (SUC:num->num)
          ((COUNT:?143476->(?143476)list->num) (x:?143476)
          (t:(?143476)list))
     else (COUNT:?143476->(?143476)list->num) (x:?143476)
          (t:(?143476)list)) =
    (LENGTH:(?143476)list->num)
    (if (x:?143476) = (h:?143476)
     then (CONS:?143476->(?143476)list->(?143476)list) (h:?143476)
          ((FILTER:(?143476->bool)->(?143476)list->(?143476)list)
           (((=):?143476->?143476->bool) (x:?143476))
          (t:(?143476)list))
     else (FILTER:(?143476->bool)->(?143476)list->(?143476)list)
          (((=):?143476->?143476->bool) (x:?143476))
          (t:(?143476)list)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COUNT; FILTER; LENGTH]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let COUNT_FILTER = Miz3_inline.prove
  (`!P x l. COUNT x (FILTER P l) =
            if P x then COUNT x l else 0`,
   ("@binding:Permutation/morelist.ml:135:4:COUNT_FILTER:0", {miz|!(P:?143506->bool) (x:?143506) (l:(?143506)list).
    (COUNT:?143506->(?143506)list->num) (x:?143506)
    ((FILTER:(?143506->bool)->(?143506)list->(?143506)list)
     (P:?143506->bool)
    (l:(?143506)list)) =
    (if (P:?143506->bool) (x:?143506)
     then (COUNT:?143506->(?143506)list->num) (x:?143506)
          (l:(?143506)list)
     else 0) [1]
proof
  let P be ?143506->bool;
  !(x:?143506) (l:(?143506)list).
      (COUNT:?143506->(?143506)list->num) (x:?143506)
      ((FILTER:(?143506->bool)->(?143506)list->(?143506)list)
       (P:?143506->bool)
      (l:(?143506)list)) =
      (if (P:?143506->bool) (x:?143506)
       then (COUNT:?143506->(?143506)list->num) (x:?143506)
            (l:(?143506)list)
       else 0) [2]
  proof
    let x be ?143506;
    (COUNT:?143506->(?143506)list->num) (x:?143506)
    ((FILTER:(?143506->bool)->(?143506)list->(?143506)list)
     (P:?143506->bool)
    []) =
    (if (P:?143506->bool) (x:?143506)
     then (COUNT:?143506->(?143506)list->num) (x:?143506) []
     else 0) [3]
      by REPEAT (then_ (ASM_REWRITE_TAC [COUNT; FILTER]) COND_CASES_TAC);
    !(h:?143506) (t:(?143506)list).
        (COUNT:?143506->(?143506)list->num) (x:?143506)
        ((FILTER:(?143506->bool)->(?143506)list->(?143506)list)
         (P:?143506->bool)
        (t:(?143506)list)) =
        (if (P:?143506->bool) (x:?143506)
         then (COUNT:?143506->(?143506)list->num) (x:?143506)
              (t:(?143506)list)
         else 0)
        ==> (COUNT:?143506->(?143506)list->num) (x:?143506)
            ((FILTER:(?143506->bool)->(?143506)list->(?143506)list)
             (P:?143506->bool)
            ((CONS:?143506->(?143506)list->(?143506)list) (h:?143506)
            (t:(?143506)list))) =
            (if (P:?143506->bool) (x:?143506)
             then (COUNT:?143506->(?143506)list->num) (x:?143506)
                  ((CONS:?143506->(?143506)list->(?143506)list)
                   (h:?143506)
                  (t:(?143506)list))
             else 0) [4]
    proof
      let h be ?143506;
      let t be (?143506)list;
      assume (COUNT:?143506->(?143506)list->num) (x:?143506)
             ((FILTER:(?143506->bool)->(?143506)list->(?143506)list)
              (P:?143506->bool)
             (t:(?143506)list)) =
             (if (P:?143506->bool) (x:?143506)
              then (COUNT:?143506->(?143506)list->num) (x:?143506)
                   (t:(?143506)list)
              else 0) [5];
      (x:?143506) = (h:?143506)
      ==> (P:?143506->bool) (x:?143506)
      ==> ~(P:?143506->bool) (h:?143506)
      ==> (COUNT:?143506->(?143506)list->num) (x:?143506)
          (t:(?143506)list) =
          (SUC:num->num)
          ((COUNT:?143506->(?143506)list->num) (x:?143506)
          (t:(?143506)list)) [6]
      proof
        assume (x:?143506) = (h:?143506) [7];
        assume (P:?143506->bool) (x:?143506) [8];
        assume ~(P:?143506->bool) (h:?143506) [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,9,8,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (then_ (ASM_REWRITE_TAC [COUNT; FILTER]) COND_CASES_TAC)),5,6;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let COUNT_APPEND = Miz3_inline.prove
  (`!x l1 l2. COUNT x (APPEND l1 l2) = COUNT x l1 + COUNT x l2`,
    ("@binding:Permutation/morelist.ml:142:4:COUNT_APPEND:0", {miz|!(x:?143537) (l1:(?143537)list) (l2:(?143537)list).
    (COUNT:?143537->(?143537)list->num) (x:?143537)
    ((APPEND:(?143537)list->(?143537)list->(?143537)list)
     (l1:(?143537)list)
    (l2:(?143537)list)) =
    (COUNT:?143537->(?143537)list->num) (x:?143537) (l1:(?143537)list) +
    (COUNT:?143537->(?143537)list->num) (x:?143537) (l2:(?143537)list) [1] by REWRITE_TAC [COUNT_LENGTH_FILTER; LENGTH_APPEND; FILTER_APPEND];
|miz}));;

let COUNT_LE_LENGTH = Miz3_inline.prove
  (`!x l. COUNT x l <= LENGTH l`,
   ("@binding:Permutation/morelist.ml:146:4:COUNT_LE_LENGTH:0", {miz|!(x:?143562) (l:(?143562)list).
    (COUNT:?143562->(?143562)list->num) (x:?143562) (l:(?143562)list) <=
    (LENGTH:(?143562)list->num) (l:(?143562)list) [1]
proof
  let x be ?143562;
  (COUNT:?143562->(?143562)list->num) (x:?143562) [] <=
  (LENGTH:(?143562)list->num) [] [2]
    by ASM_REWRITE_TAC [COUNT; LENGTH; LE_REFL];
  !(h:?143562) (t:(?143562)list).
      (COUNT:?143562->(?143562)list->num) (x:?143562) (t:(?143562)list) <=
      (LENGTH:(?143562)list->num) (t:(?143562)list)
      ==> (COUNT:?143562->(?143562)list->num) (x:?143562)
          ((CONS:?143562->(?143562)list->(?143562)list) (h:?143562)
          (t:(?143562)list)) <=
          (LENGTH:(?143562)list->num)
          ((CONS:?143562->(?143562)list->(?143562)list) (h:?143562)
          (t:(?143562)list)) [3]
  proof
    let h be ?143562;
    let t be (?143562)list;
    assume (COUNT:?143562->(?143562)list->num) (x:?143562)
           (t:(?143562)list) <=
           (LENGTH:(?143562)list->num) (t:(?143562)list) [4];
    (x:?143562) = (h:?143562)
    ==> (SUC:num->num)
        ((COUNT:?143562->(?143562)list->num) (x:?143562)
        (t:(?143562)list)) <=
        (SUC:num->num) ((LENGTH:(?143562)list->num) (t:(?143562)list)) [5]
    proof
      assume (x:?143562) = (h:?143562) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LE_SUC; ARITH_RULE (parse_term "n<=m ==> n <= SUC m")]),4,6;
    ~((x:?143562) = (h:?143562))
    ==> (COUNT:?143562->(?143562)list->num) (x:?143562)
        (t:(?143562)list) <=
        (SUC:num->num) ((LENGTH:(?143562)list->num) (t:(?143562)list)) [7]
    proof
      assume ~((x:?143562) = (h:?143562)) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LE_SUC; ARITH_RULE (parse_term "n<=m ==> n <= SUC m")]),4,8;
    (if (x:?143562) = (h:?143562)
     then (SUC:num->num)
          ((COUNT:?143562->(?143562)list->num) (x:?143562)
          (t:(?143562)list))
     else (COUNT:?143562->(?143562)list->num) (x:?143562)
          (t:(?143562)list)) <=
    (SUC:num->num) ((LENGTH:(?143562)list->num) (t:(?143562)list)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [COUNT; LENGTH; LE_REFL]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let COUNT_ZERO = Miz3_inline.prove
  (`!x l. COUNT x l = 0 <=> ~MEM x l`,
   ("@binding:Permutation/morelist.ml:152:4:COUNT_ZERO:0", {miz|!(x:?143585) (l:(?143585)list).
    ((COUNT:?143585->(?143585)list->num) (x:?143585) (l:(?143585)list) =
     0) =
    ~(MEM:?143585->(?143585)list->bool) (x:?143585) (l:(?143585)list) [1]
proof
  let x be ?143585;
  ((FILTER:(?143585->bool)->(?143585)list->(?143585)list)
   (((=):?143585->?143585->bool) (x:?143585))
   [] =
   []) =
  ~(MEM:?143585->(?143585)list->bool) (x:?143585) [] [2]
    by REWRITE_TAC [FILTER; MEM];
  !(h:?143585) (t:(?143585)list).
      ((FILTER:(?143585->bool)->(?143585)list->(?143585)list)
       (((=):?143585->?143585->bool) (x:?143585))
       (t:(?143585)list) =
       []) =
      ~(MEM:?143585->(?143585)list->bool) (x:?143585) (t:(?143585)list)
      ==> ((FILTER:(?143585->bool)->(?143585)list->(?143585)list)
           (((=):?143585->?143585->bool) (x:?143585))
           ((CONS:?143585->(?143585)list->(?143585)list) (h:?143585)
           (t:(?143585)list)) =
           []) =
          ~(MEM:?143585->(?143585)list->bool) (x:?143585)
           ((CONS:?143585->(?143585)list->(?143585)list) (h:?143585)
           (t:(?143585)list)) [3]
  proof
    let h be ?143585;
    let t be (?143585)list;
    assume ((FILTER:(?143585->bool)->(?143585)list->(?143585)list)
            (((=):?143585->?143585->bool) (x:?143585))
            (t:(?143585)list) =
            []) =
           ~(MEM:?143585->(?143585)list->bool) (x:?143585)
            (t:(?143585)list) [4];
    (x:?143585) = (h:?143585)
    ==> ((CONS:?143585->(?143585)list->(?143585)list) (h:?143585)
         ((FILTER:(?143585->bool)->(?143585)list->(?143585)list)
          (((=):?143585->?143585->bool) (x:?143585))
         (t:(?143585)list)) =
         []) =
        ~((T:bool) \/
          (MEM:?143585->(?143585)list->bool) (x:?143585)
          (t:(?143585)list)) [5]
    proof
      assume (x:?143585) = (h:?143585) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL]),4,6;
    ~((x:?143585) = (h:?143585))
    ==> ((FILTER:(?143585->bool)->(?143585)list->(?143585)list)
         (((=):?143585->?143585->bool) (x:?143585))
         (t:(?143585)list) =
         []) =
        ~((F:bool) \/
          (MEM:?143585->(?143585)list->bool) (x:?143585)
          (t:(?143585)list)) [7]
    proof
      assume ~((x:?143585) = (h:?143585)) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [NOT_CONS_NIL]),4,8;
    ((if (x:?143585) = (h:?143585)
      then (CONS:?143585->(?143585)list->(?143585)list) (h:?143585)
           ((FILTER:(?143585->bool)->(?143585)list->(?143585)list)
            (((=):?143585->?143585->bool) (x:?143585))
           (t:(?143585)list))
      else (FILTER:(?143585->bool)->(?143585)list->(?143585)list)
           (((=):?143585->?143585->bool) (x:?143585))
           (t:(?143585)list)) =
     []) =
    ~((x:?143585) = (h:?143585) \/
      (MEM:?143585->(?143585)list->bool) (x:?143585) (t:(?143585)list)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FILTER; MEM]),4,9;
  !(l:(?143585)list).
      ((FILTER:(?143585->bool)->(?143585)list->(?143585)list)
       (((=):?143585->?143585->bool) (x:?143585))
       (l:(?143585)list) =
       []) =
      ~(MEM:?143585->(?143585)list->bool) (x:?143585) (l:(?143585)list) [10]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNT_LENGTH_FILTER; LENGTH_EQ_NIL]),10;
|miz}));;

let MEM_COUNT = Miz3_inline.prove
  (`!x l. MEM x l <=> ~(COUNT x l = 0)`,
   ("@binding:Permutation/morelist.ml:158:4:MEM_COUNT:0", {miz|!(x:?143606) (l:(?143606)list).
    (MEM:?143606->(?143606)list->bool) (x:?143606) (l:(?143606)list) =
    ~((COUNT:?143606->(?143606)list->num) (x:?143606) (l:(?143606)list) =
      0) [1] by MESON_TAC [COUNT_ZERO];
|miz}));;

let COUNT_DELETE1 = Miz3_inline.prove
  (`!y x l. COUNT y (DELETE1 (x:A) l) =
            if y=x /\ MEM x l then PRE (COUNT y l) else COUNT y l`,
   ("@binding:Permutation/morelist.ml:162:4:COUNT_DELETE1:0", {miz|!(y:A) (x:A) (l:(A)list).
    (COUNT:A->(A)list->num) (y:A)
    ((DELETE1:A->(A)list->(A)list) (x:A) (l:(A)list)) =
    (if (y:A) = (x:A) /\ (MEM:A->(A)list->bool) (x:A) (l:(A)list)
     then (PRE:num->num) ((COUNT:A->(A)list->num) (y:A) (l:(A)list))
     else (COUNT:A->(A)list->num) (y:A) (l:(A)list)) [1]
proof
  !(x:A) (y:A) (l:(A)list).
      (LENGTH:(A)list->num)
      (if (y:A) = (x:A)
       then (DELETE1:A->(A)list->(A)list) (x:A)
            ((FILTER:(A->bool)->(A)list->(A)list)
             (((=):A->A->bool) (y:A))
            (l:(A)list))
       else (FILTER:(A->bool)->(A)list->(A)list)
            (((=):A->A->bool) (y:A))
            (l:(A)list)) =
      (if (y:A) = (x:A) /\ (MEM:A->(A)list->bool) (x:A) (l:(A)list)
       then (PRE:num->num)
            ((LENGTH:(A)list->num)
            ((FILTER:(A->bool)->(A)list->(A)list)
             (((=):A->A->bool) (y:A))
            (l:(A)list)))
       else (LENGTH:(A)list->num)
            ((FILTER:(A->bool)->(A)list->(A)list)
             (((=):A->A->bool) (y:A))
            (l:(A)list))) [2]
  proof
    let x y be A;
    let l be (A)list;
    (y:A) = (x:A)
    ==> (LENGTH:(A)list->num)
        ((DELETE1:A->(A)list->(A)list) (x:A)
        ((FILTER:(A->bool)->(A)list->(A)list) (((=):A->A->bool) (y:A))
        (l:(A)list))) =
        (if (T:bool) /\ (MEM:A->(A)list->bool) (x:A) (l:(A)list)
         then (PRE:num->num)
              ((LENGTH:(A)list->num)
              ((FILTER:(A->bool)->(A)list->(A)list)
               (((=):A->A->bool) (y:A))
              (l:(A)list)))
         else (LENGTH:(A)list->num)
              ((FILTER:(A->bool)->(A)list->(A)list)
               (((=):A->A->bool) (y:A))
              (l:(A)list))) [3]
    proof
      assume (y:A) = (x:A) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MEM_FILTER; LENGTH_DELETE1]),4;
    ~((y:A) = (x:A))
    ==> (LENGTH:(A)list->num)
        ((FILTER:(A->bool)->(A)list->(A)list) (((=):A->A->bool) (y:A))
        (l:(A)list)) =
        (if (F:bool) /\ (MEM:A->(A)list->bool) (x:A) (l:(A)list)
         then (PRE:num->num)
              ((LENGTH:(A)list->num)
              ((FILTER:(A->bool)->(A)list->(A)list)
               (((=):A->A->bool) (y:A))
              (l:(A)list)))
         else (LENGTH:(A)list->num)
              ((FILTER:(A->bool)->(A)list->(A)list)
               (((=):A->A->bool) (y:A))
              (l:(A)list))) [5]
    proof
      assume ~((y:A) = (x:A)) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MEM_FILTER; LENGTH_DELETE1]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !(y:A) (x:A) (l:(A)list).
      (LENGTH:(A)list->num)
      (if (y:A) = (x:A)
       then (DELETE1:A->(A)list->(A)list) (x:A)
            ((FILTER:(A->bool)->(A)list->(A)list)
             (((=):A->A->bool) (y:A))
            (l:(A)list))
       else (FILTER:(A->bool)->(A)list->(A)list)
            (((=):A->A->bool) (y:A))
            (l:(A)list)) =
      (if (y:A) = (x:A) /\ (MEM:A->(A)list->bool) (x:A) (l:(A)list)
       then (PRE:num->num)
            ((LENGTH:(A)list->num)
            ((FILTER:(A->bool)->(A)list->(A)list)
             (((=):A->A->bool) (y:A))
            (l:(A)list)))
       else (LENGTH:(A)list->num)
            ((FILTER:(A->bool)->(A)list->(A)list)
             (((=):A->A->bool) (y:A))
            (l:(A)list))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNT_LENGTH_FILTER; FILTER_DELETE1]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*  Duplicates in a list.                                                    *)
(* ------------------------------------------------------------------------- *)

let LIST_UNIQ_RULES, LIST_UNIQ_INDUCT, LIST_UNIQ_CASES =
  new_inductive_definition
  `LIST_UNIQ [] /\
   (!x xs. LIST_UNIQ xs /\ ~MEM x xs ==> LIST_UNIQ (x :: xs))`;;

let LIST_UNIQ = Miz3_inline.prove
  (`LIST_UNIQ [] /\
   (!x. LIST_UNIQ [x]) /\
   (!x xs. LIST_UNIQ (x :: xs) <=> ~MEM x xs /\ LIST_UNIQ xs)`,
   ("@binding:Permutation/morelist.ml:177:4:LIST_UNIQ:0", {miz|(LIST_UNIQ:(?143688)list->bool) [] /\
(!(x:?143700). (LIST_UNIQ:(?143700)list->bool) [(x:?143700)]) /\
(!(x:?143720) (xs:(?143720)list).
     (LIST_UNIQ:(?143720)list->bool)
     ((CONS:?143720->(?143720)list->(?143720)list) (x:?143720)
     (xs:(?143720)list)) =
     (~(MEM:?143720->(?143720)list->bool) (x:?143720)
       (xs:(?143720)list) /\
      (LIST_UNIQ:(?143720)list->bool) (xs:(?143720)list))) [1]
proof
  !(x:?143720) (xs:(?143720)list).
      (LIST_UNIQ:(?143720)list->bool)
      ((CONS:?143720->(?143720)list->(?143720)list) (x:?143720)
      (xs:(?143720)list)) =
      (~(MEM:?143720->(?143720)list->bool) (x:?143720)
        (xs:(?143720)list) /\
       (LIST_UNIQ:(?143720)list->bool) (xs:(?143720)list)) [2]
  proof
    let x be ?143720;
    let xs be (?143720)list;
    !(x':?143720) (xs':(?143720)list).
        ((x:?143720) = (x':?143720) /\
         (xs:(?143720)list) = (xs':(?143720)list)) /\
        (LIST_UNIQ:(?143720)list->bool) (xs':(?143720)list) /\
        ~(MEM:?143720->(?143720)list->bool) (x':?143720)
         (xs':(?143720)list)
        ==> ~(MEM:?143720->(?143720)list->bool) (x:?143720)
             (xs:(?143720)list) /\
            (LIST_UNIQ:(?143720)list->bool) (xs:(?143720)list) [3]
    proof
      let x' be ?143720;
      let xs' be (?143720)list;
      assume ((x:?143720) = (x':?143720) /\
              (xs:(?143720)list) = (xs':(?143720)list)) /\
             (LIST_UNIQ:(?143720)list->bool) (xs':(?143720)list) /\
             ~(MEM:?143720->(?143720)list->bool) (x':?143720)
              (xs':(?143720)list) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    (?(x':?143720) (xs':(?143720)list).
         ((x:?143720) = (x':?143720) /\
          (xs:(?143720)list) = (xs':(?143720)list)) /\
         (LIST_UNIQ:(?143720)list->bool) (xs':(?143720)list) /\
         ~(MEM:?143720->(?143720)list->bool) (x':?143720)
          (xs':(?143720)list))
    ==> ~(MEM:?143720->(?143720)list->bool) (x:?143720)
         (xs:(?143720)list) /\
        (LIST_UNIQ:(?143720)list->bool) (xs:(?143720)list) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CHOOSE_THEN CHOOSE_TAC)),3;
    (CONS:?143720->(?143720)list->(?143720)list) (x:?143720)
    (xs:(?143720)list) =
    [] \/
    (?(x':?143720) (xs':(?143720)list).
         (CONS:?143720->(?143720)list->(?143720)list) (x:?143720)
         (xs:(?143720)list) =
         (CONS:?143720->(?143720)list->(?143720)list) (x':?143720)
         (xs':(?143720)list) /\
         (LIST_UNIQ:(?143720)list->bool) (xs':(?143720)list) /\
         ~(MEM:?143720->(?143720)list->bool) (x':?143720)
          (xs':(?143720)list))
    ==> ~(MEM:?143720->(?143720)list->bool) (x:?143720)
         (xs:(?143720)list) /\
        (LIST_UNIQ:(?143720)list->bool) (xs:(?143720)list) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONS_11; NOT_CONS_NIL]),5;
    (LIST_UNIQ:(?143720)list->bool)
    ((CONS:?143720->(?143720)list->(?143720)list) (x:?143720)
    (xs:(?143720)list))
    ==> ~(MEM:?143720->(?143720)list->bool) (x:?143720)
         (xs:(?143720)list) /\
        (LIST_UNIQ:(?143720)list->bool) (xs:(?143720)list) [7]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [ISPEC (parse_term "h :: t") LIST_UNIQ_CASES]),6;
    ~(MEM:?143720->(?143720)list->bool) (x:?143720) (xs:(?143720)list) /\
    (LIST_UNIQ:(?143720)list->bool) (xs:(?143720)list)
    ==> (LIST_UNIQ:(?143720)list->bool)
        ((CONS:?143720->(?143720)list->(?143720)list) (x:?143720)
        (xs:(?143720)list)) [8] by SIMP_TAC [LIST_UNIQ_RULES];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LIST_UNIQ_RULES; MEM]),2;
|miz}));;

let LIST_UNIQ_EQ_PAIRWISE_DISTINCT = Miz3_inline.prove
 (`LIST_UNIQ = PAIRWISE (\x y. ~(x = y))`,
  ("@binding:Permutation/morelist.ml:188:4:LIST_UNIQ_EQ_PAIRWISE_DISTINCT:0", {miz|(LIST_UNIQ:(?143738)list->bool) =
(PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
(\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738))) [1]
proof
  !(a0:?143738) (a1:(?143738)list).
      (LIST_UNIQ:(?143738)list->bool) (a1:(?143738)list) =
      (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
      (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
      (a1:(?143738)list)
      ==> (~(MEM:?143738->(?143738)list->bool) (a0:?143738)
            (a1:(?143738)list) /\
           (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
           (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
           (a1:(?143738)list)) =
          ((!(x:?143738).
                (MEM:?143738->(?143738)list->bool) (x:?143738)
                (a1:(?143738)list)
                ==> ~((a0:?143738) = (x:?143738))) /\
           (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
           (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
           (a1:(?143738)list)) [2] by MESON_TAC [];
  !(a0:?143738) (a1:(?143738)list).
      (LIST_UNIQ:(?143738)list->bool) (a1:(?143738)list) =
      (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
      (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
      (a1:(?143738)list)
      ==> (~(MEM:?143738->(?143738)list->bool) (a0:?143738)
            (a1:(?143738)list) /\
           (LIST_UNIQ:(?143738)list->bool) (a1:(?143738)list)) =
          ((ALL:(?143738->bool)->(?143738)list->bool)
           (\(y:?143738). ~((a0:?143738) = (y:?143738)))
           (a1:(?143738)list) /\
           (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
           (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
           (a1:(?143738)list)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM ALL_MEM]),2;
  (LIST_UNIQ:(?143738)list->bool) [] =
  (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
  (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
  [] /\
  (!(a0:?143738) (a1:(?143738)list).
       (LIST_UNIQ:(?143738)list->bool) (a1:(?143738)list) =
       (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
       (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
       (a1:(?143738)list)
       ==> (LIST_UNIQ:(?143738)list->bool)
           ((CONS:?143738->(?143738)list->(?143738)list) (a0:?143738)
           (a1:(?143738)list)) =
           (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
           (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
           ((CONS:?143738->(?143738)list->(?143738)list) (a0:?143738)
           (a1:(?143738)list))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [LIST_UNIQ; PAIRWISE]),3;
  !(x:(?143738)list).
      (LIST_UNIQ:(?143738)list->bool) (x:(?143738)list) =
      (PAIRWISE:(?143738->?143738->bool)->(?143738)list->bool)
      (\(x:?143738) (y:?143738). ~((x:?143738) = (y:?143738)))
      (x:(?143738)list) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),5;
|miz}));;

(* !!! forse e' meglio con IMP? *)
(* Magari LIST_UNIQ_COUNT + COUNT_LIST_UNIQ *)
let LIST_UNIQ_COUNT = Miz3_inline.prove
  (`!l. LIST_UNIQ l <=> (!x:A. COUNT x l = if MEM x l then 1 else 0)`,
   ("@binding:Permutation/morelist.ml:196:4:LIST_UNIQ_COUNT:0", {miz|!(l:(A)list).
    (LIST_UNIQ:(A)list->bool) (l:(A)list) =
    (!(x:A).
         (COUNT:A->(A)list->num) (x:A) (l:(A)list) =
         (if (MEM:A->(A)list->bool) (x:A) (l:(A)list) then 1 else 0)) [1]
proof
  !(x:A) (x':A) (xs:(A)list).
      ~(MEM:A->(A)list->bool) (x:A) (xs:(A)list)
      ==> (!(x:A).
               (COUNT:A->(A)list->num) (x:A) (xs:(A)list) =
               (if (MEM:A->(A)list->bool) (x:A) (xs:(A)list)
                then 1
                else 0))
      ==> (if (x':A) = (x:A)
           then (SUC:num->num)
                ((COUNT:A->(A)list->num) (x':A) (xs:(A)list))
           else (COUNT:A->(A)list->num) (x':A) (xs:(A)list)) =
          (if (x':A) = (x:A) \/
              (MEM:A->(A)list->bool) (x':A) (xs:(A)list)
           then 1
           else 0) [2]
  proof
    let x x' be A;
    let xs be (A)list;
    assume ~(MEM:A->(A)list->bool) (x:A) (xs:(A)list) [3];
    assume !(x:A).
               (COUNT:A->(A)list->num) (x:A) (xs:(A)list) =
               (if (MEM:A->(A)list->bool) (x:A) (xs:(A)list)
                then 1
                else 0) [4];
    (x':A) = (x:A)
    ==> (SUC:num->num) ((COUNT:A->(A)list->num) (x':A) (xs:(A)list)) =
        (if (T:bool) \/ (MEM:A->(A)list->bool) (x':A) (xs:(A)list)
         then 1
         else 0) [5]
    proof
      assume (x':A) = (x:A) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ONE]),4,3,6;
    ~((x':A) = (x:A))
    ==> (COUNT:A->(A)list->num) (x':A) (xs:(A)list) =
        (if (F:bool) \/ (MEM:A->(A)list->bool) (x':A) (xs:(A)list)
         then 1
         else 0) [7]
    proof
      assume ~((x':A) = (x:A)) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ONE]),4,3,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,5,7;
  !(x:A) (xs:(A)list).
      (!(x:A).
           (COUNT:A->(A)list->num) (x:A) (xs:(A)list) =
           (if (MEM:A->(A)list->bool) (x:A) (xs:(A)list) then 1 else 0)) /\
      ~(MEM:A->(A)list->bool) (x:A) (xs:(A)list)
      ==> (!(x':A).
               (if (x':A) = (x:A)
                then (SUC:num->num)
                     ((COUNT:A->(A)list->num) (x':A) (xs:(A)list))
                else (COUNT:A->(A)list->num) (x':A) (xs:(A)list)) =
               (if (x':A) = (x:A) \/
                   (MEM:A->(A)list->bool) (x':A) (xs:(A)list)
                then 1
                else 0)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(x:A).
       (COUNT:A->(A)list->num) (x:A) [] =
       (if (MEM:A->(A)list->bool) (x:A) [] then 1 else 0)) /\
  (!(x:A) (xs:(A)list).
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (xs:(A)list) =
            (if (MEM:A->(A)list->bool) (x:A) (xs:(A)list) then 1 else 0)) /\
       ~(MEM:A->(A)list->bool) (x:A) (xs:(A)list)
       ==> (!(x':A).
                (COUNT:A->(A)list->num) (x':A)
                ((CONS:A->(A)list->(A)list) (x:A) (xs:(A)list)) =
                (if (MEM:A->(A)list->bool) (x':A)
                    ((CONS:A->(A)list->(A)list) (x:A) (xs:(A)list))
                 then 1
                 else 0))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNT; MEM]),9;
  !(l:(A)list).
      (LIST_UNIQ:(A)list->bool) (l:(A)list)
      ==> (!(x:A).
               (COUNT:A->(A)list->num) (x:A) (l:(A)list) =
               (if (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                then 1
                else 0)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC LIST_UNIQ_INDUCT),10;
  (!(x:A).
       (COUNT:A->(A)list->num) (x:A) [] =
       (if (MEM:A->(A)list->bool) (x:A) [] then 1 else 0))
  ==> (LIST_UNIQ:(A)list->bool) [] [12]
    by REWRITE_TAC [LIST_UNIQ; COUNT; MEM];
  !(h:A) (t:(A)list).
      ((!(x:A).
            (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
            (if (MEM:A->(A)list->bool) (x:A) (t:(A)list) then 1 else 0))
       ==> (LIST_UNIQ:(A)list->bool) (t:(A)list))
      ==> (!(x:A).
               (COUNT:A->(A)list->num) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
               (if (MEM:A->(A)list->bool) (x:A)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                then 1
                else 0))
      ==> (LIST_UNIQ:(A)list->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [13]
  proof
    let h be A;
    let t be (A)list;
    assume (!(x:A).
                (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
                (if (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                 then 1
                 else 0))
           ==> (LIST_UNIQ:(A)list->bool) (t:(A)list) [14];
    (!(x:A).
         (if (x:A) = (h:A)
          then (SUC:num->num)
               ((COUNT:A->(A)list->num) (x:A) (t:(A)list))
          else (COUNT:A->(A)list->num) (x:A) (t:(A)list)) =
         (if (x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)
          then 1
          else 0))
    ==> ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
        (LIST_UNIQ:(A)list->bool) (t:(A)list) [15]
    proof
      assume !(x:A).
                 (if (x:A) = (h:A)
                  then (SUC:num->num)
                       ((COUNT:A->(A)list->num) (x:A) (t:(A)list))
                  else (COUNT:A->(A)list->num) (x:A) (t:(A)list)) =
                 (if (x:A) = (h:A) \/
                     (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                  then 1
                  else 0) [16];
      (COUNT:A->(A)list->num) (h:A) (t:(A)list) = 0
      ==> (LIST_UNIQ:(A)list->bool) (t:(A)list) [17]
      proof
        assume (COUNT:A->(A)list->num) (h:A) (t:(A)list) = 0 [18];
        !(x:A).
            (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
            (if (MEM:A->(A)list->bool) (x:A) (t:(A)list) then 1 else 0) [19]
        proof
          let x be A;
          (if (x:A) = (h:A)
           then (SUC:num->num)
                ((COUNT:A->(A)list->num) (x:A) (t:(A)list))
           else (COUNT:A->(A)list->num) (x:A) (t:(A)list)) =
          (if (x:A) = (h:A) \/
              ~((COUNT:A->(A)list->num) (x:A) (t:(A)list) = 0)
           then 1
           else 0)
          ==> (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
              (if ~((COUNT:A->(A)list->num) (x:A) (t:(A)list) = 0)
               then 1
               else 0) [20]
            by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),16,18;
          (if (x:A) = (h:A)
           then (SUC:num->num)
                ((COUNT:A->(A)list->num) (x:A) (t:(A)list))
           else (COUNT:A->(A)list->num) (x:A) (t:(A)list)) =
          (if (x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)
           then 1
           else 0)
          ==> (COUNT:A->(A)list->num) (x:A) (t:(A)list) =
              (if (MEM:A->(A)list->bool) (x:A) (t:(A)list)
               then 1
               else 0) [21]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM_COUNT]),16,18,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "x:A")))),16,18,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),14,16,18,19;
      (if (h:A) = (h:A)
       then (SUC:num->num) ((COUNT:A->(A)list->num) (h:A) (t:(A)list))
       else (COUNT:A->(A)list->num) (h:A) (t:(A)list)) =
      (if (h:A) = (h:A) \/ (MEM:A->(A)list->bool) (h:A) (t:(A)list)
       then 1
       else 0)
      ==> ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
          (LIST_UNIQ:(A)list->bool) (t:(A)list) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [MEM_COUNT; ONE; SUC_INJ]),14,16,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "h:A")))),14,16,22;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LIST_UNIQ; COUNT; MEM]),14,15;
  !(l:(A)list).
      (!(x:A).
           (COUNT:A->(A)list->num) (x:A) (l:(A)list) =
           (if (MEM:A->(A)list->bool) (x:A) (l:(A)list) then 1 else 0))
      ==> (LIST_UNIQ:(A)list->bool) (l:(A)list) [23]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),12,13;
  (!(l:(A)list).
       (LIST_UNIQ:(A)list->bool) (l:(A)list)
       ==> (!(x:A).
                (COUNT:A->(A)list->num) (x:A) (l:(A)list) =
                (if (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                 then 1
                 else 0))) /\
  (!(l:(A)list).
       (!(x:A).
            (COUNT:A->(A)list->num) (x:A) (l:(A)list) =
            (if (MEM:A->(A)list->bool) (x:A) (l:(A)list) then 1 else 0))
       ==> (LIST_UNIQ:(A)list->bool) (l:(A)list)) [24]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),11,23;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let IFF_EXPAND =\n  MESON [] (parse_term \"(p <=> q) <=> (p ==> q) /\\\\ (q ==> p)\") in\nREWRITE_TAC [IFF_EXPAND; FORALL_AND_THM]"),24;
|miz}));;

let LIST_UNIQ_DELETE1 = Miz3_inline.prove
  (`!l x. LIST_UNIQ l ==> LIST_UNIQ (DELETE1 x l)`,
   ("@binding:Permutation/morelist.ml:209:4:LIST_UNIQ_DELETE1:0", {miz|!(l:(?143792)list) (x:?143792).
    (LIST_UNIQ:(?143792)list->bool) (l:(?143792)list)
    ==> (LIST_UNIQ:(?143792)list->bool)
        ((DELETE1:?143792->(?143792)list->(?143792)list) (x:?143792)
        (l:(?143792)list)) [1]
proof
  !(x:?143792).
      (LIST_UNIQ:(?143792)list->bool) []
      ==> (LIST_UNIQ:(?143792)list->bool)
          ((DELETE1:?143792->(?143792)list->(?143792)list) (x:?143792)
          []) [2]
  proof
    let x be ?143792;
  qed by REWRITE_TAC [LIST_UNIQ; DELETE1];
  !(h:?143792) (t:(?143792)list).
      (!(x:?143792).
           (LIST_UNIQ:(?143792)list->bool) (t:(?143792)list)
           ==> (LIST_UNIQ:(?143792)list->bool)
               ((DELETE1:?143792->(?143792)list->(?143792)list)
                (x:?143792)
               (t:(?143792)list)))
      ==> (!(x:?143792).
               (LIST_UNIQ:(?143792)list->bool)
               ((CONS:?143792->(?143792)list->(?143792)list)
                (h:?143792)
               (t:(?143792)list))
               ==> (LIST_UNIQ:(?143792)list->bool)
                   ((DELETE1:?143792->(?143792)list->(?143792)list)
                    (x:?143792)
                   ((CONS:?143792->(?143792)list->(?143792)list)
                    (h:?143792)
                   (t:(?143792)list)))) [3]
  proof
    let h be ?143792;
    let t be (?143792)list;
    assume !(x:?143792).
               (LIST_UNIQ:(?143792)list->bool) (t:(?143792)list)
               ==> (LIST_UNIQ:(?143792)list->bool)
                   ((DELETE1:?143792->(?143792)list->(?143792)list)
                    (x:?143792)
                   (t:(?143792)list)) [4];
    !(x:?143792).
        (LIST_UNIQ:(?143792)list->bool)
        ((CONS:?143792->(?143792)list->(?143792)list) (h:?143792)
        (t:(?143792)list))
        ==> (LIST_UNIQ:(?143792)list->bool)
            ((DELETE1:?143792->(?143792)list->(?143792)list)
             (x:?143792)
            ((CONS:?143792->(?143792)list->(?143792)list) (h:?143792)
            (t:(?143792)list))) [5]
    proof
      let x be ?143792;
      (LIST_UNIQ:(?143792)list->bool) (t:(?143792)list)
      ==> ~(MEM:?143792->(?143792)list->bool) (h:?143792)
           (t:(?143792)list)
      ==> (LIST_UNIQ:(?143792)list->bool)
          (if (x:?143792) = (h:?143792)
           then (t:(?143792)list)
           else (CONS:?143792->(?143792)list->(?143792)list)
                (h:?143792)
                ((DELETE1:?143792->(?143792)list->(?143792)list)
                 (x:?143792)
                (t:(?143792)list))) [6]
      proof
        assume (LIST_UNIQ:(?143792)list->bool) (t:(?143792)list) [7];
        assume ~(MEM:?143792->(?143792)list->bool) (h:?143792)
                (t:(?143792)list) [8];
        (x:?143792) = (h:?143792)
        ==> (LIST_UNIQ:(?143792)list->bool) (t:(?143792)list) [9]
        proof
          assume (x:?143792) = (h:?143792) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [LIST_UNIQ; NOT_MEM_DELETE1]),4,8,7,10;
        ~((x:?143792) = (h:?143792))
        ==> (LIST_UNIQ:(?143792)list->bool)
            ((CONS:?143792->(?143792)list->(?143792)list) (h:?143792)
            ((DELETE1:?143792->(?143792)list->(?143792)list)
             (x:?143792)
            (t:(?143792)list))) [11]
        proof
          assume ~((x:?143792) = (h:?143792)) [12];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [LIST_UNIQ; NOT_MEM_DELETE1]),4,8,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,8,7,9,11;
      ~(MEM:?143792->(?143792)list->bool) (h:?143792) (t:(?143792)list) /\
      (LIST_UNIQ:(?143792)list->bool) (t:(?143792)list)
      ==> (LIST_UNIQ:(?143792)list->bool)
          (if (x:?143792) = (h:?143792)
           then (t:(?143792)list)
           else (CONS:?143792->(?143792)list->(?143792)list)
                (h:?143792)
                ((DELETE1:?143792->(?143792)list->(?143792)list)
                 (x:?143792)
                (t:(?143792)list))) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LIST_UNIQ; DELETE1]),4,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let DELETE1_LIST_UNIQ = Miz3_inline.prove
  (`!l x:A. ~MEM x (DELETE1 x l) /\ LIST_UNIQ (DELETE1 x l)
            ==> LIST_UNIQ l`,
   ("@binding:Permutation/morelist.ml:215:4:DELETE1_LIST_UNIQ:0", {miz|!(l:(A)list) (x:A).
    ~(MEM:A->(A)list->bool) (x:A)
     ((DELETE1:A->(A)list->(A)list) (x:A) (l:(A)list)) /\
    (LIST_UNIQ:(A)list->bool)
    ((DELETE1:A->(A)list->(A)list) (x:A) (l:(A)list))
    ==> (LIST_UNIQ:(A)list->bool) (l:(A)list) [1]
proof
  !(x:A).
      ~(MEM:A->(A)list->bool) (x:A)
       ((DELETE1:A->(A)list->(A)list) (x:A) []) /\
      (LIST_UNIQ:(A)list->bool)
      ((DELETE1:A->(A)list->(A)list) (x:A) [])
      ==> (LIST_UNIQ:(A)list->bool) [] [2]
    by REWRITE_TAC [LIST_UNIQ; DELETE1; MEM];
  !(h:A) (t:(A)list).
      (!(x:A).
           ~(MEM:A->(A)list->bool) (x:A)
            ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) /\
           (LIST_UNIQ:(A)list->bool)
           ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))
           ==> (LIST_UNIQ:(A)list->bool) (t:(A)list))
      ==> (!(x:A).
               ~(MEM:A->(A)list->bool) (x:A)
                ((DELETE1:A->(A)list->(A)list) (x:A)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) /\
               (LIST_UNIQ:(A)list->bool)
               ((DELETE1:A->(A)list->(A)list) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
               ==> (LIST_UNIQ:(A)list->bool)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(x:A).
               ~(MEM:A->(A)list->bool) (x:A)
                ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) /\
               (LIST_UNIQ:(A)list->bool)
               ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))
               ==> (LIST_UNIQ:(A)list->bool) (t:(A)list) [4];
    !(x:A).
        ~(MEM:A->(A)list->bool) (x:A)
         (if (x:A) = (h:A)
          then (t:(A)list)
          else (CONS:A->(A)list->(A)list) (h:A)
               ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))) /\
        (LIST_UNIQ:(A)list->bool)
        (if (x:A) = (h:A)
         then (t:(A)list)
         else (CONS:A->(A)list->(A)list) (h:A)
              ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)))
        ==> ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
            (LIST_UNIQ:(A)list->bool) (t:(A)list) [5]
    proof
      let x be A;
      (x:A) = (h:A)
      ==> ~(MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
          (LIST_UNIQ:(A)list->bool) (t:(A)list)
      ==> ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
          (LIST_UNIQ:(A)list->bool) (t:(A)list) [6]
      proof
        assume (x:A) = (h:A) [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [MEM; LIST_UNIQ]),4,7;
      ~((x:A) = (h:A))
      ==> ~(MEM:A->(A)list->bool) (x:A)
           ((CONS:A->(A)list->(A)list) (h:A)
           ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))) /\
          (LIST_UNIQ:(A)list->bool)
          ((CONS:A->(A)list->(A)list) (h:A)
          ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)))
      ==> ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
          (LIST_UNIQ:(A)list->bool) (t:(A)list) [8]
      proof
        assume ~((x:A) = (h:A)) [9];
        (LIST_UNIQ:(A)list->bool)
        ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))
        ==> ~(MEM:A->(A)list->bool) (h:A)
             ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))
        ==> ~(MEM:A->(A)list->bool) (x:A)
             ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))
        ==> ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
            (LIST_UNIQ:(A)list->bool) (t:(A)list) [10]
        proof
          assume (LIST_UNIQ:(A)list->bool)
                 ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) [11];
          assume ~(MEM:A->(A)list->bool) (h:A)
                  ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) [12];
          assume ~(MEM:A->(A)list->bool) (x:A)
                  ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) [13];
          ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM_DELETE1]),4,9,13,12,11;
          ~(MEM:A->(A)list->bool) (x:A)
           ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) /\
          (LIST_UNIQ:(A)list->bool)
          ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),9,13,12,11;
          ?(x:A).
              ~(MEM:A->(A)list->bool) (x:A)
               ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) /\
              (LIST_UNIQ:(A)list->bool)
              ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:A")),9,13,12,11,15;
          (LIST_UNIQ:(A)list->bool) (t:(A)list) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,9,13,12,11,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,9,13,12,11,14,17;
        ~(MEM:A->(A)list->bool) (x:A)
         ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) /\
        ~(MEM:A->(A)list->bool) (h:A)
         ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list)) /\
        (LIST_UNIQ:(A)list->bool)
        ((DELETE1:A->(A)list->(A)list) (x:A) (t:(A)list))
        ==> ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
            (LIST_UNIQ:(A)list->bool) (t:(A)list) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MEM; LIST_UNIQ]),4,9,18;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LIST_UNIQ; DELETE1; MEM]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LIST_UNIQ_APPEND = Miz3_inline.prove
 (`!l m. LIST_UNIQ (APPEND l m) <=>
         LIST_UNIQ l /\ LIST_UNIQ m /\
         !x. ~(MEM x l /\ MEM x m)`,
  ("@binding:Permutation/morelist.ml:225:4:LIST_UNIQ_APPEND:0", {miz|!(l:(?143861)list) (m:(?143861)list).
    (LIST_UNIQ:(?143861)list->bool)
    ((APPEND:(?143861)list->(?143861)list->(?143861)list)
     (l:(?143861)list)
    (m:(?143861)list)) =
    ((LIST_UNIQ:(?143861)list->bool) (l:(?143861)list) /\
     (LIST_UNIQ:(?143861)list->bool) (m:(?143861)list) /\
     (!(x:?143861).
          ~((MEM:?143861->(?143861)list->bool) (x:?143861)
            (l:(?143861)list) /\
            (MEM:?143861->(?143861)list->bool) (x:?143861)
            (m:(?143861)list)))) [1]
proof
  !(m:(?143861)list).
      (LIST_UNIQ:(?143861)list->bool)
      ((APPEND:(?143861)list->(?143861)list->(?143861)list) []
      (m:(?143861)list)) =
      ((LIST_UNIQ:(?143861)list->bool) [] /\
       (LIST_UNIQ:(?143861)list->bool) (m:(?143861)list) /\
       (!(x:?143861).
            ~((MEM:?143861->(?143861)list->bool) (x:?143861) [] /\
              (MEM:?143861->(?143861)list->bool) (x:?143861)
              (m:(?143861)list)))) [2]
    by ASM_REWRITE_TAC [APPEND; LIST_UNIQ; MEM; MEM_APPEND];
  !(h:?143861) (t:(?143861)list).
      (!(m:(?143861)list).
           (LIST_UNIQ:(?143861)list->bool)
           ((APPEND:(?143861)list->(?143861)list->(?143861)list)
            (t:(?143861)list)
           (m:(?143861)list)) =
           ((LIST_UNIQ:(?143861)list->bool) (t:(?143861)list) /\
            (LIST_UNIQ:(?143861)list->bool) (m:(?143861)list) /\
            (!(x:?143861).
                 ~((MEM:?143861->(?143861)list->bool) (x:?143861)
                   (t:(?143861)list) /\
                   (MEM:?143861->(?143861)list->bool) (x:?143861)
                   (m:(?143861)list)))))
      ==> (!(m:(?143861)list).
               (LIST_UNIQ:(?143861)list->bool)
               ((APPEND:(?143861)list->(?143861)list->(?143861)list)
                ((CONS:?143861->(?143861)list->(?143861)list)
                 (h:?143861)
                (t:(?143861)list))
               (m:(?143861)list)) =
               ((LIST_UNIQ:(?143861)list->bool)
                ((CONS:?143861->(?143861)list->(?143861)list)
                 (h:?143861)
                (t:(?143861)list)) /\
                (LIST_UNIQ:(?143861)list->bool) (m:(?143861)list) /\
                (!(x:?143861).
                     ~((MEM:?143861->(?143861)list->bool) (x:?143861)
                       ((CONS:?143861->(?143861)list->(?143861)list)
                        (h:?143861)
                       (t:(?143861)list)) /\
                       (MEM:?143861->(?143861)list->bool) (x:?143861)
                       (m:(?143861)list))))) [3]
  proof
    let h be ?143861;
    let t be (?143861)list;
    assume !(m:(?143861)list).
               (LIST_UNIQ:(?143861)list->bool)
               ((APPEND:(?143861)list->(?143861)list->(?143861)list)
                (t:(?143861)list)
               (m:(?143861)list)) =
               ((LIST_UNIQ:(?143861)list->bool) (t:(?143861)list) /\
                (LIST_UNIQ:(?143861)list->bool) (m:(?143861)list) /\
                (!(x:?143861).
                     ~((MEM:?143861->(?143861)list->bool) (x:?143861)
                       (t:(?143861)list) /\
                       (MEM:?143861->(?143861)list->bool) (x:?143861)
                       (m:(?143861)list)))) [4];
    !(m:(?143861)list).
        (~((MEM:?143861->(?143861)list->bool) (h:?143861)
           (t:(?143861)list) \/
           (MEM:?143861->(?143861)list->bool) (h:?143861)
           (m:(?143861)list)) /\
         (LIST_UNIQ:(?143861)list->bool) (t:(?143861)list) /\
         (LIST_UNIQ:(?143861)list->bool) (m:(?143861)list) /\
         (!(x:?143861).
              ~((MEM:?143861->(?143861)list->bool) (x:?143861)
                (t:(?143861)list) /\
                (MEM:?143861->(?143861)list->bool) (x:?143861)
                (m:(?143861)list)))) =
        ((~(MEM:?143861->(?143861)list->bool) (h:?143861)
           (t:(?143861)list) /\
          (LIST_UNIQ:(?143861)list->bool) (t:(?143861)list)) /\
         (LIST_UNIQ:(?143861)list->bool) (m:(?143861)list) /\
         (!(x:?143861).
              ~(((x:?143861) = (h:?143861) \/
                 (MEM:?143861->(?143861)list->bool) (x:?143861)
                 (t:(?143861)list)) /\
                (MEM:?143861->(?143861)list->bool) (x:?143861)
                (m:(?143861)list)))) [5]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [APPEND; LIST_UNIQ; MEM; MEM_APPEND]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*  Lists and finite sets.                                                   *)
(* ------------------------------------------------------------------------- *)

let CARD_LENGTH = Miz3_inline.prove
  (`!l:A list. CARD (set_of_list l) <= LENGTH l`,
   ("@binding:Permutation/morelist.ml:236:4:CARD_LENGTH:0", {miz|!(l:(A)list).
    (CARD:(A->bool)->num) ((set_of_list:(A)list->A->bool) (l:(A)list)) <=
    (LENGTH:(A)list->num) (l:(A)list) [1]
proof
  (CARD:(A->bool)->num) ((set_of_list:(A)list->A->bool) []) <=
  (LENGTH:(A)list->num) [] [2]
    by SIMP_TAC [set_of_list; CARD_CLAUSES; LENGTH; FINITE_SET_OF_LIST; ARITH];
  !(h:A) (t:(A)list).
      (CARD:(A->bool)->num)
      ((set_of_list:(A)list->A->bool) (t:(A)list)) <=
      (LENGTH:(A)list->num) (t:(A)list)
      ==> (CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) <=
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (CARD:(A->bool)->num)
           ((set_of_list:(A)list->A->bool) (t:(A)list)) <=
           (LENGTH:(A)list->num) (t:(A)list) [4];
    (h:A) IN (set_of_list:(A)list->A->bool) (t:(A)list)
    ==> (CARD:(A->bool)->num)
        ((set_of_list:(A)list->A->bool) (t:(A)list)) <=
        (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [5]
    proof
      assume (h:A) IN (set_of_list:(A)list->A->bool) (t:(A)list) [6];
      (LENGTH:(A)list->num) (t:(A)list) <=
      (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,6;
      (CARD:(A->bool)->num)
      ((set_of_list:(A)list->A->bool) (t:(A)list)) <=
      (LENGTH:(A)list->num) (t:(A)list) /\
      (LENGTH:(A)list->num) (t:(A)list) <=
      (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,7;
      ?(n:num).
          (CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool) (t:(A)list)) <=
          (n:num) /\
          (n:num) <= (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "LENGTH (t:A list)")),4,6,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,6,9;
    ~((h:A) IN (set_of_list:(A)list->A->bool) (t:(A)list))
    ==> (SUC:num->num)
        ((CARD:(A->bool)->num)
        ((set_of_list:(A)list->A->bool) (t:(A)list))) <=
        (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [10]
    proof
      assume ~((h:A) IN (set_of_list:(A)list->A->bool) (t:(A)list)) [11];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LE_SUC]),4,11;
    (if (h:A) IN (set_of_list:(A)list->A->bool) (t:(A)list)
     then (CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool) (t:(A)list))
     else (SUC:num->num)
          ((CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool) (t:(A)list)))) <=
    (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [set_of_list; CARD_CLAUSES; LENGTH; FINITE_SET_OF_LIST; ARITH]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LIST_UNIQ_CARD_LENGTH = Miz3_inline.prove
  (`!l:A list. LIST_UNIQ l <=> CARD (set_of_list l) = LENGTH l`,
   ("@binding:Permutation/morelist.ml:246:4:LIST_UNIQ_CARD_LENGTH:0", {miz|!(l:(A)list).
    (LIST_UNIQ:(A)list->bool) (l:(A)list) =
    (CARD:(A->bool)->num) ((set_of_list:(A)list->A->bool) (l:(A)list)) =
    (LENGTH:(A)list->num) (l:(A)list) [1]
proof
  (LIST_UNIQ:(A)list->bool) [] =
  (CARD:(A->bool)->num) ((set_of_list:(A)list->A->bool) []) =
  (LENGTH:(A)list->num) [] [2] by SIMP_TAC
  [LIST_UNIQ;
  set_of_list;
  FINITE_SET_OF_LIST;
  LENGTH;
  CARD_CLAUSES;
  IN_SET_OF_LIST];
  !(h:A) (t:(A)list).
      (LIST_UNIQ:(A)list->bool) (t:(A)list) =
      (CARD:(A->bool)->num)
      ((set_of_list:(A)list->A->bool) (t:(A)list)) =
      (LENGTH:(A)list->num) (t:(A)list)
      ==> (LIST_UNIQ:(A)list->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (LIST_UNIQ:(A)list->bool) (t:(A)list) =
           (CARD:(A->bool)->num)
           ((set_of_list:(A)list->A->bool) (t:(A)list)) =
           (LENGTH:(A)list->num) (t:(A)list) [4];
    (MEM:A->(A)list->bool) (h:A) (t:(A)list)
    ==> (~(T:bool) /\
         (CARD:(A->bool)->num)
         ((set_of_list:(A)list->A->bool) (t:(A)list)) =
         (LENGTH:(A)list->num) (t:(A)list)) =
        (CARD:(A->bool)->num)
        ((set_of_list:(A)list->A->bool) (t:(A)list)) =
        (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [5]
    proof
      assume (MEM:A->(A)list->bool) (h:A) (t:(A)list) [6];
      (CARD:(A->bool)->num)
      ((set_of_list:(A)list->A->bool) (t:(A)list)) <=
      (LENGTH:(A)list->num) (t:(A)list)
      ==> ~((CARD:(A->bool)->num)
            ((set_of_list:(A)list->A->bool) (t:(A)list)) =
            (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))) [7]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),6;
      ~((CARD:(A->bool)->num)
        ((set_of_list:(A)list->A->bool) (t:(A)list)) =
        (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "t:A list") CARD_LENGTH)),6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUC_INJ]),6,8;
    ~(MEM:A->(A)list->bool) (h:A) (t:(A)list)
    ==> (~(F:bool) /\
         (CARD:(A->bool)->num)
         ((set_of_list:(A)list->A->bool) (t:(A)list)) =
         (LENGTH:(A)list->num) (t:(A)list)) =
        (SUC:num->num)
        ((CARD:(A->bool)->num)
        ((set_of_list:(A)list->A->bool) (t:(A)list))) =
        (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [9]
    proof
      assume ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) [10];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SUC_INJ]),10;
    (~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
     (CARD:(A->bool)->num) ((set_of_list:(A)list->A->bool) (t:(A)list)) =
     (LENGTH:(A)list->num) (t:(A)list)) =
    (if (MEM:A->(A)list->bool) (h:A) (t:(A)list)
     then (CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool) (t:(A)list))
     else (SUC:num->num)
          ((CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool) (t:(A)list)))) =
    (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [11]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),5,9;
    (~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
     (LIST_UNIQ:(A)list->bool) (t:(A)list)) =
    (if (MEM:A->(A)list->bool) (h:A) (t:(A)list)
     then (CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool) (t:(A)list))
     else (SUC:num->num)
          ((CARD:(A->bool)->num)
          ((set_of_list:(A)list->A->bool) (t:(A)list)))) =
    (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM SUBST1_TAC),4,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [LIST_UNIQ;
  set_of_list;
  FINITE_SET_OF_LIST;
  LENGTH;
  CARD_CLAUSES;
  IN_SET_OF_LIST]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LIST_UNIQ_LIST_OF_SET = Miz3_inline.prove
 (`!s. FINITE s ==> LIST_UNIQ(list_of_set s)`,
  ("@binding:Permutation/morelist.ml:254:4:LIST_UNIQ_LIST_OF_SET:0", {miz|!(s:?143907->bool).
    (FINITE:(?143907->bool)->bool) (s:?143907->bool)
    ==> (LIST_UNIQ:(?143907)list->bool)
        ((list_of_set:(?143907->bool)->(?143907)list)
        (s:?143907->bool)) [1] by SIMP_TAC [LIST_UNIQ_CARD_LENGTH; SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET];
|miz}));;

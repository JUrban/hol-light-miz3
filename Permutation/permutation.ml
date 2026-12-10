(* ========================================================================= *)
(*  Permuted lists and finite permutations.                                  *)
(*                                                                           *)
(*  Author: Marco Maggesi                                                    *)
(*          University of Florence, Italy                                    *)
(*          http://www.math.unifi.it/~maggesi/                               *)
(*                                                                           *)
(*          (c) Copyright, Marco Maggesi, 2005-2007                          *)
(* ========================================================================= *)

needs "Permutation/permuted.ml";;

(* ------------------------------------------------------------------------- *)
(*  Permutation that reverse a list.                                         *)
(* ------------------------------------------------------------------------- *)

let REVPERM = define
  `REVPERM 0 = [] /\
   REVPERM (SUC n) = n :: REVPERM n`;;

let MEM_REVPERM = Miz3_inline.prove
  (`!n m. MEM m (REVPERM n) <=> m < n`,
   ("@binding:Permutation/permutation.ml:21:4:MEM_REVPERM:0", {miz|!(n:num) (m:num).
    (MEM:num->(num)list->bool) (m:num)
    ((REVPERM:num->(num)list) (n:num)) =
    ((m:num) < (n:num)) [1]
proof
  !(m:num).
      (MEM:num->(num)list->bool) (m:num) ((REVPERM:num->(num)list) 0) =
      ((m:num) < 0) [2] by ASM_REWRITE_TAC [REVPERM; MEM; LT];
  !(n:num).
      (!(m:num).
           (MEM:num->(num)list->bool) (m:num)
           ((REVPERM:num->(num)list) (n:num)) =
           ((m:num) < (n:num)))
      ==> (!(m:num).
               (MEM:num->(num)list->bool) (m:num)
               ((REVPERM:num->(num)list) ((SUC:num->num) (n:num))) =
               ((m:num) < (SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume !(m:num).
               (MEM:num->(num)list->bool) (m:num)
               ((REVPERM:num->(num)list) (n:num)) =
               ((m:num) < (n:num)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REVPERM; MEM; LT]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LIST_UNIQ_REVPERM = Miz3_inline.prove
  (`!n. LIST_UNIQ (REVPERM n)`,
   ("@binding:Permutation/permutation.ml:25:4:LIST_UNIQ_REVPERM:0", {miz|!(n:num).
    (LIST_UNIQ:(num)list->bool) ((REVPERM:num->(num)list) (n:num)) [1]
proof
  (LIST_UNIQ:(num)list->bool) ((REVPERM:num->(num)list) 0) [2]
    by ASM_REWRITE_TAC [REVPERM; LIST_UNIQ; MEM_REVPERM];
  !(n:num).
      (LIST_UNIQ:(num)list->bool) ((REVPERM:num->(num)list) (n:num))
      ==> (LIST_UNIQ:(num)list->bool)
          ((REVPERM:num->(num)list) ((SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume (LIST_UNIQ:(num)list->bool)
           ((REVPERM:num->(num)list) (n:num)) [4];
    ~((n:num) < (n:num)) [5] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REVPERM; LIST_UNIQ; MEM_REVPERM]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let DELETE1_REVPERM = Miz3_inline.prove
  (`!n. DELETE1 n (REVPERM (SUC n)) = REVPERM n`,
   ("@binding:Permutation/permutation.ml:30:4:DELETE1_REVPERM:0", {miz|!(n:num).
    (DELETE1:num->(num)list->(num)list) (n:num)
    ((REVPERM:num->(num)list) ((SUC:num->num) (n:num))) =
    (REVPERM:num->(num)list) (n:num) [1]
proof
  (DELETE1:num->(num)list->(num)list) 0
  ((REVPERM:num->(num)list) ((SUC:num->num) 0)) =
  (REVPERM:num->(num)list) 0 [2]
    by ASM_REWRITE_TAC [REVPERM; DELETE1; MEM];
  !(n:num).
      (DELETE1:num->(num)list->(num)list) (n:num)
      ((REVPERM:num->(num)list) ((SUC:num->num) (n:num))) =
      (REVPERM:num->(num)list) (n:num)
      ==> (DELETE1:num->(num)list->(num)list) ((SUC:num->num) (n:num))
          ((REVPERM:num->(num)list)
          ((SUC:num->num) ((SUC:num->num) (n:num)))) =
          (REVPERM:num->(num)list) ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (DELETE1:num->(num)list->(num)list) (n:num)
           ((REVPERM:num->(num)list) ((SUC:num->num) (n:num))) =
           (REVPERM:num->(num)list) (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REVPERM; DELETE1; MEM]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let COUNT_REVPERM = Miz3_inline.prove
  (`!n i. COUNT i (REVPERM n) = if i < n then 1 else 0`,
   ("@binding:Permutation/permutation.ml:34:4:COUNT_REVPERM:0", {miz|!(n:num) (i:num).
    (COUNT:num->(num)list->num) (i:num)
    ((REVPERM:num->(num)list) (n:num)) =
    (if (i:num) < (n:num) then 1 else 0) [1]
proof
  !(i:num). 0 = (if (i:num) < 0 then 1 else 0) [2] by ARITH_TAC;
  !(i:num).
      (COUNT:num->(num)list->num) (i:num) ((REVPERM:num->(num)list) 0) =
      (if (i:num) < 0 then 1 else 0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [REVPERM; COUNT]),2;
  !(n:num).
      (!(i:num).
           (COUNT:num->(num)list->num) (i:num)
           ((REVPERM:num->(num)list) (n:num)) =
           (if (i:num) < (n:num) then 1 else 0))
      ==> (!(i:num).
               (COUNT:num->(num)list->num) (i:num)
               ((REVPERM:num->(num)list) ((SUC:num->num) (n:num))) =
               (if (i:num) < (SUC:num->num) (n:num) then 1 else 0)) [4]
  proof
    let n be num;
    assume !(i:num).
               (COUNT:num->(num)list->num) (i:num)
               ((REVPERM:num->(num)list) (n:num)) =
               (if (i:num) < (n:num) then 1 else 0) [5];
    !(i:num).
        (if (i:num) = (n:num)
         then (SUC:num->num) (if (i:num) < (n:num) then 1 else 0)
         else if (i:num) < (n:num) then 1 else 0) =
        (if (i:num) < (SUC:num->num) (n:num) then 1 else 0) [6]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REVPERM; COUNT]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let SET_OF_LIST_REVPERM = Miz3_inline.prove
  (`!n. set_of_list (REVPERM n) = {m | m < n}`,
   ("@binding:Permutation/permutation.ml:38:4:SET_OF_LIST_REVPERM:0", {miz|!(n:num).
    (set_of_list:(num)list->num->bool)
    ((REVPERM:num->(num)list) (n:num)) =
    {(m:num) | (m:num) < (n:num)} [1]
proof
  (set_of_list:(num)list->num->bool) ((REVPERM:num->(num)list) 0) =
  {(m:num) | (m:num) < 0} [2] by ASM_REWRITE_TAC
  [REVPERM;
  set_of_list;
  LT;
  EMPTY_GSPEC;
  EXTENSION;
  IN_INSERT;
  IN_ELIM_THM;
  NOT_IN_EMPTY];
  !(n:num).
      (set_of_list:(num)list->num->bool)
      ((REVPERM:num->(num)list) (n:num)) =
      {(m:num) | (m:num) < (n:num)}
      ==> (set_of_list:(num)list->num->bool)
          ((REVPERM:num->(num)list) ((SUC:num->num) (n:num))) =
          {(m:num) | (m:num) < (SUC:num->num) (n:num)} [3]
  proof
    let n be num;
    assume (set_of_list:(num)list->num->bool)
           ((REVPERM:num->(num)list) (n:num)) =
           {(m:num) | (m:num) < (n:num)} [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [REVPERM;
  set_of_list;
  LT;
  EMPTY_GSPEC;
  EXTENSION;
  IN_INSERT;
  IN_ELIM_THM;
  NOT_IN_EMPTY]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(*  Permutations.                                                            *)
(* ------------------------------------------------------------------------- *)

let PERMUTATION = new_definition
  `!l. PERMUTATION l <=> REVPERM (LENGTH l) PERMUTED l`;;

let PERMUTATION_NIL = Miz3_inline.prove
  (`PERMUTATION []`,
   ("@binding:Permutation/permutation.ml:51:4:PERMUTATION_NIL:0", {miz|(PERMUTATION:(num)list->bool) [] [1] by REWRITE_TAC [PERMUTATION; LENGTH; REVPERM; PERMUTED_RULES];
|miz}));;

let PERMUTATION_LIST_UNIQ = Miz3_inline.prove
  (`!l. PERMUTATION l ==> LIST_UNIQ l`,
   ("@binding:Permutation/permutation.ml:55:4:PERMUTATION_LIST_UNIQ:0", {miz|!(l:(num)list).
    (PERMUTATION:(num)list->bool) (l:(num)list)
    ==> (LIST_UNIQ:(num)list->bool) (l:(num)list) [1] by MESON_TAC [PERMUTATION; PERMUTED_LIST_UNIQ; LIST_UNIQ_REVPERM];
|miz}));;

let PERMUTATION_MEM = Miz3_inline.prove
  (`!l. PERMUTATION l ==> (!i. MEM i l <=> i < LENGTH l)`,
   ("@binding:Permutation/permutation.ml:59:4:PERMUTATION_MEM:0", {miz|!(l:(num)list).
    (PERMUTATION:(num)list->bool) (l:(num)list)
    ==> (!(i:num).
             (MEM:num->(num)list->bool) (i:num) (l:(num)list) =
             ((i:num) < (LENGTH:(num)list->num) (l:(num)list))) [1]
proof
  !(l:(num)list).
      (REVPERM:num->(num)list) ((LENGTH:(num)list->num) (l:(num)list)) PERMUTED
      (l:(num)list)
      ==> (!(i:num).
               (MEM:num->(num)list->bool) (i:num) (l:(num)list) =
               ((i:num) < (LENGTH:(num)list->num) (l:(num)list))) [2]
    by MESON_TAC [MEM_REVPERM; PERMUTED_MEM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PERMUTATION]),2;
|miz}));;

let PERMUTATION_COUNT = Miz3_inline.prove
  (`!l. PERMUTATION l <=> (!x. COUNT x l = if x < LENGTH l then 1 else 0)`,
   ("@binding:Permutation/permutation.ml:64:4:PERMUTATION_COUNT:0", {miz|!(l:(num)list).
    (PERMUTATION:(num)list->bool) (l:(num)list) =
    (!(x:num).
         (COUNT:num->(num)list->num) (x:num) (l:(num)list) =
         (if (x:num) < (LENGTH:(num)list->num) (l:(num)list)
          then 1
          else 0)) [1]
proof
  !(l:(num)list).
      (!(x:num).
           (if (x:num) < (LENGTH:(num)list->num) (l:(num)list)
            then 1
            else 0) =
           (COUNT:num->(num)list->num) (x:num) (l:(num)list)) =
      (!(x:num).
           (COUNT:num->(num)list->num) (x:num) (l:(num)list) =
           (if (x:num) < (LENGTH:(num)list->num) (l:(num)list)
            then 1
            else 0)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PERMUTATION; PERMUTED_COUNT; COUNT_REVPERM]),2;
|miz}));;

let LIST_UNIQ_PERMUTED_SET_OF_LIST = Miz3_inline.prove
  (`!l1 l2. LIST_UNIQ l1 /\ LIST_UNIQ l2
           ==> (l1 PERMUTED l2 <=> set_of_list l1 = set_of_list l2)`,
   ("@binding:Permutation/permutation.ml:69:4:LIST_UNIQ_PERMUTED_SET_OF_LIST:0", {miz|!(l1:(?144999)list) (l2:(?144999)list).
    (LIST_UNIQ:(?144999)list->bool) (l1:(?144999)list) /\
    (LIST_UNIQ:(?144999)list->bool) (l2:(?144999)list)
    ==> ((l1:(?144999)list) PERMUTED (l2:(?144999)list)) =
        (set_of_list:(?144999)list->?144999->bool) (l1:(?144999)list) =
        (set_of_list:(?144999)list->?144999->bool) (l2:(?144999)list) [1]
proof
  !(l1:(?144999)list) (l2:(?144999)list).
      (!(x:?144999).
           (COUNT:?144999->(?144999)list->num) (x:?144999)
           (l2:(?144999)list) =
           (if (MEM:?144999->(?144999)list->bool) (x:?144999)
               (l2:(?144999)list)
            then 1
            else 0))
      ==> (!(x:?144999).
               (COUNT:?144999->(?144999)list->num) (x:?144999)
               (l1:(?144999)list) =
               (if (MEM:?144999->(?144999)list->bool) (x:?144999)
                   (l1:(?144999)list)
                then 1
                else 0))
      ==> ((l1:(?144999)list) PERMUTED (l2:(?144999)list)) =
          (set_of_list:(?144999)list->?144999->bool) (l1:(?144999)list) =
          (set_of_list:(?144999)list->?144999->bool) (l2:(?144999)list) [2]
  proof
    let l1 l2 be (?144999)list;
    assume !(x:?144999).
               (COUNT:?144999->(?144999)list->num) (x:?144999)
               (l2:(?144999)list) =
               (if (MEM:?144999->(?144999)list->bool) (x:?144999)
                   (l2:(?144999)list)
                then 1
                else 0) [3];
    assume !(x:?144999).
               (COUNT:?144999->(?144999)list->num) (x:?144999)
               (l1:(?144999)list) =
               (if (MEM:?144999->(?144999)list->bool) (x:?144999)
                   (l1:(?144999)list)
                then 1
                else 0) [4];
    (!(x:?144999).
         (if (MEM:?144999->(?144999)list->bool) (x:?144999)
             (l1:(?144999)list)
          then 1
          else 0) =
         (if (MEM:?144999->(?144999)list->bool) (x:?144999)
             (l2:(?144999)list)
          then 1
          else 0)) =
    (!(x:?144999).
         ~((if (MEM:?144999->(?144999)list->bool) (x:?144999)
               (l1:(?144999)list)
            then 1
            else 0) =
           0) =
         ~((if (MEM:?144999->(?144999)list->bool) (x:?144999)
               (l2:(?144999)list)
            then 1
            else 0) =
           0)) [5] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
    (!(x:?144999).
         (COUNT:?144999->(?144999)list->num) (x:?144999)
         (l1:(?144999)list) =
         (COUNT:?144999->(?144999)list->num) (x:?144999)
         (l2:(?144999)list)) =
    (!(x:?144999).
         ~((COUNT:?144999->(?144999)list->num) (x:?144999)
           (l1:(?144999)list) =
           0) =
         ~((COUNT:?144999->(?144999)list->num) (x:?144999)
           (l2:(?144999)list) =
           0)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_SET_OF_LIST; PERMUTED_COUNT; MEM_COUNT]),4,3,6;
  !(l1:(?144999)list) (l2:(?144999)list).
      (!(x:?144999).
           (COUNT:?144999->(?144999)list->num) (x:?144999)
           (l1:(?144999)list) =
           (if (MEM:?144999->(?144999)list->bool) (x:?144999)
               (l1:(?144999)list)
            then 1
            else 0)) /\
      (!(x:?144999).
           (COUNT:?144999->(?144999)list->num) (x:?144999)
           (l2:(?144999)list) =
           (if (MEM:?144999->(?144999)list->bool) (x:?144999)
               (l2:(?144999)list)
            then 1
            else 0))
      ==> ((l1:(?144999)list) PERMUTED (l2:(?144999)list)) =
          (set_of_list:(?144999)list->?144999->bool) (l1:(?144999)list) =
          (set_of_list:(?144999)list->?144999->bool) (l2:(?144999)list) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LIST_UNIQ_COUNT]),7;
|miz}));;

let PERMUTED_LENGTH_MEM = Miz3_inline.prove
 (`!l l':A list.
        LIST_UNIQ l /\ LENGTH l = LENGTH l' /\ (!x. MEM x l <=> MEM x l')
        ==> l PERMUTED l'`,
  ("@binding:Permutation/permutation.ml:76:4:PERMUTED_LENGTH_MEM:0", {miz|!(l:(A)list) (l':(A)list).
    (LIST_UNIQ:(A)list->bool) (l:(A)list) /\
    (LENGTH:(A)list->num) (l:(A)list) =
    (LENGTH:(A)list->num) (l':(A)list) /\
    (!(x:A).
         (MEM:A->(A)list->bool) (x:A) (l:(A)list) =
         (MEM:A->(A)list->bool) (x:A) (l':(A)list))
    ==> (l:(A)list) PERMUTED (l':(A)list) [1]
proof
  !(l:(A)list) (l':(A)list).
      (LIST_UNIQ:(A)list->bool) (l:(A)list) /\
      (LENGTH:(A)list->num) (l:(A)list) =
      (LENGTH:(A)list->num) (l':(A)list) /\
      (set_of_list:(A)list->A->bool) (l:(A)list) =
      (set_of_list:(A)list->A->bool) (l':(A)list)
      ==> (l:(A)list) PERMUTED (l':(A)list) [2]
    by ASM_MESON_TAC [LIST_UNIQ_CARD_LENGTH; LIST_UNIQ_PERMUTED_SET_OF_LIST];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IN_SET_OF_LIST; GSYM EXTENSION]),2;
|miz}));;

let PERMUTATION_SET_OF_LIST = Miz3_inline.prove
  (`!l. PERMUTATION l <=> set_of_list l = {n | n < LENGTH l}`,
   ("@binding:Permutation/permutation.ml:83:4:PERMUTATION_SET_OF_LIST:0", {miz|!(l:(num)list).
    (PERMUTATION:(num)list->bool) (l:(num)list) =
    (set_of_list:(num)list->num->bool) (l:(num)list) =
    {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)} [1]
proof
  let l be (num)list;
  (PERMUTATION:(num)list->bool) (l:(num)list)
  ==> (set_of_list:(num)list->num->bool) (l:(num)list) =
      {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)} [2]
  proof
    assume (PERMUTATION:(num)list->bool) (l:(num)list) [3];
    (set_of_list:(num)list->num->bool) (l:(num)list) =
    (set_of_list:(num)list->num->bool)
    ((REVPERM:num->(num)list) ((LENGTH:(num)list->num) (l:(num)list))) [4] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [LIST_UNIQ_PERMUTED_SET_OF_LIST;
  PERMUTATION;
  PERMUTED_LIST_UNIQ;
  LIST_UNIQ_REVPERM]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM SET_OF_LIST_REVPERM]),3,4;
  (set_of_list:(num)list->num->bool) (l:(num)list) =
  {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)}
  ==> (PERMUTATION:(num)list->bool) (l:(num)list) [5]
  proof
    assume (set_of_list:(num)list->num->bool) (l:(num)list) =
           {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)} [6];
    (CARD:(num->bool)->num)
    {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)} =
    (LENGTH:(num)list->num) (l:(num)list) [7]
      by REWRITE_TAC [CARD_NUMSEG_LT];
    (CARD:(num->bool)->num)
    ((set_of_list:(num)list->num->bool) (l:(num)list)) =
    (LENGTH:(num)list->num) (l:(num)list) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM SUBST1_TAC),6,7;
    (LIST_UNIQ:(num)list->bool) (l:(num)list) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LIST_UNIQ_CARD_LENGTH]),6,8;
    (LIST_UNIQ:(num)list->bool) (l:(num)list)
    ==> (REVPERM:num->(num)list)
        ((LENGTH:(num)list->num) (l:(num)list)) PERMUTED
        (l:(num)list) [10]
    proof
      assume (LIST_UNIQ:(num)list->bool) (l:(num)list) [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [SET_OF_LIST_REVPERM; LIST_UNIQ_REVPERM; LIST_UNIQ_PERMUTED_SET_OF_LIST]),6,11;
    (REVPERM:num->(num)list) ((LENGTH:(num)list->num) (l:(num)list)) PERMUTED
    (l:(num)list) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (ASSERT_TAC (parse_term "LIST_UNIQ (l:num list)")),6,9,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PERMUTATION]),6,12;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,5;
|miz}));;

let MEM_PERMUTATION = Miz3_inline.prove
  (`!l. (!n. n < LENGTH l ==> MEM n l) ==> PERMUTATION l`,
   ("@binding:Permutation/permutation.ml:95:4:MEM_PERMUTATION:0", {miz|!(l:(num)list).
    (!(n:num).
         (n:num) < (LENGTH:(num)list->num) (l:(num)list)
         ==> (MEM:num->(num)list->bool) (n:num) (l:(num)list))
    ==> (PERMUTATION:(num)list->bool) (l:(num)list) [1]
proof
  let l be (num)list;
  assume !(n:num).
             (n:num) < (LENGTH:(num)list->num) (l:(num)list)
             ==> (MEM:num->(num)list->bool) (n:num) (l:(num)list) [2];
  {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)} SUBSET
  (set_of_list:(num)list->num->bool) (l:(num)list) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM; IN_SET_OF_LIST]),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((set_of_list :(num)list->num->bool) (l :(num)list))))
   ((((/\) :bool->bool->bool)
     ((((SUBSET) :(num->bool)->(num->bool)->bool)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((<) :num->num->bool) (n :num))
              ((LENGTH :(num)list->num) (l :(num)list)))) (n :num)))))))
      ((set_of_list :(num)list->num->bool) (l :(num)list))))
    ((((<=) :num->num->bool)
      ((CARD :(num->bool)->num)
       ((set_of_list :(num)list->num->bool) (l :(num)list))))
     ((CARD :(num->bool)->num)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((<) :num->num->bool) (n :num))
             ((LENGTH :(num)list->num) (l :(num)list)))) (n :num)))))))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINITE_SET_OF_LIST; CARD_NUMSEG_LT; CARD_LENGTH]),2,3;
  (set_of_list:(num)list->num->bool) (l:(num)list) =
  {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)} [5]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (GSYM CARD_SUBSET_LE)),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PERMUTATION_SET_OF_LIST]),2,5;
|miz}));;

let LIST_UNIQ_MEM_PERMUTATION = Miz3_inline.prove
  (`!l. LIST_UNIQ l /\ (!n. MEM n l ==> n < LENGTH l) ==> PERMUTATION l`,
   ("@binding:Permutation/permutation.ml:102:4:LIST_UNIQ_MEM_PERMUTATION:0", {miz|!(l:(num)list).
    (LIST_UNIQ:(num)list->bool) (l:(num)list) /\
    (!(n:num).
         (MEM:num->(num)list->bool) (n:num) (l:(num)list)
         ==> (n:num) < (LENGTH:(num)list->num) (l:(num)list))
    ==> (PERMUTATION:(num)list->bool) (l:(num)list) [1]
proof
  !(l:(num)list).
      (!(n:num).
           (MEM:num->(num)list->bool) (n:num) (l:(num)list)
           ==> (n:num) < (LENGTH:(num)list->num) (l:(num)list))
      ==> (CARD:(num->bool)->num)
          ((set_of_list:(num)list->num->bool) (l:(num)list)) =
          (LENGTH:(num)list->num) (l:(num)list)
      ==> (set_of_list:(num)list->num->bool) (l:(num)list) =
          {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)} [2]
  proof
    let l be (num)list;
    assume !(n:num).
               (MEM:num->(num)list->bool) (n:num) (l:(num)list)
               ==> (n:num) < (LENGTH:(num)list->num) (l:(num)list) [3];
    assume (CARD:(num->bool)->num)
           ((set_of_list:(num)list->num->bool) (l:(num)list)) =
           (LENGTH:(num)list->num) (l:(num)list) [4];
    ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((<) :num->num->bool) (n :num))
            ((LENGTH :(num)list->num) (l :(num)list)))) (n :num))))))))
    ((((/\) :bool->bool->bool)
     ((((SUBSET) :(num->bool)->(num->bool)->bool)
       ((set_of_list :(num)list->num->bool) (l :(num)list)))
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((<) :num->num->bool) (n :num))
             ((LENGTH :(num)list->num) (l :(num)list)))) (n :num))))))))
    ((((<=) :num->num->bool)
      ((CARD :(num->bool)->num)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((<) :num->num->bool) (n :num))
              ((LENGTH :(num)list->num) (l :(num)list)))) (n :num))))))))
     ((CARD :(num->bool)->num)
      ((set_of_list :(num)list->num->bool) (l :(num)list)))))) [5] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [FINITE_NUMSEG_LT;
  SUBSET;
  IN_ELIM_THM;
  IN_SET_OF_LIST;
  CARD_NUMSEG_LT;
  LE_REFL]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC CARD_SUBSET_LE),4,3,5;
  !(l:(num)list).
      (CARD:(num->bool)->num)
      ((set_of_list:(num)list->num->bool) (l:(num)list)) =
      (LENGTH:(num)list->num) (l:(num)list) /\
      (!(n:num).
           (MEM:num->(num)list->bool) (n:num) (l:(num)list)
           ==> (n:num) < (LENGTH:(num)list->num) (l:(num)list))
      ==> (set_of_list:(num)list->num->bool) (l:(num)list) =
          {(n:num) | (n:num) < (LENGTH:(num)list->num) (l:(num)list)} [6]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LIST_UNIQ_CARD_LENGTH; PERMUTATION_SET_OF_LIST]),6;
|miz}));;

let PERMUTATION_UNIQ_LT = Miz3_inline.prove
  (`!l. PERMUTATION l <=> LIST_UNIQ l /\ (!n. MEM n l ==> n < LENGTH l)`,
   ("@binding:Permutation/permutation.ml:109:4:PERMUTATION_UNIQ_LT:0", {miz|!(l:(num)list).
    (PERMUTATION:(num)list->bool) (l:(num)list) =
    ((LIST_UNIQ:(num)list->bool) (l:(num)list) /\
     (!(n:num).
          (MEM:num->(num)list->bool) (n:num) (l:(num)list)
          ==> (n:num) < (LENGTH:(num)list->num) (l:(num)list))) [1] by MESON_TAC [PERMUTATION_LIST_UNIQ; PERMUTATION_MEM; LIST_UNIQ_MEM_PERMUTATION];
|miz}));;

(* ========================================================================= *)
(* Miscellanea                                                               *)
(*                                                                           *)
(* (c) Copyright, Marco Maggesi, Cosimo Perini Brogi 2020-2022.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Theorem-tacticals.                                                        *)
(* ------------------------------------------------------------------------- *)

let THEN_GTCL (ttcl1:thm_tactical) (ttcl2:thm_tactical) : thm_tactical =
  fun ttac th -> ttcl1 ttac th THEN ttcl2 ttac th;;

let ORELSE_GTCL (ttcl1:thm_tactical) (ttcl2:thm_tactical) : thm_tactical =
  fun ttac th -> ttcl1 ttac th ORELSE ttcl2 ttac th;;

(* Già definita nella standard library. *)
let rec REPEAT_GTCL (ttcl:thm_tactical) : thm_tactical = fun ttac th g ->
    try ttcl (REPEAT_GTCL ttcl ttac) th g with Failure _ -> ttac th g;;

let LABEL_ASM_CASES_TAC s tm =
  ASM_CASES_TAC tm THEN POP_ASSUM (LABEL_TAC s);;

(* ------------------------------------------------------------------------- *)
(* Monadic bind for lists.                                                   *)
(* ------------------------------------------------------------------------- *)

let FLATMAP = new_recursive_definition list_RECURSION
  `(!f:A->B list. FLATMAP f [] = []) /\
   (!f:A->B list h t. FLATMAP f (CONS h t) = APPEND (f h) (FLATMAP f t))`;;

let MEM_FLATMAP = Miz3_inline.prove
 (`!x f:A->B list l. MEM x (FLATMAP f l) <=> ?y. MEM y l /\ MEM x (f y)`,
  ("@binding:GL/misc.ml:32:4:MEM_FLATMAP:0", {miz|!(x:B) (f:A->(B)list) (l:(A)list).
    (MEM:B->(B)list->bool) (x:B)
    ((FLATMAP:(A->(B)list)->(A)list->(B)list) (f:A->(B)list)
    (l:(A)list)) =
    (?(y:A).
         (MEM:A->(A)list->bool) (y:A) (l:(A)list) /\
         (MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (y:A))) [1]
proof
  let x be B;
  !(f:A->(B)list) (l:(A)list).
      (MEM:B->(B)list->bool) (x:B)
      ((FLATMAP:(A->(B)list)->(A)list->(B)list) (f:A->(B)list)
      (l:(A)list)) =
      (?(y:A).
           (MEM:A->(A)list->bool) (y:A) (l:(A)list) /\
           (MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (y:A))) [2]
  proof
    let f be A->(B)list;
    (MEM:B->(B)list->bool) (x:B)
    ((FLATMAP:(A->(B)list)->(A)list->(B)list) (f:A->(B)list) []) =
    (?(y:A).
         (MEM:A->(A)list->bool) (y:A) [] /\
         (MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (y:A))) [3]
      by ASM_REWRITE_TAC [FLATMAP; MEM; MEM_APPEND];
    !(h:A) (t:(A)list).
        (MEM:B->(B)list->bool) (x:B)
        ((FLATMAP:(A->(B)list)->(A)list->(B)list) (f:A->(B)list)
        (t:(A)list)) =
        (?(y:A).
             (MEM:A->(A)list->bool) (y:A) (t:(A)list) /\
             (MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (y:A)))
        ==> (MEM:B->(B)list->bool) (x:B)
            ((FLATMAP:(A->(B)list)->(A)list->(B)list) (f:A->(B)list)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
            (?(y:A).
                 (MEM:A->(A)list->bool) (y:A)
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
                 (MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (y:A))) [4]
    proof
      let h be A;
      let t be (A)list;
      assume (MEM:B->(B)list->bool) (x:B)
             ((FLATMAP:(A->(B)list)->(A)list->(B)list) (f:A->(B)list)
             (t:(A)list)) =
             (?(y:A).
                  (MEM:A->(A)list->bool) (y:A) (t:(A)list) /\
                  (MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (y:A))) [5];
      ((MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (h:A)) \/
       (?(y:A).
            (MEM:A->(A)list->bool) (y:A) (t:(A)list) /\
            (MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (y:A)))) =
      (?(y:A).
           ((y:A) = (h:A) \/ (MEM:A->(A)list->bool) (y:A) (t:(A)list)) /\
           (MEM:B->(B)list->bool) (x:B) ((f:A->(B)list) (y:A))) [6]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FLATMAP; MEM; MEM_APPEND]),5,6;
  qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Subtraction of lists: returns the first list without the elements         *)
(* occurring in the second list.                                             *)
(* ------------------------------------------------------------------------- *)

let LISTDIFF = new_definition
  `LISTDIFF l m = FILTER (\x:A. ~MEM x m) l`;;

let MEM_LISTDIFF = Miz3_inline.prove
 (`!x:A l m. MEM x (LISTDIFF l m) <=> MEM x l /\ ~MEM x m`,
  ("@binding:GL/misc.ml:45:4:MEM_LISTDIFF:0", {miz|!(x:A) (l:(A)list) (m:(A)list).
    (MEM:A->(A)list->bool) (x:A)
    ((LISTDIFF:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
    ((MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
     ~(MEM:A->(A)list->bool) (x:A) (m:(A)list)) [1]
proof
  !(x:A) (l:(A)list) (m:(A)list).
      (~(MEM:A->(A)list->bool) (x:A) (m:(A)list) /\
       (MEM:A->(A)list->bool) (x:A) (l:(A)list)) =
      ((MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
       ~(MEM:A->(A)list->bool) (x:A) (m:(A)list)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LISTDIFF; MEM_FILTER]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sublist relation.                                                         *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("SUBLIST",get_infix_status "SUBSET");;

let SUBLIST = new_definition
  `l SUBLIST m <=> (!x:A. MEM x l ==> MEM x m)`;;

let NIL_NOT_MEM = Miz3_inline.prove
 (`!l:A list. l = [] <=> !x. ~(MEM x l)`,
  ("@binding:GL/misc.ml:58:4:NIL_NOT_MEM:0", {miz|!(l:(A)list).
    ((l:(A)list) = []) =
    (!(x:A). ~(MEM:A->(A)list->bool) (x:A) (l:(A)list)) [1]
proof
  let l be (A)list;
  ((((=) :bool->bool->bool)
    ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list)))
   (((!) :(A->bool)->bool)
    (\(x :A).
     (((~) :bool->bool)
      (((MEM :A->(A)list->bool) (x :A)) (NIL :(A)list)))))) [2]
    by REWRITE_TAC [MEM; NOT_CONS_NIL];
  !(h:A) (t:(A)list).
      ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = []) =
      (!(x:A).
           ~(MEM:A->(A)list->bool) (x:A)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    ~(!(x:A). ~((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list))) [4]
      from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM; NOT_CONS_NIL]),4;
qed
  by MIZ3_HOL_BRANCHES [] 2 (STRUCT_CASES_TAC (SPEC (parse_term "l:A list") list_CASES)),2,3;
|miz}));;

let SUBLIST_NIL = Miz3_inline.prove
 (`!l:A list. l SUBLIST [] <=> l = []`,
  ("@binding:GL/misc.ml:63:4:SUBLIST_NIL:0", {miz|!(l:(A)list). ((l:(A)list) SUBLIST []) = (l:(A)list) = [] [1] by REWRITE_TAC [SUBLIST; MEM; NIL_NOT_MEM];
|miz}));;

let NIL_SUBLIST = Miz3_inline.prove
 (`!l:A list. [] SUBLIST l`,
  ("@binding:GL/misc.ml:67:4:NIL_SUBLIST:0", {miz|!(l:(A)list). [] SUBLIST (l:(A)list) [1] by REWRITE_TAC [SUBLIST; MEM];
|miz}));;

let SUBLIST_REFL = Miz3_inline.prove
 (`!l:A list. l SUBLIST l`,
  ("@binding:GL/misc.ml:71:4:SUBLIST_REFL:0", {miz|!(l:(A)list). (l:(A)list) SUBLIST (l:(A)list) [1] by REWRITE_TAC [SUBLIST];
|miz}));;

let CONS_SUBLIST = Miz3_inline.prove
 (`!h:A t l. CONS h t SUBLIST l <=> MEM h l /\ t SUBLIST l`,
  ("@binding:GL/misc.ml:75:4:CONS_SUBLIST:0", {miz|!(h:A) (t:(A)list) (l:(A)list).
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) SUBLIST (l:(A)list)) =
    ((MEM:A->(A)list->bool) (h:A) (l:(A)list) /\
     (t:(A)list) SUBLIST (l:(A)list)) [1]
proof
  !(h:A) (t:(A)list) (l:(A)list).
      (!(x:A).
           (x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)
           ==> (MEM:A->(A)list->bool) (x:A) (l:(A)list)) =
      ((MEM:A->(A)list->bool) (h:A) (l:(A)list) /\
       (!(x:A).
            (MEM:A->(A)list->bool) (x:A) (t:(A)list)
            ==> (MEM:A->(A)list->bool) (x:A) (l:(A)list))) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBLIST; MEM]),2;
|miz}));;

let SUBLIST_TRANS = Miz3_inline.prove
 (`!l m n. l SUBLIST m /\ m SUBLIST n ==> l SUBLIST n`,
  ("@binding:GL/misc.ml:79:4:SUBLIST_TRANS:0", {miz|!(l:(?177610)list) (m:(?177610)list) (n:(?177610)list).
    (l:(?177610)list) SUBLIST (m:(?177610)list) /\
    (m:(?177610)list) SUBLIST (n:(?177610)list)
    ==> (l:(?177610)list) SUBLIST (n:(?177610)list) [1]
proof
  !(l:(?177610)list) (m:(?177610)list) (n:(?177610)list).
      (!(x:?177610).
           (MEM:?177610->(?177610)list->bool) (x:?177610)
           (l:(?177610)list)
           ==> (MEM:?177610->(?177610)list->bool) (x:?177610)
               (m:(?177610)list)) /\
      (!(x:?177610).
           (MEM:?177610->(?177610)list->bool) (x:?177610)
           (m:(?177610)list)
           ==> (MEM:?177610->(?177610)list->bool) (x:?177610)
               (n:(?177610)list))
      ==> (!(x:?177610).
               (MEM:?177610->(?177610)list->bool) (x:?177610)
               (l:(?177610)list)
               ==> (MEM:?177610->(?177610)list->bool) (x:?177610)
                   (n:(?177610)list)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBLIST]),2;
|miz}));;

let LISTDIFF_SUBLIST = Miz3_inline.prove
 (`!l m:A list.  LISTDIFF m l SUBLIST m`,
  ("@binding:GL/misc.ml:83:4:LISTDIFF_SUBLIST:0", {miz|!(l:(A)list) (m:(A)list).
    (LISTDIFF:(A)list->(A)list->(A)list) (m:(A)list) (l:(A)list) SUBLIST
    (m:(A)list) [1]
proof
  !(l:(A)list) (m:(A)list) (x:A).
      (MEM:A->(A)list->bool) (x:A) (m:(A)list) /\
      ~(MEM:A->(A)list->bool) (x:A) (l:(A)list)
      ==> (MEM:A->(A)list->bool) (x:A) (m:(A)list) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBLIST; MEM_LISTDIFF]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lists without duplicates.                                                 *)
(* ------------------------------------------------------------------------- *)

let NOREPETITION = new_definition
  `NOREPETITION l <=> PAIRWISE (\x y:A. ~(x = y)) l`;;

let NOREPETITION_CLAUSES = Miz3_inline.prove
 (`NOREPETITION [] /\
   (!h:A t. NOREPETITION (CONS h t) <=> ~MEM h t /\ NOREPETITION t)`,
  ("@binding:GL/misc.ml:94:4:NOREPETITION_CLAUSES:0", {miz|(NOREPETITION:(?177652)list->bool) [] /\
(!(h:A) (t:(A)list).
     (NOREPETITION:(A)list->bool)
     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
     (~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
      (NOREPETITION:(A)list->bool) (t:(A)list))) [1]
proof
  !(h:A) (t:(A)list).
      ((!(x:A).
            (MEM:A->(A)list->bool) (x:A) (t:(A)list)
            ==> ~((h:A) = (x:A))) /\
       (PAIRWISE:(A->A->bool)->(A)list->bool)
       (\(x:A) (y:A). ~((x:A) = (y:A)))
       (t:(A)list)) =
      (~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
       (PAIRWISE:(A->A->bool)->(A)list->bool)
       (\(x:A) (y:A). ~((x:A) = (y:A)))
       (t:(A)list)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOREPETITION; PAIRWISE; GSYM ALL_MEM]),2;
|miz}));;

let NOREPETITION_LIST_OF_SET = Miz3_inline.prove
 (`!s:A->bool. FINITE s ==> NOREPETITION (list_of_set s)`,
  ("@binding:GL/misc.ml:99:4:NOREPETITION_LIST_OF_SET:0", {miz|!(s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (NOREPETITION:(A)list->bool)
        ((list_of_set:(A->bool)->(A)list) (s:A->bool)) [1]
proof
  let s be A->bool;
  assume (FINITE:(A->bool)->bool) (s:A->bool) [2];
  (s:A->bool) HAS_SIZE (CARD:(A->bool)->num) (s:A->bool) [3]
    by MIZ3_HOL_CONTEXT ["s"] (ASM_REWRITE_TAC [GSYM FINITE_HAS_SIZE]),2;
  (set_of_list:(A)list->A->bool)
  ((list_of_set:(A->bool)->(A)list) (s:A->bool)) HAS_SIZE
  (LENGTH:(A)list->num) ((list_of_set:(A->bool)->(A)list) (s:A->bool)) [4]
    by MIZ3_HOL_BRANCHES ["s"] 1 (ASM_SIMP_TAC [SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET]),2,3;
qed
  by MIZ3_HOL_BRANCHES ["s"] 1 (REWRITE_TAC [NOREPETITION; GSYM HAS_SIZE_SET_OF_LIST]),2,4;
|miz}));;

let EXISTS_NOREPETITION = Miz3_inline.prove
 (`!l:A list. ?m. NOREPETITION m /\ l SUBLIST m /\ m SUBLIST l`,
  ("@binding:GL/misc.ml:106:4:EXISTS_NOREPETITION:0", {miz|!(l:(A)list).
    ?(m:(A)list).
        (NOREPETITION:(A)list->bool) (m:(A)list) /\
        (l:(A)list) SUBLIST (m:(A)list) /\
        (m:(A)list) SUBLIST (l:(A)list) [1]
proof
  let l be (A)list;
  (!(x:A).
       (MEM:A->(A)list->bool) (x:A) (l:(A)list)
       ==> (MEM:A->(A)list->bool) (x:A)
           ((list_of_set:(A->bool)->(A)list)
           ((set_of_list:(A)list->A->bool) (l:(A)list)))) /\
  (!(x:A).
       (MEM:A->(A)list->bool) (x:A)
       ((list_of_set:(A->bool)->(A)list)
       ((set_of_list:(A)list->A->bool) (l:(A)list)))
       ==> (MEM:A->(A)list->bool) (x:A) (l:(A)list)) [2]
    by SIMP_TAC [MEM_LIST_OF_SET; FINITE_SET_OF_LIST; IN_SET_OF_LIST];
  (l:(A)list) SUBLIST
  (list_of_set:(A->bool)->(A)list)
  ((set_of_list:(A)list->A->bool) (l:(A)list)) /\
  (list_of_set:(A->bool)->(A)list)
  ((set_of_list:(A)list->A->bool) (l:(A)list)) SUBLIST
  (l:(A)list) [3] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBLIST]),2;
  (NOREPETITION:(A)list->bool)
  ((list_of_set:(A->bool)->(A)list)
  ((set_of_list:(A)list->A->bool) (l:(A)list))) /\
  (l:(A)list) SUBLIST
  (list_of_set:(A->bool)->(A)list)
  ((set_of_list:(A)list->A->bool) (l:(A)list)) /\
  (list_of_set:(A->bool)->(A)list)
  ((set_of_list:(A)list->A->bool) (l:(A)list)) SUBLIST
  (l:(A)list) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NOREPETITION_LIST_OF_SET; FINITE_SET_OF_LIST]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "list_of_set (set_of_list l):A list")),4;
|miz}));;

let NOREPETION_FILTER = Miz3_inline.prove
 (`!P l:A list. NOREPETITION l ==> NOREPETITION (FILTER P l)`,
  ("@binding:GL/misc.ml:113:4:NOREPETION_FILTER:0", {miz|!(P:A->bool) (l:(A)list).
    (NOREPETITION:(A)list->bool) (l:(A)list)
    ==> (NOREPETITION:(A)list->bool)
        ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (l:(A)list)) [1]
proof
  let P be A->bool;
  (NOREPETITION:(A)list->bool) []
  ==> (NOREPETITION:(A)list->bool)
      ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) []) [2]
    by ASM_SIMP_TAC [NOREPETITION_CLAUSES; FILTER; COND_ELIM_THM; MEM_FILTER];
  !(h:A) (t:(A)list).
      ((NOREPETITION:(A)list->bool) (t:(A)list)
       ==> (NOREPETITION:(A)list->bool)
           ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
           (t:(A)list)))
      ==> (NOREPETITION:(A)list->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (NOREPETITION:(A)list->bool)
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (NOREPETITION:(A)list->bool) (t:(A)list)
           ==> (NOREPETITION:(A)list->bool)
               ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               (t:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [NOREPETITION_CLAUSES; FILTER; COND_ELIM_THM; MEM_FILTER]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Further general results about lists:                                      *)
(* size of the set of lists with bounded length.                             *)
(* ------------------------------------------------------------------------- *)

let DELETE_HAS_SIZE = Miz3_inline.prove
 (`!s a:A n. s DELETE a HAS_SIZE n <=>
             a IN s /\ s HAS_SIZE SUC n \/
             ~(a IN s) /\ s HAS_SIZE n`,
  ("@binding:GL/misc.ml:123:4:DELETE_HAS_SIZE:0", {miz|!(s:A->bool) (a:A) (n:num).
    ((s:A->bool) DELETE (a:A) HAS_SIZE (n:num)) =
    ((a:A) IN (s:A->bool) /\
     (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) \/
     ~((a:A) IN (s:A->bool)) /\ (s:A->bool) HAS_SIZE (n:num)) [1]
proof
  !(a:A) (s:A->bool) (n:num).
      ((s:A->bool) DELETE (a:A) HAS_SIZE (n:num)) =
      ((a:A) IN (s:A->bool) /\
       (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) \/
       ~((a:A) IN (s:A->bool)) /\ (s:A->bool) HAS_SIZE (n:num)) [2]
  proof
    let a be A;
    let s be A->bool;
    let n be num;
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> ((FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) ((s:A->bool) DELETE (a:A)) = (n:num)) =
        ((a:A) IN (s:A->bool) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) (s:A->bool) = (SUC:num->num) (n:num) \/
         ~((a:A) IN (s:A->bool)) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) (s:A->bool) = (n:num)) [3]
    proof
      assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
      (a:A) IN (s:A->bool)
      ==> ((CARD:(A->bool)->num) (s:A->bool) - 1 = (n:num)) =
          ((T:bool) /\
           (CARD:(A->bool)->num) (s:A->bool) = (SUC:num->num) (n:num) \/
           ~(T:bool) /\ (CARD:(A->bool)->num) (s:A->bool) = (n:num)) [5]
      proof
        assume (a:A) IN (s:A->bool) [6];
        ~((s:A->bool) = {}) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [MEMBER_NOT_EMPTY]),4,6;
        ~((CARD:(A->bool)->num) (s:A->bool) = 0) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [CARD_EQ_0]),4,6,7;
        ((CARD:(A->bool)->num) (s:A->bool) - 1 = (n:num)) =
        (CARD:(A->bool)->num) (s:A->bool) =
        (SUC:num->num) (n:num) [9] by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "~(CARD (s:A->bool) = 0)")
  (fun th -> then_ (MP_TAC th) ARITH_TAC)),4,6,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,9;
      ~((a:A) IN (s:A->bool))
      ==> ((CARD:(A->bool)->num) (s:A->bool) = (n:num)) =
          ((F:bool) /\
           (CARD:(A->bool)->num) (s:A->bool) = (SUC:num->num) (n:num) \/
           ~(F:bool) /\ (CARD:(A->bool)->num) (s:A->bool) = (n:num)) [10]
      proof
        assume ~((a:A) IN (s:A->bool)) [11];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,11;
      ((if (a:A) IN (s:A->bool)
        then (CARD:(A->bool)->num) (s:A->bool) - 1
        else (CARD:(A->bool)->num) (s:A->bool)) =
       (n:num)) =
      ((a:A) IN (s:A->bool) /\
       (CARD:(A->bool)->num) (s:A->bool) = (SUC:num->num) (n:num) \/
       ~((a:A) IN (s:A->bool)) /\
       (CARD:(A->bool)->num) (s:A->bool) = (n:num)) [12]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CARD_DELETE]),4,12;
    ~(FINITE:(A->bool)->bool) (s:A->bool)
    ==> ((FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) ((s:A->bool) DELETE (a:A)) = (n:num)) =
        ((a:A) IN (s:A->bool) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) (s:A->bool) = (SUC:num->num) (n:num) \/
         ~((a:A) IN (s:A->bool)) /\
         (FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) (s:A->bool) = (n:num)) [13]
    proof
      assume ~(FINITE:(A->bool)->bool) (s:A->bool) [14];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CARD_DELETE]),14;
    ((FINITE:(A->bool)->bool) (s:A->bool) /\
     (CARD:(A->bool)->num) ((s:A->bool) DELETE (a:A)) = (n:num)) =
    ((a:A) IN (s:A->bool) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (CARD:(A->bool)->num) (s:A->bool) = (SUC:num->num) (n:num) \/
     ~((a:A) IN (s:A->bool)) /\
     (FINITE:(A->bool)->bool) (s:A->bool) /\
     (CARD:(A->bool)->num) (s:A->bool) = (n:num)) [15]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "FINITE (s:A->bool)")),3,13;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; FINITE_DELETE]),15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HAS_SIZE_LENGTH_EQ = Miz3_inline.prove
 (`!s m n.
     s HAS_SIZE m
     ==> {l | LENGTH l = n /\ !x:A. MEM x l ==> x IN s} HAS_SIZE m EXP n`,
  ("@binding:GL/misc.ml:134:4:HAS_SIZE_LENGTH_EQ:0", {miz|!(s:A->bool) (m:num) (n:num).
    (s:A->bool) HAS_SIZE (m:num)
    ==> {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                       (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))} HAS_SIZE
        (m:num) EXP (n:num) [1]
proof
  let s be A->bool;
  let m be num;
  (s:A->bool) HAS_SIZE (m:num)
  ==> {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = 0 /\
                     (!(x:A).
                          (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                          ==> (x:A) IN (s:A->bool))} HAS_SIZE
      (m:num) EXP 0 [2]
  proof
    assume (s:A->bool) HAS_SIZE (m:num) [3];
    (m:num) EXP 0 = (SUC:num->num) 0 [4]
      by MIZ3_HOL_CONTEXT ["s"] (REWRITE_TAC [EXP; ONE]),3;
    !(x:(A)list).
        ((x:(A)list) = [] /\
         (!(x':A).
              (MEM:A->(A)list->bool) (x':A) (x:(A)list)
              ==> (x':A) IN (s:A->bool))) =
        (x:(A)list) =
        [] [5] by MIZ3_HOL_CONTEXT ["s"] (MESON_TAC [MEM]),3;
    {(l:(A)list) | (l:(A)list) = [] /\
                   (!(x:A).
                        (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                        ==> (x:A) IN (s:A->bool))} =
    {[]} [6]
      by MIZ3_HOL_BRANCHES ["s"] 1 (REWRITE_TAC [EXTENSION; IN_SING; IN_ELIM_THM]),3,5;
    ((((/\) :bool->bool->bool)
    ((((=) :((A)list->bool)->((A)list->bool)->bool) (EMPTY :(A)list->bool))
    (EMPTY :(A)list->bool)))
    ((((/\) :bool->bool->bool)
    (((~) :bool->bool)
    ((((IN) :(A)list->((A)list->bool)->bool) (NIL :(A)list))
    (EMPTY :(A)list->bool))))
    ((((=) :((A)list->bool)->((A)list->bool)->bool)
    ((GSPEC :((A)list->bool)->(A)list->bool)
    (\(v :(A)list).
    (((?) :((A)list->bool)->bool)
    (\(l :(A)list).
    ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool) ((LENGTH :(A)list->num) (l :(A)list)))
       ((NUMERAL :num->num) (_0 :num))))
     (((!) :(A->bool)->bool)
      (\(x :A).
       ((((==>) :bool->bool->bool)
         (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
        ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
    (l :(A)list)))))))
    ((((INSERT) :(A)list->((A)list->bool)->(A)list->bool) (NIL :(A)list))
    (EMPTY :(A)list->bool))))) [7]
      by MIZ3_HOL_BRANCHES ["s"] 1 (REWRITE_TAC [NOT_IN_EMPTY; LENGTH_EQ_NIL]),3,6;
    ?(a:(A)list) (t:(A)list->bool).
        (t:(A)list->bool) = {} /\
        ~((a:(A)list) IN (t:(A)list->bool)) /\
        {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = 0 /\
                       (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))} =
        (a:(A)list) INSERT (t:(A)list->bool) [8]
      by MIZ3_HOL_BRANCHES ["s"] 1 (MAP_EVERY EXISTS_TAC [parse_term "[]:A list"; parse_term "{}:A list->bool"]),3,7;
    {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = 0 /\
                   (!(x:A).
                        (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                        ==> (x:A) IN (s:A->bool))} HAS_SIZE
    (SUC:num->num) 0 [9]
      by MIZ3_HOL_BRANCHES ["s"] 1 (REWRITE_TAC [HAS_SIZE_CLAUSES]),3,8;
  qed
    by MIZ3_HOL_BRANCHES ["s"] 2 (SUBGOAL_THEN (parse_term "m EXP 0 = SUC 0") (fun th -> REWRITE_TAC [th])),3,4,9;
  !(n:num).
      ((s:A->bool) HAS_SIZE (m:num)
       ==> {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                          (!(x:A).
                               (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                               ==> (x:A) IN (s:A->bool))} HAS_SIZE
           (m:num) EXP (n:num))
      ==> (s:A->bool) HAS_SIZE (m:num)
      ==> {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                         (SUC:num->num) (n:num) /\
                         (!(x:A).
                              (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                              ==> (x:A) IN (s:A->bool))} HAS_SIZE
          (m:num) EXP (SUC:num->num) (n:num) [10]
  proof
    let n be num;
    assume (s:A->bool) HAS_SIZE (m:num)
           ==> {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                              (n:num) /\
                              (!(x:A).
                                   (MEM:A->(A)list->bool) (x:A)
                                   (l:(A)list)
                                   ==> (x:A) IN (s:A->bool))} HAS_SIZE
               (m:num) EXP (n:num) [11];
    (s:A->bool) HAS_SIZE (m:num)
    ==> {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                       (SUC:num->num) (n:num) /\
                       (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))} HAS_SIZE
        (m:num) EXP (SUC:num->num) (n:num) [12]
    proof
      assume (s:A->bool) HAS_SIZE (m:num) [13];
      (m:num) EXP (SUC:num->num) (n:num) =
      (m:num) * (m:num) EXP (n:num) [14]
        by MIZ3_HOL_CONTEXT [""; "s"] (REWRITE_TAC [EXP]),11,13;
      !(l:(A)list).
          (LENGTH:(A)list->num) (l:(A)list) = (SUC:num->num) (n:num) /\
          (!(x:A).
               (MEM:A->(A)list->bool) (x:A) (l:(A)list)
               ==> (x:A) IN (s:A->bool))
          ==> (l:(A)list) IN
              (IMAGE:(A#(A)list->(A)list)->(A#(A)list->bool)->(A)list->bool)
              ((UNCURRY:(A->(A)list->(A)list)->A#(A)list->(A)list)
              (CONS:A->(A)list->(A)list))
              ((s:A->bool) CROSS
               {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                              (n:num) /\
                              (!(x:A).
                                   (MEM:A->(A)list->bool) (x:A)
                                   (l:(A)list)
                                   ==> (x:A) IN (s:A->bool))}) [15]
      proof
        let l be (A)list;
        (LENGTH:(A)list->num) [] = (SUC:num->num) (n:num) /\
        (!(x:A).
             (MEM:A->(A)list->bool) (x:A) [] ==> (x:A) IN (s:A->bool))
        ==> [] IN
            (IMAGE:(A#(A)list->(A)list)->(A#(A)list->bool)->(A)list->bool)
            ((UNCURRY:(A->(A)list->(A)list)->A#(A)list->(A)list)
            (CONS:A->(A)list->(A)list))
            ((s:A->bool) CROSS
             {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                            (!(x:A).
                                 (MEM:A->(A)list->bool) (x:A)
                                 (l:(A)list)
                                 ==> (x:A) IN (s:A->bool))}) [16]
          by MIZ3_HOL_CONTEXT [""; "s"] (REWRITE_TAC [LENGTH; NOT_SUC; SUC_INJ; MEM]),11,13;
        !(a0:A) (a1:(A)list).
            (LENGTH:(A)list->num)
            ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list)) =
            (SUC:num->num) (n:num) /\
            (!(x:A).
                 (MEM:A->(A)list->bool) (x:A)
                 ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list))
                 ==> (x:A) IN (s:A->bool))
            ==> (CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list) IN
                (IMAGE:(A#(A)list->(A)list)->(A#(A)list->bool)->(A)list->bool)
                ((UNCURRY:(A->(A)list->(A)list)->A#(A)list->(A)list)
                (CONS:A->(A)list->(A)list))
                ((s:A->bool) CROSS
                 {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                                (n:num) /\
                                (!(x:A).
                                     (MEM:A->(A)list->bool) (x:A)
                                     (l:(A)list)
                                     ==> (x:A) IN (s:A->bool))}) [17]
        proof
          let a0 be A;
          let a1 be (A)list;
          (LENGTH:(A)list->num) (a1:(A)list) = (n:num) /\
          (!(x:A).
               (x:A) = (a0:A) \/
               (MEM:A->(A)list->bool) (x:A) (a1:(A)list)
               ==> (x:A) IN (s:A->bool))
          ==> (?(p1:A) (p2:(A)list).
                   ((a0:A) = (p1:A) /\ (a1:(A)list) = (p2:(A)list)) /\
                   (p1:A) IN (s:A->bool) /\
                   (LENGTH:(A)list->num) (p2:(A)list) = (n:num) /\
                   (!(x:A).
                        (MEM:A->(A)list->bool) (x:A) (p2:(A)list)
                        ==> (x:A) IN (s:A->bool))) [18]
            by MIZ3_HOL_CONTEXT [""; "s"] (MESON_TAC []),11,13;
          (LENGTH:(A)list->num) (a1:(A)list) = (n:num) /\
          (!(x:A).
               (x:A) = (a0:A) \/
               (MEM:A->(A)list->bool) (x:A) (a1:(A)list)
               ==> (x:A) IN (s:A->bool))
          ==> (CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list) IN
              (IMAGE:(A#(A)list->(A)list)->(A#(A)list->bool)->(A)list->bool)
              ((UNCURRY:(A->(A)list->(A)list)->A#(A)list->(A)list)
              (CONS:A->(A)list->(A)list))
              ((s:A->bool) CROSS
               {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                              (n:num) /\
                              (!(x:A).
                                   (MEM:A->(A)list->bool) (x:A)
                                   (l:(A)list)
                                   ==> (x:A) IN (s:A->bool))}) [19] by MIZ3_HOL_BRANCHES [""; "s"] 1 (REWRITE_TAC
  [IN_IMAGE;
  EXISTS_PAIR_THM;
  UNCURRY_DEF;
  injectivity "list";
  IN_CROSS;
  IN_ELIM_THM]),11,13,18;
        qed
          by MIZ3_HOL_BRANCHES [""; "s"] 1 (REWRITE_TAC [LENGTH; NOT_SUC; SUC_INJ; MEM]),11,13,19;
      qed
        by MIZ3_HOL_BRANCHES [""; "s"] 2 (exec_tactic "STRUCT_CASES_TAC (ISPEC (parse_term \"l:A list\") (cases \"list\"))"),11,13,16,17;
      !(x:A).
          (x:A) IN (s:A->bool)
          ==> (!(l:(A)list).
                   (LENGTH:(A)list->num) (l:(A)list) = (n:num)
                   ==> (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))
                   ==> (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                       (!(x':A).
                            (x':A) = (x:A) \/
                            (MEM:A->(A)list->bool) (x':A) (l:(A)list)
                            ==> (x':A) IN (s:A->bool))) [20]
        by MIZ3_HOL_CONTEXT [""; "s"] (MESON_TAC []),11,13;
      !(x:A).
          (x:A) IN (s:A->bool)
          ==> (!(l:(A)list).
                   (LENGTH:(A)list->num) (l:(A)list) = (n:num)
                   ==> (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))
                   ==> (UNCURRY:(A->(A)list->(A)list)->A#(A)list->(A)list)
                       (CONS:A->(A)list->(A)list)
                       ((x:A),(l:(A)list)) IN
                       {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                                      (SUC:num->num) (n:num) /\
                                      (!(x:A).
                                           (MEM:A->(A)list->bool) (x:A)
                                           (l:(A)list)
                                           ==> (x:A) IN (s:A->bool))}) [21]
        by MIZ3_HOL_BRANCHES [""; "s"] 1 (REWRITE_TAC [IN_ELIM_THM; UNCURRY_DEF; LENGTH; SUC_INJ; MEM]),11,13,20;
      !(x:A#(A)list).
          (x:A#(A)list) IN
          (s:A->bool) CROSS
          {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                         (!(x:A).
                              (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                              ==> (x:A) IN (s:A->bool))}
          ==> (UNCURRY:(A->(A)list->(A)list)->A#(A)list->(A)list)
              (CONS:A->(A)list->(A)list)
              (x:A#(A)list) IN
              {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                             (SUC:num->num) (n:num) /\
                             (!(x:A).
                                  (MEM:A->(A)list->bool) (x:A)
                                  (l:(A)list)
                                  ==> (x:A) IN (s:A->bool))} [22]
        by MIZ3_HOL_BRANCHES [""; "s"] 1 (REWRITE_TAC
  [FORALL_IN_CROSS; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC]),11,13,21;
      ((((/\) :bool->bool->bool)
        (((!) :((A)list->bool)->bool)
         (\(l :(A)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((LENGTH :(A)list->num) (l :(A)list)))
               ((SUC :num->num) (n :num))))
             (((!) :(A->bool)->bool)
              (\(x :A).
               ((((==>) :bool->bool->bool)
                 (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
                ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
           ((((IN) :(A)list->((A)list->bool)->bool) (l :(A)list))
            (((IMAGE :(A#(A)list->(A)list)->(A#(A)list->bool)->(A)list->bool)
              ((UNCURRY :(A->(A)list->(A)list)->A#(A)list->(A)list)
               (CONS :A->(A)list->(A)list)))
             ((((CROSS) :(A->bool)->((A)list->bool)->A#(A)list->bool)
               (s :A->bool))
              ((GSPEC :((A)list->bool)->(A)list->bool)
               (\(v :(A)list).
                (((?) :((A)list->bool)->bool)
                 (\(l :(A)list).
                  ((((SETSPEC :(A)list->bool->(A)list->bool)
                     (v :(A)list))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((LENGTH :(A)list->num) (l :(A)list)))
                       (n :num)))
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       ((((==>) :bool->bool->bool)
                         (((MEM :A->(A)list->bool) (x :A))
                          (l :(A)list)))
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         (s :A->bool))))))) (l :(A)list)))))))))))))
       (((!) :(A#(A)list->bool)->bool)
        (\(x :A#(A)list).
         ((((==>) :bool->bool->bool)
           ((((IN) :A#(A)list->(A#(A)list->bool)->bool) (x :A#(A)list))
            ((((CROSS) :(A->bool)->((A)list->bool)->A#(A)list->bool)
              (s :A->bool))
             ((GSPEC :((A)list->bool)->(A)list->bool)
              (\(v :(A)list).
               (((?) :((A)list->bool)->bool)
                (\(l :(A)list).
                 ((((SETSPEC :(A)list->bool->(A)list->bool)
                    (v :(A)list))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((LENGTH :(A)list->num) (l :(A)list))) (n :num)))
                    (((!) :(A->bool)->bool)
                     (\(x :A).
                      ((((==>) :bool->bool->bool)
                        (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        (s :A->bool))))))) (l :(A)list)))))))))
          ((((IN) :(A)list->((A)list->bool)->bool)
            (((UNCURRY :(A->(A)list->(A)list)->A#(A)list->(A)list)
              (CONS :A->(A)list->(A)list)) (x :A#(A)list)))
           ((GSPEC :((A)list->bool)->(A)list->bool)
            (\(v :(A)list).
             (((?) :((A)list->bool)->bool)
              (\(l :(A)list).
               ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((LENGTH :(A)list->num) (l :(A)list)))
                    ((SUC :num->num) (n :num))))
                  (((!) :(A->bool)->bool)
                   (\(x :A).
                    ((((==>) :bool->bool->bool)
                      (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
                (l :(A)list))))))))))) [23]
        by MIZ3_HOL_BRANCHES [""; "s"] 2 (CONJ_TAC),11,13,15,22;
      {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                     (SUC:num->num) (n:num) /\
                     (!(x:A).
                          (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                          ==> (x:A) IN (s:A->bool))} =
      (IMAGE:(A#(A)list->(A)list)->(A#(A)list->bool)->(A)list->bool)
      ((UNCURRY:(A->(A)list->(A)list)->A#(A)list->(A)list)
      (CONS:A->(A)list->(A)list))
      ((s:A->bool) CROSS
       {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                      (!(x:A).
                           (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                           ==> (x:A) IN (s:A->bool))}) [24]
        by MIZ3_HOL_BRANCHES [""; "s"] 1 (REWRITE_TAC
  [GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_GSPEC; FORALL_IN_IMAGE]),11,13,23;
      (((!) :(A#(A)list->bool)->bool)
       (\(x :A#(A)list).
        (((!) :(A#(A)list->bool)->bool)
         (\(y :A#(A)list).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :A#(A)list->(A#(A)list->bool)->bool)
                (x :A#(A)list))
               ((((CROSS) :(A->bool)->((A)list->bool)->A#(A)list->bool)
                 (s :A->bool))
                ((GSPEC :((A)list->bool)->(A)list->bool)
                 (\(v :(A)list).
                  (((?) :((A)list->bool)->bool)
                   (\(l :(A)list).
                    ((((SETSPEC :(A)list->bool->(A)list->bool)
                       (v :(A)list))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((LENGTH :(A)list->num) (l :(A)list)))
                         (n :num)))
                       (((!) :(A->bool)->bool)
                        (\(x :A).
                         ((((==>) :bool->bool->bool)
                           (((MEM :A->(A)list->bool) (x :A))
                            (l :(A)list)))
                          ((((IN) :A->(A->bool)->bool) (x :A))
                           (s :A->bool))))))) (l :(A)list)))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :A#(A)list->(A#(A)list->bool)->bool)
                 (y :A#(A)list))
                ((((CROSS) :(A->bool)->((A)list->bool)->A#(A)list->bool)
                  (s :A->bool))
                 ((GSPEC :((A)list->bool)->(A)list->bool)
                  (\(v :(A)list).
                   (((?) :((A)list->bool)->bool)
                    (\(l :(A)list).
                     ((((SETSPEC :(A)list->bool->(A)list->bool)
                        (v :(A)list))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((LENGTH :(A)list->num) (l :(A)list)))
                          (n :num)))
                        (((!) :(A->bool)->bool)
                         (\(x :A).
                          ((((==>) :bool->bool->bool)
                            (((MEM :A->(A)list->bool) (x :A))
                             (l :(A)list)))
                           ((((IN) :A->(A->bool)->bool) (x :A))
                            (s :A->bool))))))) (l :(A)list)))))))))
              ((((=) :(A)list->(A)list->bool)
                (((UNCURRY :(A->(A)list->(A)list)->A#(A)list->(A)list)
                  (CONS :A->(A)list->(A)list)) (x :A#(A)list)))
               (((UNCURRY :(A->(A)list->(A)list)->A#(A)list->(A)list)
                 (CONS :A->(A)list->(A)list)) (y :A#(A)list))))))
           ((((=) :A#(A)list->A#(A)list->bool) (x :A#(A)list))
            (y :A#(A)list))))))) [25]
        by MIZ3_HOL_CONTEXT [""; "s"] (SIMP_TAC [FORALL_PAIR_THM; UNCURRY_DEF; CONS_11; PAIR_EQ]),11,13;
      (s:A->bool) CROSS
      {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                     (!(x:A).
                          (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                          ==> (x:A) IN (s:A->bool))} HAS_SIZE
      (m:num) * (m:num) EXP (n:num) [26]
        by MIZ3_HOL_CONTEXT [""; "s"] (ASM_SIMP_TAC [HAS_SIZE_CROSS]),11,13;
      ((((/\) :bool->bool->bool)
        (((!) :(A#(A)list->bool)->bool)
         (\(x :A#(A)list).
          (((!) :(A#(A)list->bool)->bool)
           (\(y :A#(A)list).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :A#(A)list->(A#(A)list->bool)->bool)
                  (x :A#(A)list))
                 ((((CROSS) :(A->bool)->((A)list->bool)->A#(A)list->bool)
                   (s :A->bool))
                  ((GSPEC :((A)list->bool)->(A)list->bool)
                   (\(v :(A)list).
                    (((?) :((A)list->bool)->bool)
                     (\(l :(A)list).
                      ((((SETSPEC :(A)list->bool->(A)list->bool)
                         (v :(A)list))
                        ((((/\) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((LENGTH :(A)list->num) (l :(A)list)))
                           (n :num)))
                         (((!) :(A->bool)->bool)
                          (\(x :A).
                           ((((==>) :bool->bool->bool)
                             (((MEM :A->(A)list->bool) (x :A))
                              (l :(A)list)))
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             (s :A->bool))))))) (l :(A)list)))))))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :A#(A)list->(A#(A)list->bool)->bool)
                   (y :A#(A)list))
                  ((((CROSS) :(A->bool)->((A)list->bool)->A#(A)list->bool)
                    (s :A->bool))
                   ((GSPEC :((A)list->bool)->(A)list->bool)
                    (\(v :(A)list).
                     (((?) :((A)list->bool)->bool)
                      (\(l :(A)list).
                       ((((SETSPEC :(A)list->bool->(A)list->bool)
                          (v :(A)list))
                         ((((/\) :bool->bool->bool)
                           ((((=) :num->num->bool)
                             ((LENGTH :(A)list->num) (l :(A)list)))
                            (n :num)))
                          (((!) :(A->bool)->bool)
                           (\(x :A).
                            ((((==>) :bool->bool->bool)
                              (((MEM :A->(A)list->bool) (x :A))
                               (l :(A)list)))
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              (s :A->bool))))))) (l :(A)list)))))))))
                ((((=) :(A)list->(A)list->bool)
                  (((UNCURRY :(A->(A)list->(A)list)->A#(A)list->(A)list)
                    (CONS :A->(A)list->(A)list)) (x :A#(A)list)))
                 (((UNCURRY :(A->(A)list->(A)list)->A#(A)list->(A)list)
                   (CONS :A->(A)list->(A)list)) (y :A#(A)list))))))
             ((((=) :A#(A)list->A#(A)list->bool) (x :A#(A)list))
              (y :A#(A)list))))))))
       ((((HAS_SIZE) :(A#(A)list->bool)->num->bool)
         ((((CROSS) :(A->bool)->((A)list->bool)->A#(A)list->bool)
           (s :A->bool))
          ((GSPEC :((A)list->bool)->(A)list->bool)
           (\(v :(A)list).
            (((?) :((A)list->bool)->bool)
             (\(l :(A)list).
              ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((LENGTH :(A)list->num) (l :(A)list))) (n :num)))
                 (((!) :(A->bool)->bool)
                  (\(x :A).
                   ((((==>) :bool->bool->bool)
                     (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
                    ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
               (l :(A)list))))))))
        ((((*) :num->num->num) (m :num))
         ((((EXP) :num->num->num) (m :num)) (n :num))))) [27]
        by MIZ3_HOL_BRANCHES [""; "s"] 2 (CONJ_TAC),11,13,25,26;
      (IMAGE:(A#(A)list->(A)list)->(A#(A)list->bool)->(A)list->bool)
      ((UNCURRY:(A->(A)list->(A)list)->A#(A)list->(A)list)
      (CONS:A->(A)list->(A)list))
      ((s:A->bool) CROSS
       {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                      (!(x:A).
                           (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                           ==> (x:A) IN (s:A->bool))}) HAS_SIZE
      (m:num) * (m:num) EXP (n:num) [28]
        by MIZ3_HOL_BRANCHES [""; "s"] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),11,13,27;
      {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                     (SUC:num->num) (n:num) /\
                     (!(x:A).
                          (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                          ==> (x:A) IN (s:A->bool))} HAS_SIZE
      (m:num) * (m:num) EXP (n:num) [29] by MIZ3_HOL_BRANCHES [""; "s"] 2 (SUBGOAL_THEN
  (parse_term
     "{l | LENGTH l = SUC n /\\ (!x:A. MEM x l ==> x IN s)} =\n     IMAGE (UNCURRY CONS)\n           (s CROSS {l | LENGTH l = n /\\ (!x. MEM x l ==> x IN s)})")
  SUBST1_TAC),11,13,24,28;
      {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                     (SUC:num->num) (n:num) /\
                     (!(x:A).
                          (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                          ==> (x:A) IN (s:A->bool))} HAS_SIZE
      (m:num) EXP (SUC:num->num) (n:num) [30]
        by MIZ3_HOL_BRANCHES [""; "s"] 2 (SUBGOAL_THEN (parse_term "m EXP SUC n = m * m EXP n") SUBST1_TAC),11,13,14,29;
    qed by MIZ3_HOL_BRANCHES [""; "s"] 1 (ALL_TAC),11,13,30;
  qed by MIZ3_HOL_BRANCHES [""] 1 (INTRO_TAC "s"),11,12;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,10;
|miz}));;

let FINITE_LENGTH_EQ = Miz3_inline.prove
 (`!s n. FINITE s ==> FINITE {l | LENGTH l = n /\ !x:A. MEM x l ==> x IN s}`,
  ("@binding:GL/misc.ml:171:4:FINITE_LENGTH_EQ:0", {miz|!(s:A->bool) (n:num).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (FINITE:((A)list->bool)->bool)
        {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (n:num) /\
                       (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))} [1] by MESON_TAC [HAS_SIZE; HAS_SIZE_LENGTH_EQ];
|miz}));;

let FINITE_LENGTH_LE = Miz3_inline.prove
 (`!s n. FINITE s ==> FINITE {l | LENGTH l <= n /\ !x:A. MEM x l ==> x IN s}`,
  ("@binding:GL/misc.ml:175:4:FINITE_LENGTH_LE:0", {miz|!(s:A->bool) (n:num).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (FINITE:((A)list->bool)->bool)
        {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) <= (n:num) /\
                       (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))} [1]
proof
  !(n:num) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (FINITE:((A)list->bool)->bool)
          {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) <= (n:num) /\
                         (!(x:A).
                              (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                              ==> (x:A) IN (s:A->bool))} [2]
  proof
    let n be num;
    let s be A->bool;
    assume (FINITE:(A->bool)->bool) (s:A->bool) [3];
    (FINITE:(((A)list->bool)->bool)->bool)
    ((IMAGE:(num->(A)list->bool)->(num->bool)->((A)list->bool)->bool)
     (\(k:num).
          {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (k:num) /\
                         (!(x:A).
                              (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                              ==> (x:A) IN (s:A->bool))})
    (0..(n:num))) /\
    (!(x:num).
         (x:num) IN 0..(n:num)
         ==> (FINITE:((A)list->bool)->bool)
             {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (x:num) /\
                            (!(x:A).
                                 (MEM:A->(A)list->bool) (x:A)
                                 (l:(A)list)
                                 ==> (x:A) IN (s:A->bool))}) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [FINITE_IMAGE; FINITE_NUMSEG; FINITE_LENGTH_EQ]),3;
    (FINITE:((A)list->bool)->bool)
    ((UNIONS:(((A)list->bool)->bool)->(A)list->bool)
    ((IMAGE:(num->(A)list->bool)->(num->bool)->((A)list->bool)->bool)
     (\(k:num).
          {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (k:num) /\
                         (!(x:A).
                              (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                              ==> (x:A) IN (s:A->bool))})
    (0..(n:num)))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINITE_UNIONS; FORALL_IN_IMAGE]),3,4;
    !(l:(A)list).
        (!(x:A).
             (MEM:A->(A)list->bool) (x:A) (l:(A)list)
             ==> (x:A) IN (s:A->bool))
        ==> (LENGTH:(A)list->num) (l:(A)list) <= (n:num)
        ==> (?(x:num).
                 (x:num) IN 0..(n:num) /\
                 (l:(A)list) IN
                 {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                                (x:num) /\
                                (!(x:A).
                                     (MEM:A->(A)list->bool) (x:A)
                                     (l:(A)list)
                                     ==> (x:A) IN (s:A->bool))}) [6]
    proof
      let l be (A)list;
      assume !(x:A).
                 (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                 ==> (x:A) IN (s:A->bool) [7];
      assume (LENGTH:(A)list->num) (l:(A)list) <= (n:num) [8];
      ?(x:num).
          (x:num) <= (n:num) /\
          (LENGTH:(A)list->num) (l:(A)list) = (x:num) /\
          (!(x:A).
               (MEM:A->(A)list->bool) (x:A) (l:(A)list)
               ==> (x:A) IN (s:A->bool)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,8,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG; IN_ELIM_THM; LE_0]),3,8,7,9;
    !(l:(A)list).
        (LENGTH:(A)list->num) (l:(A)list) <= (n:num) /\
        (!(x:A).
             (MEM:A->(A)list->bool) (x:A) (l:(A)list)
             ==> (x:A) IN (s:A->bool))
        ==> (?(x:num).
                 (x:num) IN 0..(n:num) /\
                 (l:(A)list) IN
                 {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) =
                                (x:num) /\
                                (!(x:A).
                                     (MEM:A->(A)list->bool) (x:A)
                                     (l:(A)list)
                                     ==> (x:A) IN (s:A->bool))}) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,6;
    {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) <= (n:num) /\
                   (!(x:A).
                        (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                        ==> (x:A) IN (s:A->bool))} SUBSET
    (UNIONS:(((A)list->bool)->bool)->(A)list->bool)
    ((IMAGE:(num->(A)list->bool)->(num->bool)->((A)list->bool)->bool)
     (\(k:num).
          {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) = (k:num) /\
                         (!(x:A).
                              (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                              ==> (x:A) IN (s:A->bool))})
    (0..(n:num))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; IN_UNIONS; EXISTS_IN_IMAGE]),3,10;
    ((((/\) :bool->bool->bool)
    ((FINITE :((A)list->bool)->bool)
     ((UNIONS :(((A)list->bool)->bool)->(A)list->bool)
      (((IMAGE :(num->(A)list->bool)->(num->bool)->((A)list->bool)->bool)
        (\(k :num).
         ((GSPEC :((A)list->bool)->(A)list->bool)
          (\(v :(A)list).
           (((?) :((A)list->bool)->bool)
            (\(l :(A)list).
             ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((LENGTH :(A)list->num) (l :(A)list))) (k :num)))
                (((!) :(A->bool)->bool)
                 (\(x :A).
                  ((((==>) :bool->bool->bool)
                    (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
                   ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
              (l :(A)list))))))))
       ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
        (n :num))))))
    ((((SUBSET) :((A)list->bool)->((A)list->bool)->bool)
     ((GSPEC :((A)list->bool)->(A)list->bool)
      (\(v :(A)list).
       (((?) :((A)list->bool)->bool)
        (\(l :(A)list).
         ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
           ((((/\) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((LENGTH :(A)list->num) (l :(A)list))) (n :num)))
            (((!) :(A->bool)->bool)
             (\(x :A).
              ((((==>) :bool->bool->bool)
                (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
               ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
          (l :(A)list)))))))
    ((UNIONS :(((A)list->bool)->bool)->(A)list->bool)
     (((IMAGE :(num->(A)list->bool)->(num->bool)->((A)list->bool)->bool)
       (\(k :num).
        ((GSPEC :((A)list->bool)->(A)list->bool)
         (\(v :(A)list).
          (((?) :((A)list->bool)->bool)
           (\(l :(A)list).
            ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((LENGTH :(A)list->num) (l :(A)list))) (k :num)))
               (((!) :(A->bool)->bool)
                (\(x :A).
                 ((((==>) :bool->bool->bool)
                   (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
                  ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
             (l :(A)list))))))))
      ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
       (n :num)))))) [12] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,5,11;
    ?(t:(A)list->bool).
        (FINITE:((A)list->bool)->bool) (t:(A)list->bool) /\
        {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) <= (n:num) /\
                       (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))} SUBSET
        (t:(A)list->bool) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "UNIONS (IMAGE (\\k. {l | LENGTH l = k /\\ !x:A. MEM x l ==> x IN s})\n                   (0..n))")),3,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LENGTH_NOREPETITION = Miz3_inline.prove
 (`!n l s. s HAS_SIZE n /\ (!x:A. MEM x l ==> x IN s) /\ NOREPETITION l
           ==> LENGTH l <= n`,
  ("@binding:GL/misc.ml:188:4:LENGTH_NOREPETITION:0", {miz|!(n:num) (l:(A)list) (s:A->bool).
    (s:A->bool) HAS_SIZE (n:num) /\
    (!(x:A).
         (MEM:A->(A)list->bool) (x:A) (l:(A)list)
         ==> (x:A) IN (s:A->bool)) /\
    (NOREPETITION:(A)list->bool) (l:(A)list)
    ==> (LENGTH:(A)list->num) (l:(A)list) <= (n:num) [1]
proof
  !(l:(A)list) (s:A->bool).
      (s:A->bool) = {} /\
      (!(x:A).
           (MEM:A->(A)list->bool) (x:A) (l:(A)list)
           ==> (x:A) IN (s:A->bool)) /\
      (NOREPETITION:(A)list->bool) (l:(A)list)
      ==> (l:(A)list) = [] [2] by MESON_TAC [NIL_NOT_MEM; NOT_IN_EMPTY];
  !(l:(A)list) (s:A->bool).
      (s:A->bool) HAS_SIZE 0 /\
      (!(x:A).
           (MEM:A->(A)list->bool) (x:A) (l:(A)list)
           ==> (x:A) IN (s:A->bool)) /\
      (NOREPETITION:(A)list->bool) (l:(A)list)
      ==> (LENGTH:(A)list->num) (l:(A)list) <= 0 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE_CLAUSES; LE; LENGTH_EQ_NIL]),2;
  !(n:num).
      (!(l:(A)list) (s:A->bool).
           (s:A->bool) HAS_SIZE (n:num) /\
           (!(x:A).
                (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                ==> (x:A) IN (s:A->bool)) /\
           (NOREPETITION:(A)list->bool) (l:(A)list)
           ==> (LENGTH:(A)list->num) (l:(A)list) <= (n:num))
      ==> (!(l:(A)list) (s:A->bool).
               (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
               (!(x:A).
                    (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                    ==> (x:A) IN (s:A->bool)) /\
               (NOREPETITION:(A)list->bool) (l:(A)list)
               ==> (LENGTH:(A)list->num) (l:(A)list) <=
                   (SUC:num->num) (n:num)) [4]
  proof
    let n be num;
    assume !(l:(A)list) (s:A->bool).
               (s:A->bool) HAS_SIZE (n:num) /\
               (!(x:A).
                    (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                    ==> (x:A) IN (s:A->bool)) /\
               (NOREPETITION:(A)list->bool) (l:(A)list)
               ==> (LENGTH:(A)list->num) (l:(A)list) <= (n:num) [5];
    !(s:A->bool).
        (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
        (!(x:A).
             (MEM:A->(A)list->bool) (x:A) [] ==> (x:A) IN (s:A->bool)) /\
        (NOREPETITION:(A)list->bool) []
        ==> (LENGTH:(A)list->num) [] <= (SUC:num->num) (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; LE_0]),5;
    !(h:A) (t:(A)list).
        (!(s:A->bool).
             (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
             (!(x:A).
                  (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                  ==> (x:A) IN (s:A->bool)) /\
             (NOREPETITION:(A)list->bool) (t:(A)list)
             ==> (LENGTH:(A)list->num) (t:(A)list) <=
                 (SUC:num->num) (n:num))
        ==> (!(s:A->bool).
                 (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
                 (!(x:A).
                      (MEM:A->(A)list->bool) (x:A)
                      ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                      ==> (x:A) IN (s:A->bool)) /\
                 (NOREPETITION:(A)list->bool)
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 ==> (LENGTH:(A)list->num)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) <=
                     (SUC:num->num) (n:num)) [7]
    proof
      let h be A;
      let t be (A)list;
      assume !(s:A->bool).
                 (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
                 (!(x:A).
                      (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                      ==> (x:A) IN (s:A->bool)) /\
                 (NOREPETITION:(A)list->bool) (t:(A)list)
                 ==> (LENGTH:(A)list->num) (t:(A)list) <=
                     (SUC:num->num) (n:num) [8];
      !(s:A->bool).
          (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
          (!(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ==> (x:A) IN (s:A->bool)) /\
          (NOREPETITION:(A)list->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
          ==> (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) <=
              (SUC:num->num) (n:num) [9]
      proof
        let s be A->bool;
        (NOREPETITION:(A)list->bool) (t:(A)list)
        ==> ~(MEM:A->(A)list->bool) (h:A) (t:(A)list)
        ==> (!(x:A).
                 (x:A) = (h:A) \/
                 (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                 ==> (x:A) IN (s:A->bool))
        ==> (s:A->bool) HAS_SIZE (SUC:num->num) (n:num)
        ==> (LENGTH:(A)list->num) (t:(A)list) <= (n:num) [10]
        proof
          assume (NOREPETITION:(A)list->bool) (t:(A)list) [11];
          assume ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) [12];
          assume !(x:A).
                     (x:A) = (h:A) \/
                     (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                     ==> (x:A) IN (s:A->bool) [13];
          assume (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) [14];
          !(x:A).
              (MEM:A->(A)list->bool) (x:A) (t:(A)list)
              ==> ~((x:A) = (h:A)) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11;
          (s:A->bool) DELETE (h:A) HAS_SIZE (n:num) /\
          (!(x:A).
               (MEM:A->(A)list->bool) (x:A) (t:(A)list)
               ==> (x:A) IN (s:A->bool) DELETE (h:A)) /\
          (NOREPETITION:(A)list->bool) (t:(A)list) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [DELETE_HAS_SIZE; IN_DELETE]),14,13,12,11,15;
          ?(s:A->bool).
              (s:A->bool) HAS_SIZE (n:num) /\
              (!(x:A).
                   (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                   ==> (x:A) IN (s:A->bool)) /\
              (NOREPETITION:(A)list->bool) (t:(A)list) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s DELETE h:A")),14,13,12,11,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,14,13,12,11,17;
        (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
        (!(x:A).
             (x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)
             ==> (x:A) IN (s:A->bool)) /\
        ~(MEM:A->(A)list->bool) (h:A) (t:(A)list) /\
        (NOREPETITION:(A)list->bool) (t:(A)list)
        ==> (LENGTH:(A)list->num) (t:(A)list) <= (n:num) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,10;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; NOREPETITION_CLAUSES; LE_SUC]),5,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH; LE_0]),5,8,9;
    !(l:(A)list) (s:A->bool).
        (s:A->bool) HAS_SIZE (SUC:num->num) (n:num) /\
        (!(x:A).
             (MEM:A->(A)list->bool) (x:A) (l:(A)list)
             ==> (x:A) IN (s:A->bool)) /\
        (NOREPETITION:(A)list->bool) (l:(A)list)
        ==> (LENGTH:(A)list->num) (l:(A)list) <= (SUC:num->num) (n:num) [19]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),5,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),5,19;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let FINITE_NOREPETITION = Miz3_inline.prove
 (`!s n. FINITE s ==> FINITE {l | NOREPETITION l /\ !x:A. MEM x l ==> x IN s}`,
  ("@binding:GL/misc.ml:201:4:FINITE_NOREPETITION:0", {miz|!(s:A->bool) (n:?178163).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (FINITE:((A)list->bool)->bool)
        {(l:(A)list) | (NOREPETITION:(A)list->bool) (l:(A)list) /\
                       (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))} [1]
proof
  !(s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (FINITE:((A)list->bool)->bool)
          {(l:(A)list) | (NOREPETITION:(A)list->bool) (l:(A)list) /\
                         (!(x:A).
                              (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                              ==> (x:A) IN (s:A->bool))} [2]
  proof
    let s be A->bool;
    assume (FINITE:(A->bool)->bool) (s:A->bool) [3];
    (FINITE:((A)list->bool)->bool)
    {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) <=
                   (CARD:(A->bool)->num) (s:A->bool) /\
                   (!(x:A).
                        (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                        ==> (x:A) IN (s:A->bool))} [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [FINITE_LENGTH_LE]),3;
    !(x:(A)list).
        (NOREPETITION:(A)list->bool) (x:(A)list) /\
        (!(x':A).
             (MEM:A->(A)list->bool) (x':A) (x:(A)list)
             ==> (x':A) IN (s:A->bool))
        ==> (LENGTH:(A)list->num) (x:(A)list) <=
            (CARD:(A->bool)->num) (s:A->bool) /\
            (!(x':A).
                 (MEM:A->(A)list->bool) (x':A) (x:(A)list)
                 ==> (x':A) IN (s:A->bool)) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LENGTH_NOREPETITION; FINITE_HAS_SIZE]),3;
    {(l:(A)list) | (NOREPETITION:(A)list->bool) (l:(A)list) /\
                   (!(x:A).
                        (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                        ==> (x:A) IN (s:A->bool))} SUBSET
    {(l:(A)list) | (LENGTH:(A)list->num) (l:(A)list) <=
                   (CARD:(A->bool)->num) (s:A->bool) /\
                   (!(x:A).
                        (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                        ==> (x:A) IN (s:A->bool))} [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),3,5;
    ((((/\) :bool->bool->bool)
    ((FINITE :((A)list->bool)->bool)
     ((GSPEC :((A)list->bool)->(A)list->bool)
      (\(v :(A)list).
       (((?) :((A)list->bool)->bool)
        (\(l :(A)list).
         ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
           ((((/\) :bool->bool->bool)
             ((((<=) :num->num->bool)
               ((LENGTH :(A)list->num) (l :(A)list)))
              ((CARD :(A->bool)->num) (s :A->bool))))
            (((!) :(A->bool)->bool)
             (\(x :A).
              ((((==>) :bool->bool->bool)
                (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
               ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
          (l :(A)list))))))))
    ((((SUBSET) :((A)list->bool)->((A)list->bool)->bool)
     ((GSPEC :((A)list->bool)->(A)list->bool)
      (\(v :(A)list).
       (((?) :((A)list->bool)->bool)
        (\(l :(A)list).
         ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
           ((((/\) :bool->bool->bool)
             ((NOREPETITION :(A)list->bool) (l :(A)list)))
            (((!) :(A->bool)->bool)
             (\(x :A).
              ((((==>) :bool->bool->bool)
                (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
               ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
          (l :(A)list)))))))
    ((GSPEC :((A)list->bool)->(A)list->bool)
     (\(v :(A)list).
      (((?) :((A)list->bool)->bool)
       (\(l :(A)list).
        ((((SETSPEC :(A)list->bool->(A)list->bool) (v :(A)list))
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((LENGTH :(A)list->num) (l :(A)list)))
             ((CARD :(A->bool)->num) (s :A->bool))))
           (((!) :(A->bool)->bool)
            (\(x :A).
             ((((==>) :bool->bool->bool)
               (((MEM :A->(A)list->bool) (x :A)) (l :(A)list)))
              ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))))))
         (l :(A)list)))))))) [7]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,4,6;
    ?(t:(A)list->bool).
        (FINITE:((A)list->bool)->bool) (t:(A)list->bool) /\
        {(l:(A)list) | (NOREPETITION:(A)list->bool) (l:(A)list) /\
                       (!(x:A).
                            (MEM:A->(A)list->bool) (x:A) (l:(A)list)
                            ==> (x:A) IN (s:A->bool))} SUBSET
        (t:(A)list->bool) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term "{l | LENGTH l <= CARD s /\\ !x:A. MEM x l ==> x IN s}")),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Cardinality of the types of characters and lists.                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_CHAR = Miz3_inline.prove
 (`FINITE (:char)`,
  ("@binding:GL/misc.ml:213:4:FINITE_CHAR:0", {miz|(FINITE:(char->bool)->bool) (:char) [1]
proof
  !(c:char).
      ?(x:bool#bool#bool#bool#bool#bool#bool#bool).
          (c:char) =
          (\((b0:bool),
             (b1:bool),
             (b2:bool),
             (b3:bool),
             (b4:bool),
             (b5:bool),
             (b6:bool),
             (b7:bool)).
               (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
               (b0:bool)
               (b1:bool)
               (b2:bool)
               (b3:bool)
               (b4:bool)
               (b5:bool)
               (b6:bool)
               (b7:bool))
          (x:bool#bool#bool#bool#bool#bool#bool#bool) [2]
  proof
    let c be char;
    !(b0:bool) (b1:bool) (b2:bool) (b3:bool) (b4:bool) (b5:bool) 
        (b6:bool) (b7:bool).
        (c:char) =
        (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
        (b0:bool)
        (b1:bool)
        (b2:bool)
        (b3:bool)
        (b4:bool)
        (b5:bool)
        (b6:bool)
        (b7:bool)
        ==> (?(x:bool#bool#bool#bool#bool#bool#bool#bool).
                 (c:char) =
                 (\((b0:bool),
                    (b1:bool),
                    (b2:bool),
                    (b3:bool),
                    (b4:bool),
                    (b5:bool),
                    (b6:bool),
                    (b7:bool)).
                      (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
                      (b0:bool)
                      (b1:bool)
                      (b2:bool)
                      (b3:bool)
                      (b4:bool)
                      (b5:bool)
                      (b6:bool)
                      (b7:bool))
                 (x:bool#bool#bool#bool#bool#bool#bool#bool)) [3]
    proof
      let b0 b1 b2 b3 b4 b5 b6 b7 be bool;
      assume (c:char) =
             (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
             (b0:bool)
             (b1:bool)
             (b2:bool)
             (b3:bool)
             (b4:bool)
             (b5:bool)
             (b6:bool)
             (b7:bool) [4];
      (c:char) =
      (\((b0:bool),
         (b1:bool),
         (b2:bool),
         (b3:bool),
         (b4:bool),
         (b5:bool),
         (b6:bool),
         (b7:bool)).
           (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
           (b0:bool)
           (b1:bool)
           (b2:bool)
           (b3:bool)
           (b4:bool)
           (b5:bool)
           (b6:bool)
           (b7:bool))
      ((b0:bool),
       (b1:bool),
       (b2:bool),
       (b3:bool),
       (b4:bool),
       (b5:bool),
       (b6:bool),
       (b7:bool)) [5] by MIZ3_HOL_CONTEXT ["c"] (ASM_REWRITE_TAC []),4;
    qed
      by MIZ3_HOL_BRANCHES ["c"] 1 (EXISTS_TAC
  (parse_term
     "b0:bool,b1:bool,b2:bool,b3:bool,b4:bool,b5:bool,b6:bool,b7:bool")),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "DESTRUCT_TAC \"@b0 b1 b2 b3 b4 b5 b6 b7. c\"\n  (SPEC (parse_term \"c:char\") (cases \"char\"))"),3;
  !(x:char).
      ?(x':bool#bool#bool#bool#bool#bool#bool#bool).
          (x:char) =
          (\((b0:bool),
             (b1:bool),
             (b2:bool),
             (b3:bool),
             (b4:bool),
             (b5:bool),
             (b6:bool),
             (b7:bool)).
               (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
               (b0:bool)
               (b1:bool)
               (b2:bool)
               (b3:bool)
               (b4:bool)
               (b5:bool)
               (b6:bool)
               (b7:bool))
          (x':bool#bool#bool#bool#bool#bool#bool#bool) [6]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "c:char")),2;
  (:char) =
  (IMAGE:(bool#bool#bool#bool#bool#bool#bool#bool->char)->(bool#bool#bool#bool#bool#bool#bool#bool->bool)->char->bool)
  (\((b0:bool),
     (b1:bool),
     (b2:bool),
     (b3:bool),
     (b4:bool),
     (b5:bool),
     (b6:bool),
     (b7:bool)).
       (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
       (b0:bool)
       (b1:bool)
       (b2:bool)
       (b3:bool)
       (b4:bool)
       (b5:bool)
       (b6:bool)
       (b7:bool))
  (:bool#bool#bool#bool#bool#bool#bool#bool) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE]),6;
  (FINITE:(bool#bool#bool#bool#bool#bool#bool#bool->bool)->bool)
  (:bool#bool#bool#bool#bool#bool#bool#bool) [8]
    from REWRITE_TAC [GSYM CROSS_UNIV; FINITE_CROSS_EQ; FINITE_BOOL];
  (FINITE:(char->bool)->bool)
  ((IMAGE:(bool#bool#bool#bool#bool#bool#bool#bool->char)->(bool#bool#bool#bool#bool#bool#bool#bool->bool)->char->bool)
   (\((b0:bool),
      (b1:bool),
      (b2:bool),
      (b3:bool),
      (b4:bool),
      (b5:bool),
      (b6:bool),
      (b7:bool)).
        (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
        (b0:bool)
        (b1:bool)
        (b2:bool)
        (b3:bool)
        (b4:bool)
        (b5:bool)
        (b6:bool)
        (b7:bool))
  (:bool#bool#bool#bool#bool#bool#bool#bool)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_IMAGE),8;
qed
  by MIZ3_HOL_BRANCHES [] 2 (C SUBGOAL_THEN SUBST1_TAC
  (parse_term
     "(:char) =\n     IMAGE (\\(b0,b1,b2,b3,b4,b5,b6,b7). ASCII b0 b1 b2 b3 b4 b5 b6 b7)\n           UNIV")),7,9;
|miz}));;

let HAS_SIZE_CHAR = Miz3_inline.prove
 (`(:char) HAS_SIZE 256`,
  ("@binding:GL/misc.ml:229:4:HAS_SIZE_CHAR:0", {miz|(:char) HAS_SIZE 256 [1]
proof
  !(c:char).
      ?(x:bool#bool#bool#bool#bool#bool#bool#bool).
          (c:char) =
          (\((b0:bool),
             (b1:bool),
             (b2:bool),
             (b3:bool),
             (b4:bool),
             (b5:bool),
             (b6:bool),
             (b7:bool)).
               (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
               (b0:bool)
               (b1:bool)
               (b2:bool)
               (b3:bool)
               (b4:bool)
               (b5:bool)
               (b6:bool)
               (b7:bool))
          (x:bool#bool#bool#bool#bool#bool#bool#bool) [2]
  proof
    let c be char;
    !(b0:bool) (b1:bool) (b2:bool) (b3:bool) (b4:bool) (b5:bool) 
        (b6:bool) (b7:bool).
        (c:char) =
        (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
        (b0:bool)
        (b1:bool)
        (b2:bool)
        (b3:bool)
        (b4:bool)
        (b5:bool)
        (b6:bool)
        (b7:bool)
        ==> (?(x:bool#bool#bool#bool#bool#bool#bool#bool).
                 (c:char) =
                 (\((b0:bool),
                    (b1:bool),
                    (b2:bool),
                    (b3:bool),
                    (b4:bool),
                    (b5:bool),
                    (b6:bool),
                    (b7:bool)).
                      (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
                      (b0:bool)
                      (b1:bool)
                      (b2:bool)
                      (b3:bool)
                      (b4:bool)
                      (b5:bool)
                      (b6:bool)
                      (b7:bool))
                 (x:bool#bool#bool#bool#bool#bool#bool#bool)) [3]
    proof
      let b0 b1 b2 b3 b4 b5 b6 b7 be bool;
      assume (c:char) =
             (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
             (b0:bool)
             (b1:bool)
             (b2:bool)
             (b3:bool)
             (b4:bool)
             (b5:bool)
             (b6:bool)
             (b7:bool) [4];
      (c:char) =
      (\((b0:bool),
         (b1:bool),
         (b2:bool),
         (b3:bool),
         (b4:bool),
         (b5:bool),
         (b6:bool),
         (b7:bool)).
           (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
           (b0:bool)
           (b1:bool)
           (b2:bool)
           (b3:bool)
           (b4:bool)
           (b5:bool)
           (b6:bool)
           (b7:bool))
      ((b0:bool),
       (b1:bool),
       (b2:bool),
       (b3:bool),
       (b4:bool),
       (b5:bool),
       (b6:bool),
       (b7:bool)) [5] by MIZ3_HOL_CONTEXT ["c"] (ASM_REWRITE_TAC []),4;
    qed
      by MIZ3_HOL_BRANCHES ["c"] 1 (EXISTS_TAC
  (parse_term
     "b0:bool,b1:bool,b2:bool,b3:bool,b4:bool,b5:bool,b6:bool,b7:bool")),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "DESTRUCT_TAC \"@b0 b1 b2 b3 b4 b5 b6 b7. c\"\n  (SPEC (parse_term \"c:char\") (cases \"char\"))"),3;
  !(x:char).
      ?(x':bool#bool#bool#bool#bool#bool#bool#bool).
          (x:char) =
          (\((b0:bool),
             (b1:bool),
             (b2:bool),
             (b3:bool),
             (b4:bool),
             (b5:bool),
             (b6:bool),
             (b7:bool)).
               (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
               (b0:bool)
               (b1:bool)
               (b2:bool)
               (b3:bool)
               (b4:bool)
               (b5:bool)
               (b6:bool)
               (b7:bool))
          (x':bool#bool#bool#bool#bool#bool#bool#bool) [6]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "c:char")),2;
  (:char) =
  (IMAGE:(bool#bool#bool#bool#bool#bool#bool#bool->char)->(bool#bool#bool#bool#bool#bool#bool#bool->bool)->char->bool)
  (\((b0:bool),
     (b1:bool),
     (b2:bool),
     (b3:bool),
     (b4:bool),
     (b5:bool),
     (b6:bool),
     (b7:bool)).
       (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
       (b0:bool)
       (b1:bool)
       (b2:bool)
       (b3:bool)
       (b4:bool)
       (b5:bool)
       (b6:bool)
       (b7:bool))
  (:bool#bool#bool#bool#bool#bool#bool#bool) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_UNIV; IN_IMAGE]),6;
  !(x:bool#bool#bool#bool#bool#bool#bool#bool) (y:bool#bool#bool#bool#bool#bool#bool#bool).
      (x:bool#bool#bool#bool#bool#bool#bool#bool) IN
      (:bool#bool#bool#bool#bool#bool#bool#bool) /\
      (y:bool#bool#bool#bool#bool#bool#bool#bool) IN
      (:bool#bool#bool#bool#bool#bool#bool#bool) /\
      (\((b0:bool),
         (b1:bool),
         (b2:bool),
         (b3:bool),
         (b4:bool),
         (b5:bool),
         (b6:bool),
         (b7:bool)).
           (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
           (b0:bool)
           (b1:bool)
           (b2:bool)
           (b3:bool)
           (b4:bool)
           (b5:bool)
           (b6:bool)
           (b7:bool))
      (x:bool#bool#bool#bool#bool#bool#bool#bool) =
      (\((b0:bool),
         (b1:bool),
         (b2:bool),
         (b3:bool),
         (b4:bool),
         (b5:bool),
         (b6:bool),
         (b7:bool)).
           (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
           (b0:bool)
           (b1:bool)
           (b2:bool)
           (b3:bool)
           (b4:bool)
           (b5:bool)
           (b6:bool)
           (b7:bool))
      (y:bool#bool#bool#bool#bool#bool#bool#bool)
      ==> (x:bool#bool#bool#bool#bool#bool#bool#bool) =
          (y:bool#bool#bool#bool#bool#bool#bool#bool) [8]
    from REWRITE_TAC [IN_UNIV; FORALL_PAIR_THM; injectivity "char"; PAIR_EQ];
  (:bool) CROSS
  (:bool) CROSS
  (:bool) CROSS
  (:bool) CROSS
  (:bool) CROSS
  (:bool) CROSS
  (:bool) CROSS
  (:bool) HAS_SIZE
  2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 [9]
    from MESON_TAC [HAS_SIZE_CROSS; HAS_SIZE_BOOL];
  (:bool#bool#bool#bool#bool#bool#bool#bool) HAS_SIZE 256 [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM (NUM_REDUCE_CONV (parse_term "2*2*2*2*2*2*2*2")); GSYM CROSS_UNIV]),9;
  (!(x:bool#bool#bool#bool#bool#bool#bool#bool) (y:bool#bool#bool#bool#bool#bool#bool#bool).
       (x:bool#bool#bool#bool#bool#bool#bool#bool) IN
       (:bool#bool#bool#bool#bool#bool#bool#bool) /\
       (y:bool#bool#bool#bool#bool#bool#bool#bool) IN
       (:bool#bool#bool#bool#bool#bool#bool#bool) /\
       (\((b0:bool),
          (b1:bool),
          (b2:bool),
          (b3:bool),
          (b4:bool),
          (b5:bool),
          (b6:bool),
          (b7:bool)).
            (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
            (b0:bool)
            (b1:bool)
            (b2:bool)
            (b3:bool)
            (b4:bool)
            (b5:bool)
            (b6:bool)
            (b7:bool))
       (x:bool#bool#bool#bool#bool#bool#bool#bool) =
       (\((b0:bool),
          (b1:bool),
          (b2:bool),
          (b3:bool),
          (b4:bool),
          (b5:bool),
          (b6:bool),
          (b7:bool)).
            (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
            (b0:bool)
            (b1:bool)
            (b2:bool)
            (b3:bool)
            (b4:bool)
            (b5:bool)
            (b6:bool)
            (b7:bool))
       (y:bool#bool#bool#bool#bool#bool#bool#bool)
       ==> (x:bool#bool#bool#bool#bool#bool#bool#bool) =
           (y:bool#bool#bool#bool#bool#bool#bool#bool)) /\
  (:bool#bool#bool#bool#bool#bool#bool#bool) HAS_SIZE 256 [11]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,10;
  (IMAGE:(bool#bool#bool#bool#bool#bool#bool#bool->char)->(bool#bool#bool#bool#bool#bool#bool#bool->bool)->char->bool)
  (\((b0:bool),
     (b1:bool),
     (b2:bool),
     (b3:bool),
     (b4:bool),
     (b5:bool),
     (b6:bool),
     (b7:bool)).
       (ASCII:bool->bool->bool->bool->bool->bool->bool->bool->char)
       (b0:bool)
       (b1:bool)
       (b2:bool)
       (b3:bool)
       (b4:bool)
       (b5:bool)
       (b6:bool)
       (b7:bool))
  (:bool#bool#bool#bool#bool#bool#bool#bool) HAS_SIZE
  256 [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),11;
qed
  by MIZ3_HOL_BRANCHES [] 2 (C SUBGOAL_THEN SUBST1_TAC
  (parse_term
     "(:char) =\n     IMAGE (\\(b0,b1,b2,b3,b4,b5,b6,b7). ASCII b0 b1 b2 b3 b4 b5 b6 b7)\n           UNIV")),7,12;
|miz}));;

let FINITE_CHAR = Miz3_inline.prove
 (`FINITE (:char)`,
  ("@binding:GL/misc.ml:248:4:FINITE_CHAR:0", {miz|(FINITE:(char->bool)->bool) (:char) [1] by MESON_TAC [HAS_SIZE_CHAR; HAS_SIZE];
|miz}));;

let COUNTABLE_CHAR = Miz3_inline.prove
 (`COUNTABLE (:char)`,
  ("@binding:GL/misc.ml:252:4:COUNTABLE_CHAR:0", {miz|(COUNTABLE:(char->bool)->bool) (:char) [1] by SIMP_TAC [FINITE_CHAR; FINITE_IMP_COUNTABLE];
|miz}));;

let COUNTABLE_STRING = Miz3_inline.prove
 (`COUNTABLE (:string)`,
  ("@binding:GL/misc.ml:256:4:COUNTABLE_STRING:0", {miz|(COUNTABLE:((char)list->bool)->bool) (:(char)list) [1] by SIMP_TAC [COUNTABLE_CHAR; COUNTABLE_LIST];
|miz}));;

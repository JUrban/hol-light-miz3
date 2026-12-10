(* ========================================================================= *)
(* Theory of lists, plus characters and strings as lists of characters.      *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(*                 (c) Copyright, Marco Maggesi 2014                         *)
(* ========================================================================= *)

needs "ind_types.ml";;

(* ------------------------------------------------------------------------- *)
(* Standard tactic for list induction using MATCH_MP_TAC list_INDUCT         *)
(* ------------------------------------------------------------------------- *)

let LIST_INDUCT_TAC =
  let list_INDUCT = Miz3_inline.prove
   (`!P:(A)list->bool. P [] /\ (!h t. P t ==> P (CONS h t)) ==> !l. P l`,
    ("@binding:lists.ml:18:20:__miz3_local_1028:0", {miz|!(P:(A)list->bool).
    (P:(A)list->bool) [] /\
    (!(h:A) (t:(A)list).
         (P:(A)list->bool) (t:(A)list)
         ==> (P:(A)list->bool)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
    ==> (!(l:(A)list). (P:(A)list->bool) (l:(A)list)) [1] by MATCH_ACCEPT_TAC list_INDUCT;
|miz})) in
  MATCH_MP_TAC list_INDUCT THEN
  CONJ_TAC THENL [ALL_TAC; GEN_TAC THEN GEN_TAC THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Basic definitions.                                                        *)
(* ------------------------------------------------------------------------- *)

let HD = new_recursive_definition list_RECURSION
  `HD(CONS (h:A) t) = h`;;

let TL = new_recursive_definition list_RECURSION
  `TL(CONS (h:A) t) = t`;;

let APPEND = new_recursive_definition list_RECURSION
  `(!l:(A)list. APPEND [] l = l) /\
   (!h t l. APPEND (CONS h t) l = CONS h (APPEND t l))`;;

let REVERSE = new_recursive_definition list_RECURSION
  `(REVERSE [] = []) /\
   (REVERSE (CONS (x:A) l) = APPEND (REVERSE l) [x])`;;

let LENGTH = new_recursive_definition list_RECURSION
  `(LENGTH [] = 0) /\
   (!h:A. !t. LENGTH (CONS h t) = SUC (LENGTH t))`;;

let MAP = new_recursive_definition list_RECURSION
  `(!f:A->B. MAP f NIL = NIL) /\
   (!f h t. MAP f (CONS h t) = CONS (f h) (MAP f t))`;;

let LAST = new_recursive_definition list_RECURSION
  `LAST (CONS (h:A) t) = if t = [] then h else LAST t`;;

let BUTLAST = new_recursive_definition list_RECURSION
 `(BUTLAST [] = []) /\
  (BUTLAST (CONS (h:A) t) = if t = [] then [] else CONS h (BUTLAST t))`;;

let REPLICATE = new_recursive_definition num_RECURSION
  `(REPLICATE 0 (x:A) = []) /\
   (REPLICATE (SUC n) x = CONS x (REPLICATE n x))`;;

let NULL = new_recursive_definition list_RECURSION
  `(NULL [] = T) /\
   (NULL (CONS (h:A) t) = F)`;;

let ALL = new_recursive_definition list_RECURSION
  `(ALL P [] = T) /\
   (ALL P (CONS (h:A) t) <=> P h /\ ALL P t)`;;

let EX = new_recursive_definition list_RECURSION
  `(EX P [] = F) /\
   (EX P (CONS (h:A) t) <=> P h \/ EX P t)`;;

let ITLIST = new_recursive_definition list_RECURSION
  `(ITLIST (f:A->B->B) [] b = b) /\
   (ITLIST f (CONS h t) b = f h (ITLIST f t b))`;;

let MEM = new_recursive_definition list_RECURSION
  `(MEM (x:A) [] <=> F) /\
   (MEM x (CONS h t) <=> (x = h) \/ MEM x t)`;;

let ALL2_DEF = new_recursive_definition list_RECURSION
  `(ALL2 (P:A->B->bool) [] l2 <=> (l2 = [])) /\
   (ALL2 P (CONS h1 t1) l2 <=>
        if l2 = [] then F
        else P h1 (HD l2) /\ ALL2 P t1 (TL l2))`;;

let ALL2 = Miz3_inline.prove
 (`(ALL2 (P:A->B->bool) [] [] <=> T) /\
   (ALL2 P (CONS h1 t1) [] <=> F) /\
   (ALL2 P [] (CONS h2 t2) <=> F) /\
   (ALL2 P (CONS h1 t1) (CONS h2 t2) <=> P h1 h2 /\ ALL2 P t1 t2)`,
  ("@binding:lists.ml:87:4:ALL2:0", {miz|parameter h1 be A;
parameter h2 be B;
parameter P be A->B->bool;
parameter t1 be (A)list;
parameter t2 be (B)list;
(ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool) [] [] =
(T:bool) /\
(ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
((CONS:A->(A)list->(A)list) (h1:A) (t1:(A)list))
[] =
(F:bool) /\
(ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool) []
((CONS:B->(B)list->(B)list) (h2:B) (t2:(B)list)) =
(F:bool) /\
(ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
((CONS:A->(A)list->(A)list) (h1:A) (t1:(A)list))
((CONS:B->(B)list->(B)list) (h2:B) (t2:(B)list)) =
((P:A->B->bool) (h1:A) (h2:B) /\
 (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
 (t1:(A)list)
 (t2:(B)list)) [1] by REWRITE_TAC [distinctness "list"; ALL2_DEF; HD; TL];
|miz}));;

let MAP2_DEF = new_recursive_definition list_RECURSION
  `(MAP2 (f:A->B->C) [] l = []) /\
   (MAP2 f (CONS h1 t1) l = CONS (f h1 (HD l)) (MAP2 f t1 (TL l)))`;;

let MAP2 = Miz3_inline.prove
 (`(MAP2 (f:A->B->C) [] [] = []) /\
   (MAP2 f (CONS h1 t1) (CONS h2 t2) = CONS (f h1 h2) (MAP2 f t1 t2))`,
  ("@binding:lists.ml:98:4:MAP2:0", {miz|parameter h1 be A;
parameter h2 be B;
parameter f be A->B->C;
parameter t1 be (A)list;
parameter t2 be (B)list;
(MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C) [] [] = [] /\
(MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
((CONS:A->(A)list->(A)list) (h1:A) (t1:(A)list))
((CONS:B->(B)list->(B)list) (h2:B) (t2:(B)list)) =
(CONS:C->(C)list->(C)list) ((f:A->B->C) (h1:A) (h2:B))
((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C) (t1:(A)list)
(t2:(B)list)) [1] by REWRITE_TAC [MAP2_DEF; HD; TL];
|miz}));;

let EL = new_recursive_definition num_RECURSION
  `(EL 0 l :A = HD l) /\
   (EL (SUC n) l = EL n (TL l))`;;

let FILTER = new_recursive_definition list_RECURSION
  `(FILTER (P:A->bool) [] = []) /\
   (FILTER P (CONS h t) = if P h then CONS h (FILTER P t) else FILTER P t)`;;

let ASSOC = new_recursive_definition list_RECURSION
  `ASSOC a (CONS (h:A#B) t) = if FST h = a then SND h else ASSOC a t`;;

let ITLIST2_DEF = new_recursive_definition list_RECURSION
  `(ITLIST2 (f:A->B->C->C) [] l2 b = b) /\
   (ITLIST2 f (CONS h1 t1) l2 b = f h1 (HD l2) (ITLIST2 f t1 (TL l2) b))`;;

let ITLIST2 = Miz3_inline.prove
 (`(ITLIST2 (f:A->B->C->C) [] [] b = b) /\
   (ITLIST2 f (CONS h1 t1) (CONS h2 t2) b = f h1 h2 (ITLIST2 f t1 t2 b))`,
  ("@binding:lists.ml:118:4:ITLIST2:0", {miz|parameter h1 be A;
parameter h2 be B;
parameter f be A->B->C->C;
parameter t1 be (A)list;
parameter t2 be (B)list;
parameter b be C;
(ITLIST2:(A->B->C->C)->(A)list->(B)list->C->C) (f:A->B->C->C) [] []
(b:C) =
(b:C) /\
(ITLIST2:(A->B->C->C)->(A)list->(B)list->C->C) (f:A->B->C->C)
((CONS:A->(A)list->(A)list) (h1:A) (t1:(A)list))
((CONS:B->(B)list->(B)list) (h2:B) (t2:(B)list))
(b:C) =
(f:A->B->C->C) (h1:A) (h2:B)
((ITLIST2:(A->B->C->C)->(A)list->(B)list->C->C) (f:A->B->C->C)
 (t1:(A)list)
 (t2:(B)list)
(b:C)) [1] by REWRITE_TAC [ITLIST2_DEF; HD; TL];
|miz}));;

let ZIP_DEF = new_recursive_definition list_RECURSION
  `(ZIP [] l2 :(A#B)list = []) /\
   (ZIP (CONS h1 t1) l2:(A#B)list = CONS (h1,HD l2) (ZIP t1 (TL l2)))`;;

let ZIP = Miz3_inline.prove
 (`(ZIP [] [] :(A#B)list = []) /\
   (ZIP (CONS h1 t1) (CONS h2 t2) :(A#B)list = CONS (h1,h2) (ZIP t1 t2))`,
  ("@binding:lists.ml:127:4:ZIP:0", {miz|parameter h1 be A;
parameter h2 be B;
parameter t1 be (A)list;
parameter t2 be (B)list;
(ZIP:(A)list->(B)list->(A#B)list) [] [] = [] /\
(ZIP:(A)list->(B)list->(A#B)list)
((CONS:A->(A)list->(A)list) (h1:A) (t1:(A)list))
((CONS:B->(B)list->(B)list) (h2:B) (t2:(B)list)) =
(CONS:A#B->(A#B)list->(A#B)list) ((h1:A),(h2:B))
((ZIP:(A)list->(B)list->(A#B)list) (t1:(A)list) (t2:(B)list)) [1] by REWRITE_TAC [ZIP_DEF; HD; TL];
|miz}));;

let ALLPAIRS = new_recursive_definition list_RECURSION
  `(ALLPAIRS (f:A->B->bool) [] l <=> T) /\
   (ALLPAIRS f (CONS h t) l <=> ALL (f h) l /\ ALLPAIRS f t l)`;;

let PAIRWISE = new_recursive_definition list_RECURSION
  `(PAIRWISE (r:A->A->bool) [] <=> T) /\
   (PAIRWISE (r:A->A->bool) (CONS h t) <=> ALL (r h) t /\ PAIRWISE r t)`;;

let list_of_seq = new_recursive_definition num_RECURSION
 `list_of_seq (s:num->A) 0 = [] /\
  list_of_seq s (SUC n) = APPEND (list_of_seq s n) [s n]`;;

(* ------------------------------------------------------------------------- *)
(* Various trivial theorems.                                                 *)
(* ------------------------------------------------------------------------- *)

let NOT_CONS_NIL = Miz3_inline.prove
 (`!(h:A) t. ~(CONS h t = [])`,
  ("@binding:lists.ml:148:4:NOT_CONS_NIL:0", {miz|!(h:A) (t:(A)list).
    ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = []) [1] by REWRITE_TAC [distinctness "list"];
|miz}));;

let LAST_CLAUSES = Miz3_inline.prove
 (`(LAST [h:A] = h) /\
   (LAST (CONS h (CONS k t)) = LAST (CONS k t))`,
  ("@binding:lists.ml:152:4:LAST_CLAUSES:0", {miz|parameter h k be A;
parameter t be (A)list;
(LAST:(A)list->A) [(h:A)] = (h:A) /\
(LAST:(A)list->A)
((CONS:A->(A)list->(A)list) (h:A)
((CONS:A->(A)list->(A)list) (k:A) (t:(A)list))) =
(LAST:(A)list->A) ((CONS:A->(A)list->(A)list) (k:A) (t:(A)list)) [1] by REWRITE_TAC [LAST; NOT_CONS_NIL];
|miz}));;

let APPEND_NIL = Miz3_inline.prove
 (`!l:A list. APPEND l [] = l`,
  ("@binding:lists.ml:157:4:APPEND_NIL:0", {miz|!(l:(A)list).
    (APPEND:(A)list->(A)list->(A)list) (l:(A)list) [] = (l:(A)list) [1]
proof
  (APPEND:(A)list->(A)list->(A)list) [] [] = [] [2]
    by ASM_REWRITE_TAC [APPEND];
  !(h:A) (t:(A)list).
      (APPEND:(A)list->(A)list->(A)list) (t:(A)list) [] = (t:(A)list)
      ==> (APPEND:(A)list->(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
          [] =
          (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (APPEND:(A)list->(A)list->(A)list) (t:(A)list) [] =
           (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let APPEND_ASSOC = Miz3_inline.prove
 (`!(l:A list) m n. APPEND l (APPEND m n) = APPEND (APPEND l m) n`,
  ("@binding:lists.ml:161:4:APPEND_ASSOC:0", {miz|!(l:(A)list) (m:(A)list) (n:(A)list).
    (APPEND:(A)list->(A)list->(A)list) (l:(A)list)
    ((APPEND:(A)list->(A)list->(A)list) (m:(A)list) (n:(A)list)) =
    (APPEND:(A)list->(A)list->(A)list)
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list))
    (n:(A)list) [1]
proof
  !(m:(A)list) (n:(A)list).
      (APPEND:(A)list->(A)list->(A)list) []
      ((APPEND:(A)list->(A)list->(A)list) (m:(A)list) (n:(A)list)) =
      (APPEND:(A)list->(A)list->(A)list)
      ((APPEND:(A)list->(A)list->(A)list) [] (m:(A)list))
      (n:(A)list) [2] by ASM_REWRITE_TAC [APPEND];
  !(h:A) (t:(A)list).
      (!(m:(A)list) (n:(A)list).
           (APPEND:(A)list->(A)list->(A)list) (t:(A)list)
           ((APPEND:(A)list->(A)list->(A)list) (m:(A)list) (n:(A)list)) =
           (APPEND:(A)list->(A)list->(A)list)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (m:(A)list))
           (n:(A)list))
      ==> (!(m:(A)list) (n:(A)list).
               (APPEND:(A)list->(A)list->(A)list)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ((APPEND:(A)list->(A)list->(A)list) (m:(A)list)
               (n:(A)list)) =
               (APPEND:(A)list->(A)list->(A)list)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(A)list))
               (n:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(A)list) (n:(A)list).
               (APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               ((APPEND:(A)list->(A)list->(A)list) (m:(A)list)
               (n:(A)list)) =
               (APPEND:(A)list->(A)list->(A)list)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (m:(A)list))
               (n:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let REVERSE_APPEND = Miz3_inline.prove
 (`!(l:A list) m. REVERSE (APPEND l m) = APPEND (REVERSE m) (REVERSE l)`,
  ("@binding:lists.ml:165:4:REVERSE_APPEND:0", {miz|!(l:(A)list) (m:(A)list).
    (REVERSE:(A)list->(A)list)
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
    (APPEND:(A)list->(A)list->(A)list)
    ((REVERSE:(A)list->(A)list) (m:(A)list))
    ((REVERSE:(A)list->(A)list) (l:(A)list)) [1]
proof
  !(m:(A)list).
      (REVERSE:(A)list->(A)list)
      ((APPEND:(A)list->(A)list->(A)list) [] (m:(A)list)) =
      (APPEND:(A)list->(A)list->(A)list)
      ((REVERSE:(A)list->(A)list) (m:(A)list))
      ((REVERSE:(A)list->(A)list) []) [2]
    by ASM_REWRITE_TAC [APPEND; REVERSE; APPEND_NIL; APPEND_ASSOC];
  !(h:A) (t:(A)list).
      (!(m:(A)list).
           (REVERSE:(A)list->(A)list)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (m:(A)list)) =
           (APPEND:(A)list->(A)list->(A)list)
           ((REVERSE:(A)list->(A)list) (m:(A)list))
           ((REVERSE:(A)list->(A)list) (t:(A)list)))
      ==> (!(m:(A)list).
               (REVERSE:(A)list->(A)list)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(A)list)) =
               (APPEND:(A)list->(A)list->(A)list)
               ((REVERSE:(A)list->(A)list) (m:(A)list))
               ((REVERSE:(A)list->(A)list)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(A)list).
               (REVERSE:(A)list->(A)list)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (m:(A)list)) =
               (APPEND:(A)list->(A)list->(A)list)
               ((REVERSE:(A)list->(A)list) (m:(A)list))
               ((REVERSE:(A)list->(A)list) (t:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND; REVERSE; APPEND_NIL; APPEND_ASSOC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let REVERSE_REVERSE = Miz3_inline.prove
 (`!l:A list. REVERSE(REVERSE l) = l`,
  ("@binding:lists.ml:170:4:REVERSE_REVERSE:0", {miz|!(l:(A)list).
    (REVERSE:(A)list->(A)list) ((REVERSE:(A)list->(A)list) (l:(A)list)) =
    (l:(A)list) [1]
proof
  (REVERSE:(A)list->(A)list) ((REVERSE:(A)list->(A)list) []) = [] [2]
    by ASM_REWRITE_TAC [REVERSE; REVERSE_APPEND; APPEND];
  !(h:A) (t:(A)list).
      (REVERSE:(A)list->(A)list)
      ((REVERSE:(A)list->(A)list) (t:(A)list)) =
      (t:(A)list)
      ==> (REVERSE:(A)list->(A)list)
          ((REVERSE:(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (REVERSE:(A)list->(A)list)
           ((REVERSE:(A)list->(A)list) (t:(A)list)) =
           (t:(A)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REVERSE; REVERSE_APPEND; APPEND]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let REVERSE_EQ_EMPTY = Miz3_inline.prove
 (`!l:A list. REVERSE l = [] <=> l = []`,
  ("@binding:lists.ml:174:4:REVERSE_EQ_EMPTY:0", {miz|!(l:(A)list).
    ((REVERSE:(A)list->(A)list) (l:(A)list) = []) = (l:(A)list) = [] [1] by MESON_TAC [REVERSE_REVERSE; REVERSE];
|miz}));;

let CONS_11 = Miz3_inline.prove
 (`!(h1:A) h2 t1 t2. (CONS h1 t1 = CONS h2 t2) <=> (h1 = h2) /\ (t1 = t2)`,
  ("@binding:lists.ml:178:4:CONS_11:0", {miz|!(h1:A) (h2:A) (t1:(A)list) (t2:(A)list).
    ((CONS:A->(A)list->(A)list) (h1:A) (t1:(A)list) =
     (CONS:A->(A)list->(A)list) (h2:A) (t2:(A)list)) =
    ((h1:A) = (h2:A) /\ (t1:(A)list) = (t2:(A)list)) [1] by REWRITE_TAC [injectivity "list"];
|miz}));;

let list_CASES = Miz3_inline.prove
 (`!l:(A)list. (l = []) \/ ?h t. l = CONS h t`,
  ("@binding:lists.ml:182:4:list_CASES:0", {miz|!(l:(A)list).
    (l:(A)list) = [] \/
    (?(h:A) (t:(A)list).
         (l:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [1]
proof
  ((((\/) :bool->bool->bool)
    ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list)))
   (((?) :(A->bool)->bool)
    (\(h :A).
     (((?) :((A)list->bool)->bool)
      (\(t :(A)list).
       ((((=) :(A)list->(A)list->bool) (NIL :(A)list))
        (((CONS :A->(A)list->(A)list) (h :A)) (t :(A)list)))))))) [2]
    by REWRITE_TAC [CONS_11; NOT_CONS_NIL];
  !(h:A) (t:(A)list).
      (t:(A)list) = [] \/
      (?(h':A) (t':(A)list).
           (t:(A)list) = (CONS:A->(A)list->(A)list) (h':A) (t':(A)list))
      ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [] \/
          (?(h':A) (t':(A)list).
               (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
               (CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (t:(A)list) = [] \/
           (?(h:A) (t':(A)list).
                (t:(A)list) =
                (CONS:A->(A)list->(A)list) (h:A) (t':(A)list)) [4];
    ?(h':A) (t':(A)list). (h:A) = (h':A) /\ (t:(A)list) = (t':(A)list) [5]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONS_11; NOT_CONS_NIL]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LIST_EQ = Miz3_inline.prove
 (`!l1 l2:A list.
        l1 = l2 <=>
        LENGTH l1 = LENGTH l2 /\ !n. n < LENGTH l2 ==> EL n l1 = EL n l2`,
  ("@binding:lists.ml:187:4:LIST_EQ:0", {miz|!(l1:(A)list) (l2:(A)list).
    ((l1:(A)list) = (l2:(A)list)) =
    ((LENGTH:(A)list->num) (l1:(A)list) =
     (LENGTH:(A)list->num) (l2:(A)list) /\
     (!(n:num).
          (n:num) < (LENGTH:(A)list->num) (l2:(A)list)
          ==> (EL:num->(A)list->A) (n:num) (l1:(A)list) =
              (EL:num->(A)list->A) (n:num) (l2:(A)list))) [1]
proof
  ((((=) :bool->bool->bool)
    ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list)))
   ((((/\) :bool->bool->bool)
     ((((=) :num->num->bool) ((LENGTH :(A)list->num) (NIL :(A)list)))
      ((LENGTH :(A)list->num) (NIL :(A)list))))
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((<) :num->num->bool) (n :num))
         ((LENGTH :(A)list->num) (NIL :(A)list))))
       ((((=) :A->A->bool)
         (((EL :num->(A)list->A) (n :num)) (NIL :(A)list)))
        (((EL :num->(A)list->A) (n :num)) (NIL :(A)list)))))))) [2]
    by REWRITE_TAC [NOT_CONS_NIL; CONS_11; LENGTH; CONJUNCT1 LT; NOT_SUC];
  !(h:A) (t:(A)list).
      ([] = (t:(A)list)) =
      ((LENGTH:(A)list->num) [] = (LENGTH:(A)list->num) (t:(A)list) /\
       (!(n:num).
            (n:num) < (LENGTH:(A)list->num) (t:(A)list)
            ==> (EL:num->(A)list->A) (n:num) [] =
                (EL:num->(A)list->A) (n:num) (t:(A)list)))
      ==> ([] = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          ((LENGTH:(A)list->num) [] =
           (LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
           (!(n:num).
                (n:num) <
                (LENGTH:(A)list->num)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                ==> (EL:num->(A)list->A) (n:num) [] =
                    (EL:num->(A)list->A) (n:num)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume ([] = (t:(A)list)) =
           ((LENGTH:(A)list->num) [] =
            (LENGTH:(A)list->num) (t:(A)list) /\
            (!(n:num).
                 (n:num) < (LENGTH:(A)list->num) (t:(A)list)
                 ==> (EL:num->(A)list->A) (n:num) [] =
                     (EL:num->(A)list->A) (n:num) (t:(A)list))) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NOT_CONS_NIL; CONS_11; LENGTH; CONJUNCT1 LT; NOT_SUC]),4;
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           ((t:(A)list) = (l2:(A)list)) =
           ((LENGTH:(A)list->num) (t:(A)list) =
            (LENGTH:(A)list->num) (l2:(A)list) /\
            (!(n:num).
                 (n:num) < (LENGTH:(A)list->num) (l2:(A)list)
                 ==> (EL:num->(A)list->A) (n:num) (t:(A)list) =
                     (EL:num->(A)list->A) (n:num) (l2:(A)list))))
      ==> ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = []) =
          ((LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
           (LENGTH:(A)list->num) [] /\
           (!(n:num).
                (n:num) < (LENGTH:(A)list->num) []
                ==> (EL:num->(A)list->A) (n:num)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
                    (EL:num->(A)list->A) (n:num) [])) [5]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               ((t:(A)list) = (l2:(A)list)) =
               ((LENGTH:(A)list->num) (t:(A)list) =
                (LENGTH:(A)list->num) (l2:(A)list) /\
                (!(n:num).
                     (n:num) < (LENGTH:(A)list->num) (l2:(A)list)
                     ==> (EL:num->(A)list->A) (n:num) (t:(A)list) =
                         (EL:num->(A)list->A) (n:num) (l2:(A)list))) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NOT_CONS_NIL; CONS_11; LENGTH; CONJUNCT1 LT; NOT_SUC]),6;
  !(h:A) (h':A) (t:(A)list) (t':(A)list).
      ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = (t':(A)list)) =
      ((LENGTH:(A)list->num)
       ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
       (LENGTH:(A)list->num) (t':(A)list) /\
       (!(n:num).
            (n:num) < (LENGTH:(A)list->num) (t':(A)list)
            ==> (EL:num->(A)list->A) (n:num)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
                (EL:num->(A)list->A) (n:num) (t':(A)list)))
      ==> (!(l2:(A)list).
               ((t:(A)list) = (l2:(A)list)) =
               ((LENGTH:(A)list->num) (t:(A)list) =
                (LENGTH:(A)list->num) (l2:(A)list) /\
                (!(n:num).
                     (n:num) < (LENGTH:(A)list->num) (l2:(A)list)
                     ==> (EL:num->(A)list->A) (n:num) (t:(A)list) =
                         (EL:num->(A)list->A) (n:num) (l2:(A)list))))
      ==> ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
           (CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) =
          ((LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
           (LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) /\
           (!(n:num).
                (n:num) <
                (LENGTH:(A)list->num)
                ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list))
                ==> (EL:num->(A)list->A) (n:num)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
                    (EL:num->(A)list->A) (n:num)
                    ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)))) [7]
  proof
    let h h' be A;
    let t t' be (A)list;
    assume ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
            (t':(A)list)) =
           ((LENGTH:(A)list->num)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (LENGTH:(A)list->num) (t':(A)list) /\
            (!(n:num).
                 (n:num) < (LENGTH:(A)list->num) (t':(A)list)
                 ==> (EL:num->(A)list->A) (n:num)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
                     (EL:num->(A)list->A) (n:num) (t':(A)list))) [8];
    assume !(l2:(A)list).
               ((t:(A)list) = (l2:(A)list)) =
               ((LENGTH:(A)list->num) (t:(A)list) =
                (LENGTH:(A)list->num) (l2:(A)list) /\
                (!(n:num).
                     (n:num) < (LENGTH:(A)list->num) (l2:(A)list)
                     ==> (EL:num->(A)list->A) (n:num) (t:(A)list) =
                         (EL:num->(A)list->A) (n:num) (l2:(A)list))) [9];
    ((h:A) = (h':A) /\
     (LENGTH:(A)list->num) (t:(A)list) =
     (LENGTH:(A)list->num) (t':(A)list) /\
     (!(n:num).
          (n:num) < (LENGTH:(A)list->num) (t':(A)list)
          ==> (EL:num->(A)list->A) (n:num) (t:(A)list) =
              (EL:num->(A)list->A) (n:num) (t':(A)list))) =
    ((LENGTH:(A)list->num) (t:(A)list) =
     (LENGTH:(A)list->num) (t':(A)list) /\
     (0 < (SUC:num->num) ((LENGTH:(A)list->num) (t':(A)list))
      ==> (EL:num->(A)list->A) 0
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (EL:num->(A)list->A) 0
          ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list))) /\
     (!(n:num).
          (SUC:num->num) (n:num) <
          (SUC:num->num) ((LENGTH:(A)list->num) (t':(A)list))
          ==> (EL:num->(A)list->A) ((SUC:num->num) (n:num))
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
              (EL:num->(A)list->A) ((SUC:num->num) (n:num))
              ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)))) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EL; HD; TL; LT_0; LT_SUC; CONJ_ACI]),9,8;
    ((h:A) = (h':A) /\
     (LENGTH:(A)list->num) (t:(A)list) =
     (LENGTH:(A)list->num) (t':(A)list) /\
     (!(n:num).
          (n:num) < (LENGTH:(A)list->num) (t':(A)list)
          ==> (EL:num->(A)list->A) (n:num) (t:(A)list) =
              (EL:num->(A)list->A) (n:num) (t':(A)list))) =
    ((LENGTH:(A)list->num) (t:(A)list) =
     (LENGTH:(A)list->num) (t':(A)list) /\
     (!(n:num).
          (n:num) < (SUC:num->num) ((LENGTH:(A)list->num) (t':(A)list))
          ==> (EL:num->(A)list->A) (n:num)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
              (EL:num->(A)list->A) (n:num)
              ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV)
  [MESON [num_CASES] (parse_term "(!n. P n) <=> P 0 /\\ (!n. P(SUC n))")]),9,8,10;
    ((h:A) = (h':A) /\ (t:(A)list) = (t':(A)list)) =
    ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) =
     (SUC:num->num) ((LENGTH:(A)list->num) (t':(A)list)) /\
     (!(n:num).
          (n:num) < (SUC:num->num) ((LENGTH:(A)list->num) (t':(A)list))
          ==> (EL:num->(A)list->A) (n:num)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
              (EL:num->(A)list->A) (n:num)
              ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)))) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [SUC_INJ]),9,8,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL; CONS_11; LENGTH; CONJUNCT1 LT; NOT_SUC]),9,8,12;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT LIST_INDUCT_TAC),2,3,5,7;
|miz}));;

let LENGTH_APPEND = Miz3_inline.prove
 (`!(l:A list) m. LENGTH(APPEND l m) = LENGTH l + LENGTH m`,
  ("@binding:lists.ml:198:4:LENGTH_APPEND:0", {miz|!(l:(A)list) (m:(A)list).
    (LENGTH:(A)list->num)
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
    (LENGTH:(A)list->num) (l:(A)list) +
    (LENGTH:(A)list->num) (m:(A)list) [1]
proof
  !(m:(A)list).
      (LENGTH:(A)list->num)
      ((APPEND:(A)list->(A)list->(A)list) [] (m:(A)list)) =
      (LENGTH:(A)list->num) [] + (LENGTH:(A)list->num) (m:(A)list) [2]
    by ASM_REWRITE_TAC [APPEND; LENGTH; ADD_CLAUSES];
  !(h:A) (t:(A)list).
      (!(m:(A)list).
           (LENGTH:(A)list->num)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (m:(A)list)) =
           (LENGTH:(A)list->num) (t:(A)list) +
           (LENGTH:(A)list->num) (m:(A)list))
      ==> (!(m:(A)list).
               (LENGTH:(A)list->num)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(A)list)) =
               (LENGTH:(A)list->num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) +
               (LENGTH:(A)list->num) (m:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(A)list).
               (LENGTH:(A)list->num)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (m:(A)list)) =
               (LENGTH:(A)list->num) (t:(A)list) +
               (LENGTH:(A)list->num) (m:(A)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND; LENGTH; ADD_CLAUSES]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MAP_APPEND = Miz3_inline.prove
 (`!f:A->B. !l1 l2. MAP f (APPEND l1 l2) = APPEND (MAP f l1) (MAP f l2)`,
  ("@binding:lists.ml:202:4:MAP_APPEND:0", {miz|!(f:A->B) (l1:(A)list) (l2:(A)list).
    (MAP:(A->B)->(A)list->(B)list) (f:A->B)
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list)) =
    (APPEND:(B)list->(B)list->(B)list)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l1:(A)list))
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l2:(A)list)) [1]
proof
  let f be A->B;
  !(l2:(A)list).
      (MAP:(A->B)->(A)list->(B)list) (f:A->B)
      ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list)) =
      (APPEND:(B)list->(B)list->(B)list)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [])
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l2:(A)list)) [2]
    by ASM_REWRITE_TAC [MAP; APPEND];
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           (MAP:(A->B)->(A)list->(B)list) (f:A->B)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
           (l2:(A)list)) =
           (APPEND:(B)list->(B)list->(B)list)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list))
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l2:(A)list)))
      ==> (!(l2:(A)list).
               (MAP:(A->B)->(A)list->(B)list) (f:A->B)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (l2:(A)list)) =
               (APPEND:(B)list->(B)list->(B)list)
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l2:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               (MAP:(A->B)->(A)list->(B)list) (f:A->B)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (l2:(A)list)) =
               (APPEND:(B)list->(B)list->(B)list)
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list))
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l2:(A)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; APPEND]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_MAP = Miz3_inline.prove
 (`!l. !f:A->B. LENGTH (MAP f l) = LENGTH l`,
  ("@binding:lists.ml:206:4:LENGTH_MAP:0", {miz|!(l:(A)list) (f:A->B).
    (LENGTH:(B)list->num)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
    (LENGTH:(A)list->num) (l:(A)list) [1]
proof
  !(f:A->B).
      (LENGTH:(B)list->num)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
      (LENGTH:(A)list->num) [] [2] by ASM_REWRITE_TAC [MAP; LENGTH];
  !(h:A) (t:(A)list).
      (!(f:A->B).
           (LENGTH:(B)list->num)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
           (LENGTH:(A)list->num) (t:(A)list))
      ==> (!(f:A->B).
               (LENGTH:(B)list->num)
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
               (LENGTH:(A)list->num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(f:A->B).
               (LENGTH:(B)list->num)
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
               (LENGTH:(A)list->num) (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; LENGTH]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_EQ_NIL = Miz3_inline.prove
 (`!l:A list. (LENGTH l = 0) <=> (l = [])`,
  ("@binding:lists.ml:210:4:LENGTH_EQ_NIL:0", {miz|!(l:(A)list).
    ((LENGTH:(A)list->num) (l:(A)list) = 0) = (l:(A)list) = [] [1]
proof
  ((((=) :bool->bool->bool)
    ((((=) :num->num->bool) ((LENGTH :(A)list->num) (NIL :(A)list)))
     ((NUMERAL :num->num) (_0 :num))))
   ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))) [2]
    by REWRITE_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC];
  !(h:A) (t:(A)list).
      ((LENGTH:(A)list->num) (t:(A)list) = 0) = (t:(A)list) = []
      ==> ((LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
           0) =
          (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
          [] [3]
  proof
    let h be A;
    let t be (A)list;
    assume ((LENGTH:(A)list->num) (t:(A)list) = 0) = (t:(A)list) = [] [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_EQ_CONS = Miz3_inline.prove
 (`!(l:A list) n. LENGTH l = SUC n <=> ?h t. (l = CONS h t) /\ (LENGTH t = n)`,
  ("@binding:lists.ml:214:4:LENGTH_EQ_CONS:0", {miz|!(l:(A)list) (n:num).
    ((LENGTH:(A)list->num) (l:(A)list) = (SUC:num->num) (n:num)) =
    (?(h:A) (t:(A)list).
         (l:(A)list) = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) /\
         (LENGTH:(A)list->num) (t:(A)list) = (n:num)) [1]
proof
  !(n:num).
      ((LENGTH:(A)list->num) [] = (SUC:num->num) (n:num)) =
      (?(h:A) (t:(A)list).
           [] = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) /\
           (LENGTH:(A)list->num) (t:(A)list) = (n:num)) [2]
    by REWRITE_TAC [LENGTH; NOT_SUC; NOT_CONS_NIL];
  !(h:A) (t:(A)list).
      (!(n:num).
           ((LENGTH:(A)list->num) (t:(A)list) = (SUC:num->num) (n:num)) =
           (?(h':A) (t':(A)list).
                (t:(A)list) =
                (CONS:A->(A)list->(A)list) (h':A) (t':(A)list) /\
                (LENGTH:(A)list->num) (t':(A)list) = (n:num)))
      ==> (!(n:num).
               ((LENGTH:(A)list->num)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
                (SUC:num->num) (n:num)) =
               (?(h':A) (t':(A)list).
                    (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
                    (CONS:A->(A)list->(A)list) (h':A) (t':(A)list) /\
                    (LENGTH:(A)list->num) (t':(A)list) = (n:num))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(n:num).
               ((LENGTH:(A)list->num) (t:(A)list) =
                (SUC:num->num) (n:num)) =
               (?(h:A) (t':(A)list).
                    (t:(A)list) =
                    (CONS:A->(A)list->(A)list) (h:A) (t':(A)list) /\
                    (LENGTH:(A)list->num) (t':(A)list) = (n:num)) [4];
    !(n:num).
        ((LENGTH:(A)list->num) (t:(A)list) = (n:num)) =
        (?(h':A) (t':(A)list).
             ((h:A) = (h':A) /\ (t:(A)list) = (t':(A)list)) /\
             (LENGTH:(A)list->num) (t':(A)list) = (n:num)) [5]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
    !(n:num).
        ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) =
         (SUC:num->num) (n:num)) =
        (?(h':A) (t':(A)list).
             (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
             (CONS:A->(A)list->(A)list) (h':A) (t':(A)list) /\
             (LENGTH:(A)list->num) (t':(A)list) = (n:num)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [SUC_INJ; CONS_11]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LENGTH; NOT_SUC; NOT_CONS_NIL]),4,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_REVERSE = Miz3_inline.prove
 (`!l:A list. LENGTH(REVERSE l) = LENGTH l`,
  ("@binding:lists.ml:219:4:LENGTH_REVERSE:0", {miz|!(l:(A)list).
    (LENGTH:(A)list->num) ((REVERSE:(A)list->(A)list) (l:(A)list)) =
    (LENGTH:(A)list->num) (l:(A)list) [1]
proof
  (LENGTH:(A)list->num) ((REVERSE:(A)list->(A)list) []) =
  (LENGTH:(A)list->num) [] [2]
    by ASM_REWRITE_TAC [REVERSE; LENGTH_APPEND; LENGTH];
  !(h:A) (t:(A)list).
      (LENGTH:(A)list->num) ((REVERSE:(A)list->(A)list) (t:(A)list)) =
      (LENGTH:(A)list->num) (t:(A)list)
      ==> (LENGTH:(A)list->num)
          ((REVERSE:(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (LENGTH:(A)list->num)
           ((REVERSE:(A)list->(A)list) (t:(A)list)) =
           (LENGTH:(A)list->num) (t:(A)list) [4];
    (LENGTH:(A)list->num) (t:(A)list) + (SUC:num->num) 0 =
    (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REVERSE; LENGTH_APPEND; LENGTH]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MAP_o = Miz3_inline.prove
 (`!f:A->B. !g:B->C. !l. MAP (g o f) l = MAP g (MAP f l)`,
  ("@binding:lists.ml:225:4:MAP_o:0", {miz|!(f:A->B) (g:B->C) (l:(A)list).
    (MAP:(A->C)->(A)list->(C)list) ((g:B->C) o (f:A->B)) (l:(A)list) =
    (MAP:(B->C)->(B)list->(C)list) (g:B->C)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) [1]
proof
  let f be A->B;
  let g be B->C;
  (MAP:(A->C)->(A)list->(C)list) ((g:B->C) o (f:A->B)) [] =
  (MAP:(B->C)->(B)list->(C)list) (g:B->C)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) [2]
    by ASM_REWRITE_TAC [MAP; o_THM];
  !(h:A) (t:(A)list).
      (MAP:(A->C)->(A)list->(C)list) ((g:B->C) o (f:A->B)) (t:(A)list) =
      (MAP:(B->C)->(B)list->(C)list) (g:B->C)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list))
      ==> (MAP:(A->C)->(A)list->(C)list) ((g:B->C) o (f:A->B))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (MAP:(B->C)->(B)list->(C)list) (g:B->C)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (MAP:(A->C)->(A)list->(C)list) ((g:B->C) o (f:A->B))
           (t:(A)list) =
           (MAP:(B->C)->(B)list->(C)list) (g:B->C)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; o_THM]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MAP_EQ = Miz3_inline.prove
 (`!(f:A->B) g l. ALL (\x. f x = g x) l ==> (MAP f l = MAP g l)`,
  ("@binding:lists.ml:230:4:MAP_EQ:0", {miz|!(f:A->B) (g:A->B) (l:(A)list).
    (ALL:(A->bool)->(A)list->bool)
    (\(x:A). (f:A->B) (x:A) = (g:A->B) (x:A))
    (l:(A)list)
    ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
        (MAP:(A->B)->(A)list->(B)list) (g:A->B) (l:(A)list) [1]
proof
  let f be A->B;
  let g be A->B;
  (ALL:(A->bool)->(A)list->bool)
  (\(x:A). (f:A->B) (x:A) = (g:A->B) (x:A))
  []
  ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] =
      (MAP:(A->B)->(A)list->(B)list) (g:A->B) [] [2]
    by REWRITE_TAC [MAP; ALL];
  !(h:A) (t:(A)list).
      ((ALL:(A->bool)->(A)list->bool)
       (\(x:A). (f:A->B) (x:A) = (g:A->B) (x:A))
       (t:(A)list)
       ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
           (MAP:(A->B)->(A)list->(B)list) (g:A->B) (t:(A)list))
      ==> (ALL:(A->bool)->(A)list->bool)
          (\(x:A). (f:A->B) (x:A) = (g:A->B) (x:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (MAP:(A->B)->(A)list->(B)list) (g:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL:(A->bool)->(A)list->bool)
           (\(x:A). (f:A->B) (x:A) = (g:A->B) (x:A))
           (t:(A)list)
           ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
               (MAP:(A->B)->(A)list->(B)list) (g:A->B) (t:(A)list) [4];
    (f:A->B) (h:A) = (g:A->B) (h:A) /\
    (ALL:(A->bool)->(A)list->bool)
    (\(x:A). (f:A->B) (x:A) = (g:A->B) (x:A))
    (t:(A)list)
    ==> (CONS:B->(B)list->(B)list) ((f:A->B) (h:A))
        ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
        (CONS:B->(B)list->(B)list) ((g:A->B) (h:A))
        ((MAP:(A->B)->(A)list->(B)list) (g:A->B) (t:(A)list)) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; ALL]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_IMP = Miz3_inline.prove
 (`!P Q l:A list. (!x. MEM x l /\ P x ==> Q x) /\ ALL P l ==> ALL Q l`,
  ("@binding:lists.ml:235:4:ALL_IMP:0", {miz|!(P:A->bool) (Q:A->bool) (l:(A)list).
    (!(x:A).
         (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\ (P:A->bool) (x:A)
         ==> (Q:A->bool) (x:A)) /\
    (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list)
    ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (l:(A)list) [1]
proof
  let P be A->bool;
  let Q be A->bool;
  (!(x:A).
       (MEM:A->(A)list->bool) (x:A) [] /\ (P:A->bool) (x:A)
       ==> (Q:A->bool) (x:A)) /\
  (ALL:(A->bool)->(A)list->bool) (P:A->bool) []
  ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) [] [2]
    by REWRITE_TAC [MEM; ALL];
  !(h:A) (t:(A)list).
      ((!(x:A).
            (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
            (P:A->bool) (x:A)
            ==> (Q:A->bool) (x:A)) /\
       (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
       ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list))
      ==> (!(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
               (P:A->bool) (x:A)
               ==> (Q:A->bool) (x:A)) /\
          (ALL:(A->bool)->(A)list->bool) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (!(x:A).
                (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
                (P:A->bool) (x:A)
                ==> (Q:A->bool) (x:A)) /\
           (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
           ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [4];
    (!(x:A).
         ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
         (P:A->bool) (x:A)
         ==> (Q:A->bool) (x:A)) /\
    (P:A->bool) (h:A) /\
    (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
    ==> (Q:A->bool) (h:A) /\
        (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; ALL]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let NOT_EX = Miz3_inline.prove
 (`!P l:A list. ~(EX P l) <=> ALL (\x. ~(P x)) l`,
  ("@binding:lists.ml:240:4:NOT_EX:0", {miz|!(P:A->bool) (l:(A)list).
    ~(EX:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) =
    (ALL:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A))
    (l:(A)list) [1]
proof
  let P be A->bool;
  ~(EX:(A->bool)->(A)list->bool) (P:A->bool) [] =
  (ALL:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A)) [] [2]
    by ASM_REWRITE_TAC [EX; ALL; DE_MORGAN_THM];
  !(h:A) (t:(A)list).
      ~(EX:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) =
      (ALL:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A))
      (t:(A)list)
      ==> ~(EX:(A->bool)->(A)list->bool) (P:A->bool)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (ALL:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume ~(EX:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) =
           (ALL:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A))
           (t:(A)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EX; ALL; DE_MORGAN_THM]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let NOT_ALL = Miz3_inline.prove
 (`!P l:A list. ~(ALL P l) <=> EX (\x. ~(P x)) l`,
  ("@binding:lists.ml:245:4:NOT_ALL:0", {miz|!(P:A->bool) (l:(A)list).
    ~(ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) =
    (EX:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A))
    (l:(A)list) [1]
proof
  let P be A->bool;
  ~(ALL:(A->bool)->(A)list->bool) (P:A->bool) [] =
  (EX:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A)) [] [2]
    by ASM_REWRITE_TAC [EX; ALL; DE_MORGAN_THM];
  !(h:A) (t:(A)list).
      ~(ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) =
      (EX:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A))
      (t:(A)list)
      ==> ~(ALL:(A->bool)->(A)list->bool) (P:A->bool)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (EX:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume ~(ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) =
           (EX:(A->bool)->(A)list->bool) (\(x:A). ~(P:A->bool) (x:A))
           (t:(A)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EX; ALL; DE_MORGAN_THM]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_MAP = Miz3_inline.prove
 (`!P (f:A->B) l. ALL P (MAP f l) <=> ALL (P o f) l`,
  ("@binding:lists.ml:250:4:ALL_MAP:0", {miz|!(P:B->bool) (f:A->B) (l:(A)list).
    (ALL:(B->bool)->(B)list->bool) (P:B->bool)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
    (ALL:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B)) (l:(A)list) [1]
proof
  let P be B->bool;
  let f be A->B;
  (ALL:(B->bool)->(B)list->bool) (P:B->bool)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
  (ALL:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B)) [] [2]
    by ASM_REWRITE_TAC [ALL; MAP; o_THM];
  !(h:A) (t:(A)list).
      (ALL:(B->bool)->(B)list->bool) (P:B->bool)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
      (ALL:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B))
      (t:(A)list)
      ==> (ALL:(B->bool)->(B)list->bool) (P:B->bool)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (ALL:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL:(B->bool)->(B)list->bool) (P:B->bool)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
           (ALL:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B))
           (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL; MAP; o_THM]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_EQ = Miz3_inline.prove
 (`!l:A list.
        ALL R l /\ (!x. R x ==> (P x <=> Q x)) ==> (ALL P l <=> ALL Q l)`,
  ("@binding:lists.ml:255:4:ALL_EQ:0", {miz|parameter R P Q be A->bool;
!(l:(A)list).
    (ALL:(A->bool)->(A)list->bool) (R:A->bool) (l:(A)list) /\
    (!(x:A).
         (R:A->bool) (x:A) ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A))
    ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) =
        (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (l:(A)list) [1]
proof
  (ALL:(A->bool)->(A)list->bool) (R:A->bool) [] /\
  (!(x:A). (R:A->bool) (x:A) ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A))
  ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool) [] =
      (ALL:(A->bool)->(A)list->bool) (Q:A->bool) [] [2]
    by REWRITE_TAC [ALL];
  !(h:A) (t:(A)list).
      ((ALL:(A->bool)->(A)list->bool) (R:A->bool) (t:(A)list) /\
       (!(x:A).
            (R:A->bool) (x:A) ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A))
       ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) =
           (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list))
      ==> (ALL:(A->bool)->(A)list->bool) (R:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
          (!(x:A).
               (R:A->bool) (x:A)
               ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A))
      ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (ALL:(A->bool)->(A)list->bool) (Q:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL:(A->bool)->(A)list->bool) (R:A->bool) (t:(A)list) /\
           (!(x:A).
                (R:A->bool) (x:A)
                ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A))
           ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) =
               (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [4];
    (!(x:A).
         (R:A->bool) (x:A) ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A))
    ==> (ALL:(A->bool)->(A)list->bool) (R:A->bool) (t:(A)list)
    ==> (R:A->bool) (h:A)
    ==> ((P:A->bool) (h:A) /\
         (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)) =
        ((Q:A->bool) (h:A) /\
         (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list)) [5]
    proof
      assume !(x:A).
                 (R:A->bool) (x:A)
                 ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A) [6];
      assume (ALL:(A->bool)->(A)list->bool) (R:A->bool) (t:(A)list) [7];
      assume (R:A->bool) (h:A) [8];
      (P:A->bool) (h:A) = (Q:A->bool) (h:A) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,8,7,6,8;
      (ALL:(A->bool)->(A)list->bool) (R:A->bool) (t:(A)list) /\
      (!(x:A).
           (R:A->bool) (x:A) ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A)) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,8,7,6;
      (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) =
      (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,8,7,6,10;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (BINOP_TAC),4,8,7,6,9,11;
    ((R:A->bool) (h:A) /\
     (ALL:(A->bool)->(A)list->bool) (R:A->bool) (t:(A)list)) /\
    (!(x:A).
         (R:A->bool) (x:A) ==> (P:A->bool) (x:A) = (Q:A->bool) (x:A))
    ==> ((P:A->bool) (h:A) /\
         (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)) =
        ((Q:A->bool) (h:A) /\
         (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list)) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_T = Miz3_inline.prove
 (`!l:A list. ALL (\x. T) l`,
  ("@binding:lists.ml:262:4:ALL_T:0", {miz|!(l:(A)list).
    (ALL:(A->bool)->(A)list->bool) (\(x:A). (T:bool)) (l:(A)list) [1]
proof
  (ALL:(A->bool)->(A)list->bool) (\(x:A). (T:bool)) [] [2]
    by ASM_REWRITE_TAC [ALL];
  !(h:A) (t:(A)list).
      (ALL:(A->bool)->(A)list->bool) (\(x:A). (T:bool)) (t:(A)list)
      ==> (ALL:(A->bool)->(A)list->bool) (\(x:A). (T:bool))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL:(A->bool)->(A)list->bool) (\(x:A). (T:bool))
           (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MAP_EQ_ALL2 = Miz3_inline.prove
 (`!(f:A->B) l m. ALL2 (\x y. f x = f y) l m ==> MAP f l = MAP f m`,
  ("@binding:lists.ml:266:4:MAP_EQ_ALL2:0", {miz|!(f:A->B) (l:(A)list) (m:(A)list).
    (ALL2:(A->A->bool)->(A)list->(A)list->bool)
    (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
    (l:(A)list)
    (m:(A)list)
    ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
        (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list) [1]
proof
  let f be A->B;
  (ALL2:(A->A->bool)->(A)list->(A)list->bool)
  (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
  []
  []
  ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] =
      (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] [2]
    by ASM_REWRITE_TAC [MAP; ALL2; CONS_11];
  !(h:A) (t:(A)list).
      ((ALL2:(A->A->bool)->(A)list->(A)list->bool)
       (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
       []
       (t:(A)list)
       ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] =
           (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list))
      ==> (ALL2:(A->A->bool)->(A)list->(A)list->bool)
          (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
          []
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] =
          (MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL2:(A->A->bool)->(A)list->(A)list->bool)
           (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
           []
           (t:(A)list)
           ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] =
               (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; ALL2; CONS_11]),4;
  !(h:A) (t:(A)list).
      (!(m:(A)list).
           (ALL2:(A->A->bool)->(A)list->(A)list->bool)
           (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
           (t:(A)list)
           (m:(A)list)
           ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
               (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list))
      ==> (ALL2:(A->A->bool)->(A)list->(A)list->bool)
          (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
          []
      ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] [5]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(A)list).
               (ALL2:(A->A->bool)->(A)list->(A)list->bool)
               (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
               (t:(A)list)
               (m:(A)list)
               ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
                   (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; ALL2; CONS_11]),6;
  !(h:A) (h':A) (t:(A)list) (t':(A)list).
      ((ALL2:(A->A->bool)->(A)list->(A)list->bool)
       (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
       ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
       (t':(A)list)
       ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
           (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t':(A)list))
      ==> (!(m:(A)list).
               (ALL2:(A->A->bool)->(A)list->(A)list->bool)
               (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
               (t:(A)list)
               (m:(A)list)
               ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
                   (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list))
      ==> (ALL2:(A->A->bool)->(A)list->(A)list->bool)
          (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
          ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list))
      ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) [7]
  proof
    let h h' be A;
    let t t' be (A)list;
    assume (ALL2:(A->A->bool)->(A)list->(A)list->bool)
           (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
           (t':(A)list)
           ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
               (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t':(A)list) [8];
    assume !(m:(A)list).
               (ALL2:(A->A->bool)->(A)list->(A)list->bool)
               (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
               (t:(A)list)
               (m:(A)list)
               ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
                   (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list) [9];
    (f:A->B) (h:A) = (f:A->B) (h':A) /\
    (ALL2:(A->A->bool)->(A)list->(A)list->bool)
    (\(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A))
    (t:(A)list)
    (t':(A)list)
    ==> (f:A->B) (h:A) = (f:A->B) (h':A) /\
        (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
        (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t':(A)list) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),9,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MAP; ALL2; CONS_11]),9,8,10;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT LIST_INDUCT_TAC),2,3,5,7;
|miz}));;

let ALL2_MAP = Miz3_inline.prove
 (`!P (f:A->B) l. ALL2 P (MAP f l) l <=> ALL (\a. P (f a) a) l`,
  ("@binding:lists.ml:272:4:ALL2_MAP:0", {miz|!(P:B->A->bool) (f:A->B) (l:(A)list).
    (ALL2:(B->A->bool)->(B)list->(A)list->bool) (P:B->A->bool)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list))
    (l:(A)list) =
    (ALL:(A->bool)->(A)list->bool)
    (\(a:A). (P:B->A->bool) ((f:A->B) (a:A)) (a:A))
    (l:(A)list) [1]
proof
  let P be B->A->bool;
  let f be A->B;
  (ALL2:(B->A->bool)->(B)list->(A)list->bool) (P:B->A->bool)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [])
  [] =
  (ALL:(A->bool)->(A)list->bool)
  (\(a:A). (P:B->A->bool) ((f:A->B) (a:A)) (a:A))
  [] [2] by ASM_REWRITE_TAC [ALL2; MAP; ALL];
  !(h:A) (t:(A)list).
      (ALL2:(B->A->bool)->(B)list->(A)list->bool) (P:B->A->bool)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list))
      (t:(A)list) =
      (ALL:(A->bool)->(A)list->bool)
      (\(a:A). (P:B->A->bool) ((f:A->B) (a:A)) (a:A))
      (t:(A)list)
      ==> (ALL2:(B->A->bool)->(B)list->(A)list->bool) (P:B->A->bool)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (ALL:(A->bool)->(A)list->bool)
          (\(a:A). (P:B->A->bool) ((f:A->B) (a:A)) (a:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL2:(B->A->bool)->(B)list->(A)list->bool) (P:B->A->bool)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list))
           (t:(A)list) =
           (ALL:(A->bool)->(A)list->bool)
           (\(a:A). (P:B->A->bool) ((f:A->B) (a:A)) (a:A))
           (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2; MAP; ALL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MAP_EQ_DEGEN = Miz3_inline.prove
 (`!l (f:A->A). ALL (\x. f(x) = x) l ==> (MAP f l = l)`,
  ("@binding:lists.ml:277:4:MAP_EQ_DEGEN:0", {miz|!(l:(A)list) (f:A->A).
    (ALL:(A->bool)->(A)list->bool) (\(x:A). (f:A->A) (x:A) = (x:A))
    (l:(A)list)
    ==> (MAP:(A->A)->(A)list->(A)list) (f:A->A) (l:(A)list) =
        (l:(A)list) [1]
proof
  !(f:A->A).
      (ALL:(A->bool)->(A)list->bool) (\(x:A). (f:A->A) (x:A) = (x:A))
      []
      ==> (MAP:(A->A)->(A)list->(A)list) (f:A->A) [] = [] [2]
    by REWRITE_TAC [ALL; MAP; CONS_11];
  !(h:A) (t:(A)list).
      (!(f:A->A).
           (ALL:(A->bool)->(A)list->bool)
           (\(x:A). (f:A->A) (x:A) = (x:A))
           (t:(A)list)
           ==> (MAP:(A->A)->(A)list->(A)list) (f:A->A) (t:(A)list) =
               (t:(A)list))
      ==> (!(f:A->A).
               (ALL:(A->bool)->(A)list->bool)
               (\(x:A). (f:A->A) (x:A) = (x:A))
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ==> (MAP:(A->A)->(A)list->(A)list) (f:A->A)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
                   (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(f:A->A).
               (ALL:(A->bool)->(A)list->bool)
               (\(x:A). (f:A->A) (x:A) = (x:A))
               (t:(A)list)
               ==> (MAP:(A->A)->(A)list->(A)list) (f:A->A) (t:(A)list) =
                   (t:(A)list) [4];
    !(f:A->A).
        (ALL:(A->bool)->(A)list->bool) (\(x:A). (f:A->A) (x:A) = (x:A))
        (t:(A)list)
        ==> (f:A->A) (h:A) = (h:A)
        ==> (f:A->A) (h:A) = (h:A) [5]
    proof
      let f be A->A;
      assume (ALL:(A->bool)->(A)list->bool)
             (\(x:A). (f:A->A) (x:A) = (x:A))
             (t:(A)list) [6];
      assume (f:A->A) (h:A) = (h:A) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,7,6;
    !(f:A->A).
        (ALL:(A->bool)->(A)list->bool) (\(x:A). (f:A->A) (x:A) = (x:A))
        (t:(A)list)
        ==> (f:A->A) (h:A) = (h:A)
        ==> (MAP:(A->A)->(A)list->(A)list) (f:A->A) (t:(A)list) =
            (t:(A)list) [8]
    proof
      let f be A->A;
      assume (ALL:(A->bool)->(A)list->bool)
             (\(x:A). (f:A->A) (x:A) = (x:A))
             (t:(A)list) [9];
      assume (f:A->A) (h:A) = (h:A) [10];
      (MAP:(A->A)->(A)list->(A)list) (f:A->A) (t:(A)list) = (t:(A)list) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,10,9,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,11;
    !(f:A->A).
        (f:A->A) (h:A) = (h:A) /\
        (ALL:(A->bool)->(A)list->bool) (\(x:A). (f:A->A) (x:A) = (x:A))
        (t:(A)list)
        ==> (f:A->A) (h:A) = (h:A) /\
            (MAP:(A->A)->(A)list->(A)list) (f:A->A) (t:(A)list) =
            (t:(A)list) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),4,5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP; CONS_11]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL2_AND_RIGHT = Miz3_inline.prove
 (`!l m P Q. ALL2 (\(x:A) (y:B). P x /\ Q x y) l m <=> ALL P l /\ ALL2 Q l m`,
  ("@binding:lists.ml:283:4:ALL2_AND_RIGHT:0", {miz|!(l:(A)list) (m:(B)list) (P:A->bool) (Q:A->B->bool).
    (ALL2:(A->B->bool)->(A)list->(B)list->bool)
    (\(x:A) (y:B). (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
    (l:(A)list)
    (m:(B)list) =
    ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) /\
     (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
     (l:(A)list)
     (m:(B)list)) [1]
proof
  !(P:A->bool) (Q:A->B->bool).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool)
      (\(x:A) (y:B). (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
      []
      [] =
      (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool) [] [] [2]
    by ASM_REWRITE_TAC [ALL; ALL2];
  !(h:B) (t:(B)list).
      (!(P:A->bool) (Q:A->B->bool).
           (ALL2:(A->B->bool)->(A)list->(B)list->bool)
           (\(x:A) (y:B).
                (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
           []
           (t:(B)list) =
           (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
           []
           (t:(B)list))
      ==> (!(P:A->bool) (Q:A->B->bool).
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (\(x:A) (y:B).
                    (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
               []
               ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list)) =
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (Q:A->B->bool)
               []
               ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) [3]
  proof
    let h be B;
    let t be (B)list;
    assume !(P:A->bool) (Q:A->B->bool).
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (\(x:A) (y:B).
                    (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
               []
               (t:(B)list) =
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (Q:A->B->bool)
               []
               (t:(B)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL; ALL2]),4;
  !(m:(B)list) (P:A->bool) (Q:A->B->bool).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool)
      (\(x:A) (y:B). (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
      []
      (m:(B)list) =
      (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool) []
      (m:(B)list) [5] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(m:(B)list) (P:A->bool) (Q:A->B->bool).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool)
      (\(x:A) (y:B). (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
      []
      (m:(B)list) =
      ((ALL:(A->bool)->(A)list->bool) (P:A->bool) [] /\
       (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool) []
       (m:(B)list)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [ALL; ALL2]),5;
  !(h:A) (t:(A)list).
      (!(m:(B)list) (P:A->bool) (Q:A->B->bool).
           (ALL2:(A->B->bool)->(A)list->(B)list->bool)
           (\(x:A) (y:B).
                (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
           (t:(A)list)
           (m:(B)list) =
           ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) /\
            (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
            (t:(A)list)
            (m:(B)list)))
      ==> (!(m:(B)list) (P:A->bool) (Q:A->B->bool).
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (\(x:A) (y:B).
                    (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(B)list) =
               ((ALL:(A->bool)->(A)list->bool) (P:A->bool)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
                (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                (Q:A->B->bool)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                (m:(B)list))) [7]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(B)list) (P:A->bool) (Q:A->B->bool).
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (\(x:A) (y:B).
                    (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
               (t:(A)list)
               (m:(B)list) =
               ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) /\
                (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                (Q:A->B->bool)
                (t:(A)list)
                (m:(B)list)) [8];
    !(P:A->bool) (Q:A->B->bool).
        (ALL2:(A->B->bool)->(A)list->(B)list->bool)
        (\(x:A) (y:B). (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        [] =
        (((P:A->bool) (h:A) /\
          (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)) /\
         (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
         []) [9]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL; ALL2]),8;
    !(h':B) (t':(B)list).
        (!(P:A->bool) (Q:A->B->bool).
             (ALL2:(A->B->bool)->(A)list->(B)list->bool)
             (\(x:A) (y:B).
                  (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             (t':(B)list) =
             (((P:A->bool) (h:A) /\
               (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)) /\
              (ALL2:(A->B->bool)->(A)list->(B)list->bool)
              (Q:A->B->bool)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
              (t':(B)list)))
        ==> (!(P:A->bool) (Q:A->B->bool).
                 (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                 (\(x:A) (y:B).
                      (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list)) =
                 (((P:A->bool) (h:A) /\
                   (ALL:(A->bool)->(A)list->bool) (P:A->bool)
                   (t:(A)list)) /\
                  (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                  (Q:A->B->bool)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                  ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list)))) [10]
    proof
      let h' be B;
      let t' be (B)list;
      assume !(P:A->bool) (Q:A->B->bool).
                 (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                 (\(x:A) (y:B).
                      (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 (t':(B)list) =
                 (((P:A->bool) (h:A) /\
                   (ALL:(A->bool)->(A)list->bool) (P:A->bool)
                   (t:(A)list)) /\
                  (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                  (Q:A->B->bool)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                  (t':(B)list)) [11];
      !(P:A->bool) (Q:A->B->bool).
          (((P:A->bool) (h:A) /\ (Q:A->B->bool) (h:A) (h':B)) /\
           (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) /\
           (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
           (t:(A)list)
           (t':(B)list)) =
          (((P:A->bool) (h:A) /\
            (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)) /\
           (Q:A->B->bool) (h:A) (h':B) /\
           (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
           (t:(A)list)
           (t':(B)list)) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [CONJ_ACI]),8,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ALL; ALL2]),8,11,12;
    !(m:(B)list) (P:A->bool) (Q:A->B->bool).
        (ALL2:(A->B->bool)->(A)list->(B)list->bool)
        (\(x:A) (y:B). (P:A->bool) (x:A) /\ (Q:A->B->bool) (x:A) (y:B))
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        (m:(B)list) =
        (((P:A->bool) (h:A) /\
          (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)) /\
         (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
         (m:(B)list)) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),8,9,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL; ALL2]),8,13;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
|miz}));;

let ITLIST_APPEND = Miz3_inline.prove
 (`!(f:A->B->B) a l1 l2.
        ITLIST f (APPEND l1 l2) a = ITLIST f l1 (ITLIST f l2 a)`,
  ("@binding:lists.ml:289:4:ITLIST_APPEND:0", {miz|!(f:A->B->B) (a:B) (l1:(A)list) (l2:(A)list).
    (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list))
    (a:B) =
    (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B) (l1:(A)list)
    ((ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B) (l2:(A)list) (a:B)) [1]
proof
  let f be A->B->B;
  let a be B;
  !(l2:(A)list).
      (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
      ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list))
      (a:B) =
      (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B) []
      ((ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B) (l2:(A)list)
      (a:B)) [2] by ASM_REWRITE_TAC [ITLIST; APPEND];
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
           (l2:(A)list))
           (a:B) =
           (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B) (t:(A)list)
           ((ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B) (l2:(A)list)
           (a:B)))
      ==> (!(l2:(A)list).
               (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (l2:(A)list))
               (a:B) =
               (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ((ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
                (l2:(A)list)
               (a:B))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (l2:(A)list))
               (a:B) =
               (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
               (t:(A)list)
               ((ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
                (l2:(A)list)
               (a:B)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ITLIST; APPEND]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ITLIST_EXTRA = Miz3_inline.prove
 (`!(f:A->B->B) l. ITLIST f (APPEND l [a]) b = ITLIST f l (f a b)`,
  ("@binding:lists.ml:295:4:ITLIST_EXTRA:0", {miz|parameter a be A;
parameter b be B;
!(f:A->B->B) (l:(A)list).
    (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B)
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) [(a:A)])
    (b:B) =
    (ITLIST:(A->B->B)->(A)list->B->B) (f:A->B->B) (l:(A)list)
    ((f:A->B->B) (a:A) (b:B)) [1] by REWRITE_TAC [ITLIST_APPEND; ITLIST];
|miz}));;

let ALL_MP = Miz3_inline.prove
 (`!P Q (l:A list). ALL (\x. P x ==> Q x) l /\ ALL P l ==> ALL Q l`,
  ("@binding:lists.ml:299:4:ALL_MP:0", {miz|!(P:A->bool) (Q:A->bool) (l:(A)list).
    (ALL:(A->bool)->(A)list->bool)
    (\(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
    (l:(A)list) /\
    (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list)
    ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (l:(A)list) [1]
proof
  let P be A->bool;
  let Q be A->bool;
  (ALL:(A->bool)->(A)list->bool)
  (\(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
  [] /\
  (ALL:(A->bool)->(A)list->bool) (P:A->bool) []
  ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) [] [2]
    by REWRITE_TAC [ALL];
  !(h:A) (t:(A)list).
      ((ALL:(A->bool)->(A)list->bool)
       (\(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
       (t:(A)list) /\
       (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
       ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list))
      ==> (ALL:(A->bool)->(A)list->bool)
          (\(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
          (ALL:(A->bool)->(A)list->bool) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL:(A->bool)->(A)list->bool)
           (\(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
           (t:(A)list) /\
           (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
           ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [4];
    (((P:A->bool) (h:A) ==> (Q:A->bool) (h:A)) /\
     (ALL:(A->bool)->(A)list->bool)
     (\(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
     (t:(A)list)) /\
    (P:A->bool) (h:A) /\
    (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
    ==> (Q:A->bool) (h:A) /\
        (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let AND_ALL = Miz3_inline.prove
 (`!l:A list. ALL P l /\ ALL Q l <=> ALL (\x. P x /\ Q x) l`,
  ("@binding:lists.ml:304:4:AND_ALL:0", {miz|parameter P Q be A->bool;
!(l:(A)list).
    ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) /\
     (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (l:(A)list)) =
    (ALL:(A->bool)->(A)list->bool)
    (\(x:A). (P:A->bool) (x:A) /\ (Q:A->bool) (x:A))
    (l:(A)list) [1]
proof
  (ALL:(A->bool)->(A)list->bool)
  (\(x:A). (P:A->bool) (x:A) /\ (Q:A->bool) (x:A))
  [] =
  ((ALL:(A->bool)->(A)list->bool) (P:A->bool) [] /\
   (ALL:(A->bool)->(A)list->bool) (Q:A->bool) []) [2]
    by ASM_REWRITE_TAC [ALL; CONJ_ACI];
  !(h:A) (t:(A)list).
      (ALL:(A->bool)->(A)list->bool)
      (\(x:A). (P:A->bool) (x:A) /\ (Q:A->bool) (x:A))
      (t:(A)list) =
      ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) /\
       (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list))
      ==> (ALL:(A->bool)->(A)list->bool)
          (\(x:A). (P:A->bool) (x:A) /\ (Q:A->bool) (x:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          ((ALL:(A->bool)->(A)list->bool) (P:A->bool)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
           (ALL:(A->bool)->(A)list->bool) (Q:A->bool)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL:(A->bool)->(A)list->bool)
           (\(x:A). (P:A->bool) (x:A) /\ (Q:A->bool) (x:A))
           (t:(A)list) =
           ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) /\
            (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL; CONJ_ACI]),4;
  !(l:(A)list).
      (ALL:(A->bool)->(A)list->bool)
      (\(x:A). (P:A->bool) (x:A) /\ (Q:A->bool) (x:A))
      (l:(A)list) =
      ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) /\
       (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (l:(A)list)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),5;
|miz}));;

let EX_IMP = Miz3_inline.prove
 (`!P Q (l:A list). (!x. MEM x l /\ P x ==> Q x) /\ EX P l ==> EX Q l`,
  ("@binding:lists.ml:309:4:EX_IMP:0", {miz|!(P:A->bool) (Q:A->bool) (l:(A)list).
    (!(x:A).
         (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\ (P:A->bool) (x:A)
         ==> (Q:A->bool) (x:A)) /\
    (EX:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list)
    ==> (EX:(A->bool)->(A)list->bool) (Q:A->bool) (l:(A)list) [1]
proof
  let P be A->bool;
  let Q be A->bool;
  (!(x:A).
       (MEM:A->(A)list->bool) (x:A) [] /\ (P:A->bool) (x:A)
       ==> (Q:A->bool) (x:A)) /\
  (EX:(A->bool)->(A)list->bool) (P:A->bool) []
  ==> (EX:(A->bool)->(A)list->bool) (Q:A->bool) [] [2]
    by REWRITE_TAC [MEM; EX];
  !(h:A) (t:(A)list).
      ((!(x:A).
            (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
            (P:A->bool) (x:A)
            ==> (Q:A->bool) (x:A)) /\
       (EX:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
       ==> (EX:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list))
      ==> (!(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
               (P:A->bool) (x:A)
               ==> (Q:A->bool) (x:A)) /\
          (EX:(A->bool)->(A)list->bool) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (EX:(A->bool)->(A)list->bool) (Q:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (!(x:A).
                (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
                (P:A->bool) (x:A)
                ==> (Q:A->bool) (x:A)) /\
           (EX:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
           ==> (EX:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [4];
    (!(x:A).
         ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
         (P:A->bool) (x:A)
         ==> (Q:A->bool) (x:A)) /\
    ((P:A->bool) (h:A) \/
     (EX:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list))
    ==> (Q:A->bool) (h:A) \/
        (EX:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; EX]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_MEM = Miz3_inline.prove
 (`!P (l:A list). (!x. MEM x l ==> P x) <=> ALL P l`,
  ("@binding:lists.ml:314:4:ALL_MEM:0", {miz|!(P:A->bool) (l:(A)list).
    (!(x:A).
         (MEM:A->(A)list->bool) (x:A) (l:(A)list) ==> (P:A->bool) (x:A)) =
    (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) [1]
proof
  let P be A->bool;
  (!(x:A). (MEM:A->(A)list->bool) (x:A) [] ==> (P:A->bool) (x:A)) =
  (ALL:(A->bool)->(A)list->bool) (P:A->bool) [] [2]
    by REWRITE_TAC [ALL; MEM];
  !(h:A) (t:(A)list).
      (!(x:A).
           (MEM:A->(A)list->bool) (x:A) (t:(A)list)
           ==> (P:A->bool) (x:A)) =
      (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
      ==> (!(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ==> (P:A->bool) (x:A)) =
          (ALL:(A->bool)->(A)list->bool) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (!(x:A).
                (MEM:A->(A)list->bool) (x:A) (t:(A)list)
                ==> (P:A->bool) (x:A)) =
           (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) [4];
    (!(x:A).
         (x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)
         ==> (P:A->bool) (x:A)) =
    ((P:A->bool) (h:A) /\
     (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MEM]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_REPLICATE = Miz3_inline.prove
 (`!n x:A. LENGTH(REPLICATE n x) = n`,
  ("@binding:lists.ml:319:4:LENGTH_REPLICATE:0", {miz|!(n:num) (x:A).
    (LENGTH:(A)list->num) ((REPLICATE:num->A->(A)list) (n:num) (x:A)) =
    (n:num) [1]
proof
  !(x:A).
      (LENGTH:(A)list->num) ((REPLICATE:num->A->(A)list) 0 (x:A)) = 0 [2]
    by ASM_REWRITE_TAC [LENGTH; REPLICATE];
  !(n:num).
      (!(x:A).
           (LENGTH:(A)list->num)
           ((REPLICATE:num->A->(A)list) (n:num) (x:A)) =
           (n:num))
      ==> (!(x:A).
               (LENGTH:(A)list->num)
               ((REPLICATE:num->A->(A)list) ((SUC:num->num) (n:num))
               (x:A)) =
               (SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume !(x:A).
               (LENGTH:(A)list->num)
               ((REPLICATE:num->A->(A)list) (n:num) (x:A)) =
               (n:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LENGTH; REPLICATE]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let MEM_REPLICATE = Miz3_inline.prove
 (`!n x y:A. MEM x (REPLICATE n y) <=> x = y /\ ~(n = 0)`,
  ("@binding:lists.ml:323:4:MEM_REPLICATE:0", {miz|!(n:num) (x:A) (y:A).
    (MEM:A->(A)list->bool) (x:A)
    ((REPLICATE:num->A->(A)list) (n:num) (y:A)) =
    ((x:A) = (y:A) /\ ~((n:num) = 0)) [1]
proof
  !(x:A) (y:A).
      (MEM:A->(A)list->bool) (x:A)
      ((REPLICATE:num->A->(A)list) 0 (y:A)) =
      ((x:A) = (y:A) /\ ~(0 = 0)) [2]
    by ASM_REWRITE_TAC [MEM; REPLICATE; NOT_SUC];
  !(n:num).
      (!(x:A) (y:A).
           (MEM:A->(A)list->bool) (x:A)
           ((REPLICATE:num->A->(A)list) (n:num) (y:A)) =
           ((x:A) = (y:A) /\ ~((n:num) = 0)))
      ==> (!(x:A) (y:A).
               (MEM:A->(A)list->bool) (x:A)
               ((REPLICATE:num->A->(A)list) ((SUC:num->num) (n:num))
               (y:A)) =
               ((x:A) = (y:A) /\ ~((SUC:num->num) (n:num) = 0))) [3]
  proof
    let n be num;
    assume !(x:A) (y:A).
               (MEM:A->(A)list->bool) (x:A)
               ((REPLICATE:num->A->(A)list) (n:num) (y:A)) =
               ((x:A) = (y:A) /\ ~((n:num) = 0)) [4];
    !(x:A) (y:A).
        ((x:A) = (y:A) \/ (x:A) = (y:A) /\ ~((n:num) = 0)) =
        (x:A) =
        (y:A) [5] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MEM; REPLICATE; NOT_SUC]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EX_MAP = Miz3_inline.prove
 (`!P (f:A->B) l. EX P (MAP f l) <=> EX (P o f) l`,
  ("@binding:lists.ml:328:4:EX_MAP:0", {miz|!(P:B->bool) (f:A->B) (l:(A)list).
    (EX:(B->bool)->(B)list->bool) (P:B->bool)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
    (EX:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B)) (l:(A)list) [1]
proof
  let P be B->bool;
  let f be A->B;
  (EX:(B->bool)->(B)list->bool) (P:B->bool)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
  (EX:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B)) [] [2]
    by ASM_REWRITE_TAC [MAP; EX; o_THM];
  !(h:A) (t:(A)list).
      (EX:(B->bool)->(B)list->bool) (P:B->bool)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
      (EX:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B))
      (t:(A)list)
      ==> (EX:(B->bool)->(B)list->bool) (P:B->bool)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (EX:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (EX:(B->bool)->(B)list->bool) (P:B->bool)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
           (EX:(A->bool)->(A)list->bool) ((P:B->bool) o (f:A->B))
           (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; EX; o_THM]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let EXISTS_EX = Miz3_inline.prove
 (`!(P:A->B->bool) l. (?x. EX (P x) l) <=> EX (\s. ?x. P x s) l`,
  ("@binding:lists.ml:333:4:EXISTS_EX:0", {miz|!(P:A->B->bool) (l:(B)list).
    (?(x:A).
         (EX:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
         (l:(B)list)) =
    (EX:(B->bool)->(B)list->bool)
    (\(s:B). ?(x:A). (P:A->B->bool) (x:A) (s:B))
    (l:(B)list) [1]
proof
  let P be A->B->bool;
  (?(x:A). (EX:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A)) []) =
  (EX:(B->bool)->(B)list->bool)
  (\(s:B). ?(x:A). (P:A->B->bool) (x:A) (s:B))
  [] [2] by ASM_REWRITE_TAC [EX];
  !(h:B) (t:(B)list).
      (?(x:A).
           (EX:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
           (t:(B)list)) =
      (EX:(B->bool)->(B)list->bool)
      (\(s:B). ?(x:A). (P:A->B->bool) (x:A) (s:B))
      (t:(B)list)
      ==> (?(x:A).
               (EX:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
               ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) =
          (EX:(B->bool)->(B)list->bool)
          (\(s:B). ?(x:A). (P:A->B->bool) (x:A) (s:B))
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list)) [3]
  proof
    let h be B;
    let t be (B)list;
    assume (?(x:A).
                (EX:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
                (t:(B)list)) =
           (EX:(B->bool)->(B)list->bool)
           (\(s:B). ?(x:A). (P:A->B->bool) (x:A) (s:B))
           (t:(B)list) [4];
    (?(x:A).
         (P:A->B->bool) (x:A) (h:B) \/
         (EX:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
         (t:(B)list)) =
    ((?(x:A). (P:A->B->bool) (x:A) (h:B)) \/
     (EX:(B->bool)->(B)list->bool)
     (\(s:B). ?(x:A). (P:A->B->bool) (x:A) (s:B))
     (t:(B)list)) [5] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EX]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let FORALL_ALL = Miz3_inline.prove
 (`!(P:A->B->bool) l. (!x. ALL (P x) l) <=> ALL (\s. !x. P x s) l`,
  ("@binding:lists.ml:338:4:FORALL_ALL:0", {miz|!(P:A->B->bool) (l:(B)list).
    (!(x:A).
         (ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
         (l:(B)list)) =
    (ALL:(B->bool)->(B)list->bool)
    (\(s:B). !(x:A). (P:A->B->bool) (x:A) (s:B))
    (l:(B)list) [1]
proof
  let P be A->B->bool;
  (!(x:A). (ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A)) []) =
  (ALL:(B->bool)->(B)list->bool)
  (\(s:B). !(x:A). (P:A->B->bool) (x:A) (s:B))
  [] [2] by ASM_REWRITE_TAC [ALL];
  !(h:B) (t:(B)list).
      (!(x:A).
           (ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
           (t:(B)list)) =
      (ALL:(B->bool)->(B)list->bool)
      (\(s:B). !(x:A). (P:A->B->bool) (x:A) (s:B))
      (t:(B)list)
      ==> (!(x:A).
               (ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
               ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) =
          (ALL:(B->bool)->(B)list->bool)
          (\(s:B). !(x:A). (P:A->B->bool) (x:A) (s:B))
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list)) [3]
  proof
    let h be B;
    let t be (B)list;
    assume (!(x:A).
                (ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
                (t:(B)list)) =
           (ALL:(B->bool)->(B)list->bool)
           (\(s:B). !(x:A). (P:A->B->bool) (x:A) (s:B))
           (t:(B)list) [4];
    (!(x:A).
         (P:A->B->bool) (x:A) (h:B) /\
         (ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (x:A))
         (t:(B)list)) =
    ((!(x:A). (P:A->B->bool) (x:A) (h:B)) /\
     (ALL:(B->bool)->(B)list->bool)
     (\(s:B). !(x:A). (P:A->B->bool) (x:A) (s:B))
     (t:(B)list)) [5] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MEM_APPEND = Miz3_inline.prove
 (`!(x:A) l1 l2. MEM x (APPEND l1 l2) <=> MEM x l1 \/ MEM x l2`,
  ("@binding:lists.ml:343:4:MEM_APPEND:0", {miz|!(x:A) (l1:(A)list) (l2:(A)list).
    (MEM:A->(A)list->bool) (x:A)
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list)) =
    ((MEM:A->(A)list->bool) (x:A) (l1:(A)list) \/
     (MEM:A->(A)list->bool) (x:A) (l2:(A)list)) [1]
proof
  let x be A;
  !(l2:(A)list).
      (MEM:A->(A)list->bool) (x:A)
      ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list)) =
      ((MEM:A->(A)list->bool) (x:A) [] \/
       (MEM:A->(A)list->bool) (x:A) (l2:(A)list)) [2]
    by ASM_REWRITE_TAC [MEM; APPEND; DISJ_ACI];
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           (MEM:A->(A)list->bool) (x:A)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
           (l2:(A)list)) =
           ((MEM:A->(A)list->bool) (x:A) (t:(A)list) \/
            (MEM:A->(A)list->bool) (x:A) (l2:(A)list)))
      ==> (!(l2:(A)list).
               (MEM:A->(A)list->bool) (x:A)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (l2:(A)list)) =
               ((MEM:A->(A)list->bool) (x:A)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) \/
                (MEM:A->(A)list->bool) (x:A) (l2:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               (MEM:A->(A)list->bool) (x:A)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (l2:(A)list)) =
               ((MEM:A->(A)list->bool) (x:A) (t:(A)list) \/
                (MEM:A->(A)list->bool) (x:A) (l2:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MEM; APPEND; DISJ_ACI]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MEM_MAP = Miz3_inline.prove
 (`!(f:A->B) y l. MEM y (MAP f l) <=> ?x. MEM x l /\ (y = f x)`,
  ("@binding:lists.ml:347:4:MEM_MAP:0", {miz|!(f:A->B) (y:B) (l:(A)list).
    (MEM:B->(B)list->bool) (y:B)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
    (?(x:A).
         (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
         (y:B) = (f:A->B) (x:A)) [1]
proof
  let f be A->B;
  let y be B;
  (MEM:B->(B)list->bool) (y:B)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
  (?(x:A). (MEM:A->(A)list->bool) (x:A) [] /\ (y:B) = (f:A->B) (x:A)) [2]
    by ASM_REWRITE_TAC [MEM; MAP];
  !(h:A) (t:(A)list).
      (MEM:B->(B)list->bool) (y:B)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
      (?(x:A).
           (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
           (y:B) = (f:A->B) (x:A))
      ==> (MEM:B->(B)list->bool) (y:B)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (?(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
               (y:B) = (f:A->B) (x:A)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (MEM:B->(B)list->bool) (y:B)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
           (?(x:A).
                (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
                (y:B) = (f:A->B) (x:A)) [4];
    ((y:B) = (f:A->B) (h:A) \/
     (?(x:A).
          (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
          (y:B) = (f:A->B) (x:A))) =
    (?(x:A).
         ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
         (y:B) = (f:A->B) (x:A)) [5]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MEM; MAP]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let FILTER_APPEND = Miz3_inline.prove
 (`!(P:A->bool) l1 l2.
        FILTER P (APPEND l1 l2) = APPEND (FILTER P l1) (FILTER P l2)`,
  ("@binding:lists.ml:352:4:FILTER_APPEND:0", {miz|!(P:A->bool) (l1:(A)list) (l2:(A)list).
    (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list)) =
    (APPEND:(A)list->(A)list->(A)list)
    ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (l1:(A)list))
    ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (l2:(A)list)) [1]
proof
  let P be A->bool;
  !(l2:(A)list).
      (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
      ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list)) =
      (APPEND:(A)list->(A)list->(A)list)
      ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) [])
      ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (l2:(A)list)) [2]
    by ASM_REWRITE_TAC [FILTER; APPEND];
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
           (l2:(A)list)) =
           (APPEND:(A)list->(A)list->(A)list)
           ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
           (t:(A)list))
           ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
           (l2:(A)list)))
      ==> (!(l2:(A)list).
               (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (l2:(A)list)) =
               (APPEND:(A)list->(A)list->(A)list)
               ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
               ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               (l2:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (l2:(A)list)) =
               (APPEND:(A)list->(A)list->(A)list)
               ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               (t:(A)list))
               ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               (l2:(A)list)) [4];
    !(l2:(A)list).
        (if (P:A->bool) (h:A)
         then (CONS:A->(A)list->(A)list) (h:A)
              ((APPEND:(A)list->(A)list->(A)list)
               ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               (t:(A)list))
              ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
              (l2:(A)list)))
         else (APPEND:(A)list->(A)list->(A)list)
              ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
              (t:(A)list))
              ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
              (l2:(A)list))) =
        (APPEND:(A)list->(A)list->(A)list)
        (if (P:A->bool) (h:A)
         then (CONS:A->(A)list->(A)list) (h:A)
              ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
              (t:(A)list))
         else (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
              (t:(A)list))
        ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (l2:(A)list)) [5]
    proof
      let l2 be (A)list;
      (P:A->bool) (h:A)
      ==> (CONS:A->(A)list->(A)list) (h:A)
          ((APPEND:(A)list->(A)list->(A)list)
           ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
           (t:(A)list))
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          (l2:(A)list))) =
          (APPEND:(A)list->(A)list->(A)list)
          (if (T:bool)
           then (CONS:A->(A)list->(A)list) (h:A)
                ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
                (t:(A)list))
           else (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
                (t:(A)list))
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          (l2:(A)list)) [6]
      proof
        assume (P:A->bool) (h:A) [7];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [APPEND]),4,7;
      ~(P:A->bool) (h:A)
      ==> (APPEND:(A)list->(A)list->(A)list)
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          (t:(A)list))
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          (l2:(A)list)) =
          (APPEND:(A)list->(A)list->(A)list)
          (if (F:bool)
           then (CONS:A->(A)list->(A)list) (h:A)
                ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
                (t:(A)list))
           else (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
                (t:(A)list))
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          (l2:(A)list)) [8]
      proof
        assume ~(P:A->bool) (h:A) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [APPEND]),4,9;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FILTER; APPEND]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let FILTER_MAP = Miz3_inline.prove
 (`!P (f:A->B) l. FILTER P (MAP f l) = MAP f (FILTER (P o f) l)`,
  ("@binding:lists.ml:358:4:FILTER_MAP:0", {miz|!(P:B->bool) (f:A->B) (l:(A)list).
    (FILTER:(B->bool)->(B)list->(B)list) (P:B->bool)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
    (MAP:(A->B)->(A)list->(B)list) (f:A->B)
    ((FILTER:(A->bool)->(A)list->(A)list) ((P:B->bool) o (f:A->B))
    (l:(A)list)) [1]
proof
  let P be B->bool;
  let f be A->B;
  (FILTER:(B->bool)->(B)list->(B)list) (P:B->bool)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
  (MAP:(A->B)->(A)list->(B)list) (f:A->B)
  ((FILTER:(A->bool)->(A)list->(A)list) ((P:B->bool) o (f:A->B)) []) [2]
    by ASM_REWRITE_TAC [MAP; FILTER; o_THM];
  !(h:A) (t:(A)list).
      (FILTER:(B->bool)->(B)list->(B)list) (P:B->bool)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
      (MAP:(A->B)->(A)list->(B)list) (f:A->B)
      ((FILTER:(A->bool)->(A)list->(A)list) ((P:B->bool) o (f:A->B))
      (t:(A)list))
      ==> (FILTER:(B->bool)->(B)list->(B)list) (P:B->bool)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((FILTER:(A->bool)->(A)list->(A)list)
           ((P:B->bool) o (f:A->B))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (FILTER:(B->bool)->(B)list->(B)list) (P:B->bool)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
           (MAP:(A->B)->(A)list->(B)list) (f:A->B)
           ((FILTER:(A->bool)->(A)list->(A)list)
            ((P:B->bool) o (f:A->B))
           (t:(A)list)) [4];
    (P:B->bool) ((f:A->B) (h:A))
    ==> (CONS:B->(B)list->(B)list) ((f:A->B) (h:A))
        ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
        ((FILTER:(A->bool)->(A)list->(A)list) ((P:B->bool) o (f:A->B))
        (t:(A)list))) =
        (MAP:(A->B)->(A)list->(B)list) (f:A->B)
        (if (T:bool)
         then (CONS:A->(A)list->(A)list) (h:A)
              ((FILTER:(A->bool)->(A)list->(A)list)
               ((P:B->bool) o (f:A->B))
              (t:(A)list))
         else (FILTER:(A->bool)->(A)list->(A)list)
              ((P:B->bool) o (f:A->B))
              (t:(A)list)) [5]
    proof
      assume (P:B->bool) ((f:A->B) (h:A)) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MAP]),4,6;
    ~(P:B->bool) ((f:A->B) (h:A))
    ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
        ((FILTER:(A->bool)->(A)list->(A)list) ((P:B->bool) o (f:A->B))
        (t:(A)list)) =
        (MAP:(A->B)->(A)list->(B)list) (f:A->B)
        (if (F:bool)
         then (CONS:A->(A)list->(A)list) (h:A)
              ((FILTER:(A->bool)->(A)list->(A)list)
               ((P:B->bool) o (f:A->B))
              (t:(A)list))
         else (FILTER:(A->bool)->(A)list->(A)list)
              ((P:B->bool) o (f:A->B))
              (t:(A)list)) [7]
    proof
      assume ~(P:B->bool) ((f:A->B) (h:A)) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MAP]),4,8;
    (if (P:B->bool) ((f:A->B) (h:A))
     then (CONS:B->(B)list->(B)list) ((f:A->B) (h:A))
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((FILTER:(A->bool)->(A)list->(A)list)
           ((P:B->bool) o (f:A->B))
          (t:(A)list)))
     else (MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((FILTER:(A->bool)->(A)list->(A)list)
           ((P:B->bool) o (f:A->B))
          (t:(A)list))) =
    (MAP:(A->B)->(A)list->(B)list) (f:A->B)
    (if (P:B->bool) ((f:A->B) (h:A))
     then (CONS:A->(A)list->(A)list) (h:A)
          ((FILTER:(A->bool)->(A)list->(A)list)
           ((P:B->bool) o (f:A->B))
          (t:(A)list))
     else (FILTER:(A->bool)->(A)list->(A)list) ((P:B->bool) o (f:A->B))
          (t:(A)list)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MAP; FILTER; o_THM]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MEM_FILTER = Miz3_inline.prove
 (`!P l (x:A). MEM x (FILTER P l) <=> P x /\ MEM x l`,
  ("@binding:lists.ml:364:4:MEM_FILTER:0", {miz|!(P:A->bool) (l:(A)list) (x:A).
    (MEM:A->(A)list->bool) (x:A)
    ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (l:(A)list)) =
    ((P:A->bool) (x:A) /\ (MEM:A->(A)list->bool) (x:A) (l:(A)list)) [1]
proof
  let P be A->bool;
  !(x:A).
      (MEM:A->(A)list->bool) (x:A)
      ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) []) =
      ((P:A->bool) (x:A) /\ (MEM:A->(A)list->bool) (x:A) []) [2]
    by ASM_REWRITE_TAC [MEM; FILTER];
  !(h:A) (t:(A)list).
      (!(x:A).
           (MEM:A->(A)list->bool) (x:A)
           ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
           (t:(A)list)) =
           ((P:A->bool) (x:A) /\
            (MEM:A->(A)list->bool) (x:A) (t:(A)list)))
      ==> (!(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
               ((P:A->bool) (x:A) /\
                (MEM:A->(A)list->bool) (x:A)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
               (t:(A)list)) =
               ((P:A->bool) (x:A) /\
                (MEM:A->(A)list->bool) (x:A) (t:(A)list)) [4];
    !(x:A).
        (MEM:A->(A)list->bool) (x:A)
        (if (P:A->bool) (h:A)
         then (CONS:A->(A)list->(A)list) (h:A)
              ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
              (t:(A)list))
         else (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
              (t:(A)list)) =
        ((P:A->bool) (x:A) /\
         ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list))) [5]
    proof
      let x be A;
      (P:A->bool) (h:A)
      ==> (MEM:A->(A)list->bool) (x:A)
          ((CONS:A->(A)list->(A)list) (h:A)
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          (t:(A)list))) =
          ((P:A->bool) (x:A) /\
           ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list))) [6]
      proof
        assume (P:A->bool) (h:A) [7];
        ((x:A) = (h:A) \/
         (P:A->bool) (x:A) /\ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) =
        ((P:A->bool) (x:A) /\
         ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list))) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MEM]),4,7,8;
      ~(P:A->bool) (h:A)
      ==> (MEM:A->(A)list->bool) (x:A)
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          (t:(A)list)) =
          ((P:A->bool) (x:A) /\
           ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list))) [9]
      proof
        assume ~(P:A->bool) (h:A) [10];
        ((P:A->bool) (x:A) /\ (MEM:A->(A)list->bool) (x:A) (t:(A)list)) =
        ((P:A->bool) (x:A) /\
         ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list))) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MEM]),4,10,11;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MEM; FILTER]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_FILTER = Miz3_inline.prove
 (`!P l:A list. LENGTH(FILTER P l) <= LENGTH l`,
  ("@binding:lists.ml:370:4:LENGTH_FILTER:0", {miz|!(P:A->bool) (l:(A)list).
    (LENGTH:(A)list->num)
    ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (l:(A)list)) <=
    (LENGTH:(A)list->num) (l:(A)list) [1]
proof
  let P be A->bool;
  (LENGTH:(A)list->num)
  ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) []) <=
  (LENGTH:(A)list->num) [] [2] by ASM_REWRITE_TAC [FILTER; LE_REFL];
  !(h:A) (t:(A)list).
      (LENGTH:(A)list->num)
      ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (t:(A)list)) <=
      (LENGTH:(A)list->num) (t:(A)list)
      ==> (LENGTH:(A)list->num)
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) <=
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (LENGTH:(A)list->num)
           ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
           (t:(A)list)) <=
           (LENGTH:(A)list->num) (t:(A)list) [4];
    (P:A->bool) (h:A)
    ==> (LENGTH:(A)list->num)
        ((CONS:A->(A)list->(A)list) (h:A)
        ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (t:(A)list))) <=
        (LENGTH:(A)list->num)
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [5]
    proof
      assume (P:A->bool) (h:A) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH; LE_SUC]),4,6;
    ~(P:A->bool) (h:A)
    ==> (LENGTH:(A)list->num)
        ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (t:(A)list)) <=
        (LENGTH:(A)list->num)
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [7]
    proof
      assume ~(P:A->bool) (h:A) [8];
      (LENGTH:(A)list->num)
      ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (t:(A)list)) <=
      (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_TRANS; LE]),4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LENGTH; LE_SUC]),4,8,9;
    (LENGTH:(A)list->num)
    (if (P:A->bool) (h:A)
     then (CONS:A->(A)list->(A)list) (h:A)
          ((FILTER:(A->bool)->(A)list->(A)list) (P:A->bool)
          (t:(A)list))
     else (FILTER:(A->bool)->(A)list->(A)list) (P:A->bool) (t:(A)list)) <=
    (LENGTH:(A)list->num)
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FILTER; LE_REFL]),4,10;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let EX_MEM = Miz3_inline.prove
 (`!P (l:A list). (?x. P x /\ MEM x l) <=> EX P l`,
  ("@binding:lists.ml:376:4:EX_MEM:0", {miz|!(P:A->bool) (l:(A)list).
    (?(x:A).
         (P:A->bool) (x:A) /\ (MEM:A->(A)list->bool) (x:A) (l:(A)list)) =
    (EX:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) [1]
proof
  let P be A->bool;
  (?(x:A). (P:A->bool) (x:A) /\ (MEM:A->(A)list->bool) (x:A) []) =
  (EX:(A->bool)->(A)list->bool) (P:A->bool) [] [2]
    by ASM_REWRITE_TAC [EX; MEM];
  !(h:A) (t:(A)list).
      (?(x:A).
           (P:A->bool) (x:A) /\
           (MEM:A->(A)list->bool) (x:A) (t:(A)list)) =
      (EX:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
      ==> (?(x:A).
               (P:A->bool) (x:A) /\
               (MEM:A->(A)list->bool) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (EX:(A->bool)->(A)list->bool) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (?(x:A).
                (P:A->bool) (x:A) /\
                (MEM:A->(A)list->bool) (x:A) (t:(A)list)) =
           (EX:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) [4];
    (?(x:A).
         (P:A->bool) (x:A) /\
         ((x:A) = (h:A) \/ (MEM:A->(A)list->bool) (x:A) (t:(A)list))) =
    ((P:A->bool) (h:A) \/
     (EX:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EX; MEM]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MAP_FST_ZIP = Miz3_inline.prove
 (`!(l1:A list) (l2:B list).
    LENGTH l1 = LENGTH l2 ==> MAP FST (ZIP l1 l2) = l1`,
  ("@binding:lists.ml:381:4:MAP_FST_ZIP:0", {miz|!(l1:(A)list) (l2:(B)list).
    (LENGTH:(A)list->num) (l1:(A)list) =
    (LENGTH:(B)list->num) (l2:(B)list)
    ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
        ((ZIP:(A)list->(B)list->(A#B)list) (l1:(A)list) (l2:(B)list)) =
        (l1:(A)list) [1]
proof
  (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) []
  ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
      ((ZIP:(A)list->(B)list->(A#B)list) [] []) =
      [] [2] by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC];
  !(h:B) (t:(B)list).
      ((LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (t:(B)list)
       ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
           ((ZIP:(A)list->(B)list->(A#B)list) [] (t:(B)list)) =
           [])
      ==> (LENGTH:(A)list->num) [] =
          (LENGTH:(B)list->num)
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))
      ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
          ((ZIP:(A)list->(B)list->(A#B)list) []
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) =
          [] [3]
  proof
    let h be B;
    let t be (B)list;
    assume (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (t:(B)list)
           ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
               ((ZIP:(A)list->(B)list->(A#B)list) [] (t:(B)list)) =
               [] [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC]),4;
  !(l2:(B)list).
      (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (l2:(B)list)
      ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
          ((ZIP:(A)list->(B)list->(A#B)list) [] (l2:(B)list)) =
          [] [5] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:A) (t:(A)list).
      (!(l2:(B)list).
           (LENGTH:(A)list->num) (t:(A)list) =
           (LENGTH:(B)list->num) (l2:(B)list)
           ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
               ((ZIP:(A)list->(B)list->(A#B)list) (t:(A)list)
               (l2:(B)list)) =
               (t:(A)list))
      ==> (!(l2:(B)list).
               (LENGTH:(A)list->num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
               (LENGTH:(B)list->num) (l2:(B)list)
               ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
                   ((ZIP:(A)list->(B)list->(A#B)list)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   (l2:(B)list)) =
                   (CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [6]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(B)list).
               (LENGTH:(A)list->num) (t:(A)list) =
               (LENGTH:(B)list->num) (l2:(B)list)
               ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
                   ((ZIP:(A)list->(B)list->(A#B)list) (t:(A)list)
                   (l2:(B)list)) =
                   (t:(A)list) [7];
    (LENGTH:(A)list->num)
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
    (LENGTH:(B)list->num) []
    ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
        ((ZIP:(A)list->(B)list->(A#B)list)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        []) =
        (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC]),7;
    !(h':B) (t':(B)list).
        ((LENGTH:(A)list->num)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
         (LENGTH:(B)list->num) (t':(B)list)
         ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
             ((ZIP:(A)list->(B)list->(A#B)list)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             (t':(B)list)) =
             (CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        ==> (LENGTH:(A)list->num)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (LENGTH:(B)list->num)
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))
        ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
            ((ZIP:(A)list->(B)list->(A#B)list)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
            (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [9]
    proof
      let h' be B;
      let t' be (B)list;
      assume (LENGTH:(A)list->num)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
             (LENGTH:(B)list->num) (t':(B)list)
             ==> (MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
                 ((ZIP:(A)list->(B)list->(A#B)list)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 (t':(B)list)) =
                 (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC]),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let MAP_SND_ZIP = Miz3_inline.prove
 (`!(l1:A list) (l2:B list).
    LENGTH l1 = LENGTH l2 ==> MAP SND (ZIP l1 l2) = l2`,
  ("@binding:lists.ml:387:4:MAP_SND_ZIP:0", {miz|!(l1:(A)list) (l2:(B)list).
    (LENGTH:(A)list->num) (l1:(A)list) =
    (LENGTH:(B)list->num) (l2:(B)list)
    ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
        ((ZIP:(A)list->(B)list->(A#B)list) (l1:(A)list) (l2:(B)list)) =
        (l2:(B)list) [1]
proof
  (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) []
  ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
      ((ZIP:(A)list->(B)list->(A#B)list) [] []) =
      [] [2] by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC];
  !(h:B) (t:(B)list).
      ((LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (t:(B)list)
       ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
           ((ZIP:(A)list->(B)list->(A#B)list) [] (t:(B)list)) =
           (t:(B)list))
      ==> (LENGTH:(A)list->num) [] =
          (LENGTH:(B)list->num)
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))
      ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
          ((ZIP:(A)list->(B)list->(A#B)list) []
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) =
          (CONS:B->(B)list->(B)list) (h:B) (t:(B)list) [3]
  proof
    let h be B;
    let t be (B)list;
    assume (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (t:(B)list)
           ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
               ((ZIP:(A)list->(B)list->(A#B)list) [] (t:(B)list)) =
               (t:(B)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC]),4;
  !(l2:(B)list).
      (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (l2:(B)list)
      ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
          ((ZIP:(A)list->(B)list->(A#B)list) [] (l2:(B)list)) =
          (l2:(B)list) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:A) (t:(A)list).
      (!(l2:(B)list).
           (LENGTH:(A)list->num) (t:(A)list) =
           (LENGTH:(B)list->num) (l2:(B)list)
           ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
               ((ZIP:(A)list->(B)list->(A#B)list) (t:(A)list)
               (l2:(B)list)) =
               (l2:(B)list))
      ==> (!(l2:(B)list).
               (LENGTH:(A)list->num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
               (LENGTH:(B)list->num) (l2:(B)list)
               ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
                   ((ZIP:(A)list->(B)list->(A#B)list)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   (l2:(B)list)) =
                   (l2:(B)list)) [6]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(B)list).
               (LENGTH:(A)list->num) (t:(A)list) =
               (LENGTH:(B)list->num) (l2:(B)list)
               ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
                   ((ZIP:(A)list->(B)list->(A#B)list) (t:(A)list)
                   (l2:(B)list)) =
                   (l2:(B)list) [7];
    (LENGTH:(A)list->num)
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
    (LENGTH:(B)list->num) []
    ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
        ((ZIP:(A)list->(B)list->(A#B)list)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        []) =
        [] [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC]),7;
    !(h':B) (t':(B)list).
        ((LENGTH:(A)list->num)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
         (LENGTH:(B)list->num) (t':(B)list)
         ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
             ((ZIP:(A)list->(B)list->(A#B)list)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             (t':(B)list)) =
             (t':(B)list))
        ==> (LENGTH:(A)list->num)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (LENGTH:(B)list->num)
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))
        ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
            ((ZIP:(A)list->(B)list->(A#B)list)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
            (CONS:B->(B)list->(B)list) (h':B) (t':(B)list) [9]
    proof
      let h' be B;
      let t' be (B)list;
      assume (LENGTH:(A)list->num)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
             (LENGTH:(B)list->num) (t':(B)list)
             ==> (MAP:(A#B->B)->(A#B)list->(B)list) (SND:A#B->B)
                 ((ZIP:(A)list->(B)list->(A#B)list)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 (t':(B)list)) =
                 (t':(B)list) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC]),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let LENGTH_ZIP = Miz3_inline.prove
 (`!(l1:A list) (l2:B list).
    LENGTH l1 = LENGTH l2 ==> LENGTH(ZIP l1 l2) = LENGTH l2`,
  ("@binding:lists.ml:393:4:LENGTH_ZIP:0", {miz|!(l1:(A)list) (l2:(B)list).
    (LENGTH:(A)list->num) (l1:(A)list) =
    (LENGTH:(B)list->num) (l2:(B)list)
    ==> (LENGTH:(A#B)list->num)
        ((ZIP:(A)list->(B)list->(A#B)list) (l1:(A)list) (l2:(B)list)) =
        (LENGTH:(B)list->num) (l2:(B)list) [1]
proof
  (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) []
  ==> (LENGTH:(A#B)list->num) ((ZIP:(A)list->(B)list->(A#B)list) [] []) =
      (LENGTH:(B)list->num) [] [2]
    by ASM_SIMP_TAC [LENGTH; NOT_SUC; ZIP; SUC_INJ];
  !(h:B) (t:(B)list).
      ((LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (t:(B)list)
       ==> (LENGTH:(A#B)list->num)
           ((ZIP:(A)list->(B)list->(A#B)list) [] (t:(B)list)) =
           (LENGTH:(B)list->num) (t:(B)list))
      ==> (LENGTH:(A)list->num) [] =
          (LENGTH:(B)list->num)
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))
      ==> (LENGTH:(A#B)list->num)
          ((ZIP:(A)list->(B)list->(A#B)list) []
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) =
          (LENGTH:(B)list->num)
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list)) [3]
  proof
    let h be B;
    let t be (B)list;
    assume (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (t:(B)list)
           ==> (LENGTH:(A#B)list->num)
               ((ZIP:(A)list->(B)list->(A#B)list) [] (t:(B)list)) =
               (LENGTH:(B)list->num) (t:(B)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; NOT_SUC; ZIP; SUC_INJ]),4;
  !(h:A) (t:(A)list).
      (!(l2:(B)list).
           (LENGTH:(A)list->num) (t:(A)list) =
           (LENGTH:(B)list->num) (l2:(B)list)
           ==> (LENGTH:(A#B)list->num)
               ((ZIP:(A)list->(B)list->(A#B)list) (t:(A)list)
               (l2:(B)list)) =
               (LENGTH:(B)list->num) (l2:(B)list))
      ==> (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (LENGTH:(B)list->num) []
      ==> (LENGTH:(A#B)list->num)
          ((ZIP:(A)list->(B)list->(A#B)list)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
          []) =
          (LENGTH:(B)list->num) [] [5]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(B)list).
               (LENGTH:(A)list->num) (t:(A)list) =
               (LENGTH:(B)list->num) (l2:(B)list)
               ==> (LENGTH:(A#B)list->num)
                   ((ZIP:(A)list->(B)list->(A#B)list) (t:(A)list)
                   (l2:(B)list)) =
                   (LENGTH:(B)list->num) (l2:(B)list) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; NOT_SUC; ZIP; SUC_INJ]),6;
  !(h:A) (t:(A)list) (h':B) (t':(B)list).
      ((LENGTH:(A)list->num)
       ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
       (LENGTH:(B)list->num) (t':(B)list)
       ==> (LENGTH:(A#B)list->num)
           ((ZIP:(A)list->(B)list->(A#B)list)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
           (t':(B)list)) =
           (LENGTH:(B)list->num) (t':(B)list))
      ==> (!(l2:(B)list).
               (LENGTH:(A)list->num) (t:(A)list) =
               (LENGTH:(B)list->num) (l2:(B)list)
               ==> (LENGTH:(A#B)list->num)
                   ((ZIP:(A)list->(B)list->(A#B)list) (t:(A)list)
                   (l2:(B)list)) =
                   (LENGTH:(B)list->num) (l2:(B)list))
      ==> (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (LENGTH:(B)list->num)
          ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))
      ==> (LENGTH:(A#B)list->num)
          ((ZIP:(A)list->(B)list->(A#B)list)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
          ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
          (LENGTH:(B)list->num)
          ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list)) [7]
  proof
    let h be A;
    let t be (A)list;
    let h' be B;
    let t' be (B)list;
    assume (LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
           (LENGTH:(B)list->num) (t':(B)list)
           ==> (LENGTH:(A#B)list->num)
               ((ZIP:(A)list->(B)list->(A#B)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (t':(B)list)) =
               (LENGTH:(B)list->num) (t':(B)list) [8];
    assume !(l2:(B)list).
               (LENGTH:(A)list->num) (t:(A)list) =
               (LENGTH:(B)list->num) (l2:(B)list)
               ==> (LENGTH:(A#B)list->num)
                   ((ZIP:(A)list->(B)list->(A#B)list) (t:(A)list)
                   (l2:(B)list)) =
                   (LENGTH:(B)list->num) (l2:(B)list) [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LENGTH; NOT_SUC; ZIP; SUC_INJ]),9,8;
qed
  by MIZ3_HOL_BRANCHES [] 4 (REPEAT (orelse_ LIST_INDUCT_TAC GEN_TAC)),2,3,5,7;
|miz}));;

let MEM_ASSOC = Miz3_inline.prove
 (`!(l:(A#B)list) x. MEM (x,ASSOC x l) l <=> MEM x (MAP FST l)`,
  ("@binding:lists.ml:399:4:MEM_ASSOC:0", {miz|!(l:(A#B)list) (x:A).
    (MEM:A#B->(A#B)list->bool)
    ((x:A),(ASSOC:A->(A#B)list->B) (x:A) (l:(A#B)list))
    (l:(A#B)list) =
    (MEM:A->(A)list->bool) (x:A)
    ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A) (l:(A#B)list)) [1]
proof
  !(x:A).
      (MEM:A#B->(A#B)list->bool)
      ((x:A),(ASSOC:A->(A#B)list->B) (x:A) [])
      [] =
      (MEM:A->(A)list->bool) (x:A)
      ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A) []) [2]
    by ASM_REWRITE_TAC [MEM; MAP; ASSOC];
  !(h:A#B) (t:(A#B)list).
      (!(x:A).
           (MEM:A#B->(A#B)list->bool)
           ((x:A),(ASSOC:A->(A#B)list->B) (x:A) (t:(A#B)list))
           (t:(A#B)list) =
           (MEM:A->(A)list->bool) (x:A)
           ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
           (t:(A#B)list)))
      ==> (!(x:A).
               (MEM:A#B->(A#B)list->bool)
               ((x:A),
                (ASSOC:A->(A#B)list->B) (x:A)
                ((CONS:A#B->(A#B)list->(A#B)list) (h:A#B)
                (t:(A#B)list)))
               ((CONS:A#B->(A#B)list->(A#B)list) (h:A#B) (t:(A#B)list)) =
               (MEM:A->(A)list->bool) (x:A)
               ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
               ((CONS:A#B->(A#B)list->(A#B)list) (h:A#B) (t:(A#B)list)))) [3]
  proof
    let h be A#B;
    let t be (A#B)list;
    assume !(x:A).
               (MEM:A#B->(A#B)list->bool)
               ((x:A),(ASSOC:A->(A#B)list->B) (x:A) (t:(A#B)list))
               (t:(A#B)list) =
               (MEM:A->(A)list->bool) (x:A)
               ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
               (t:(A#B)list)) [4];
    !(x:A).
        ((x:A),
         (if (FST:A#B->A) (h:A#B) = (x:A)
          then (SND:A#B->B) (h:A#B)
          else (ASSOC:A->(A#B)list->B) (x:A) (t:(A#B)list)) =
         (h:A#B) \/
         (MEM:A#B->(A#B)list->bool)
         ((x:A),
          (if (FST:A#B->A) (h:A#B) = (x:A)
           then (SND:A#B->B) (h:A#B)
           else (ASSOC:A->(A#B)list->B) (x:A) (t:(A#B)list)))
         (t:(A#B)list)) =
        ((x:A) = (FST:A#B->A) (h:A#B) \/
         (MEM:A->(A)list->bool) (x:A)
         ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
         (t:(A#B)list))) [5]
    proof
      let x be A;
      (FST:A#B->A) (h:A#B) = (x:A)
      ==> ((x:A),(SND:A#B->B) (h:A#B) = (h:A#B) \/
           (MEM:A#B->(A#B)list->bool) ((x:A),(SND:A#B->B) (h:A#B))
           (t:(A#B)list)) =
          ((x:A) = (FST:A#B->A) (h:A#B) \/
           (MEM:A->(A)list->bool) (x:A)
           ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
           (t:(A#B)list))) [6]
      proof
        assume (FST:A#B->A) (h:A#B) = (x:A) [7];
        (x:A),(SND:A#B->B) (h:A#B) = (h:A#B) \/
        (MEM:A#B->(A#B)list->bool) ((x:A),(SND:A#B->B) (h:A#B))
        (t:(A#B)list) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PAIR; FST]),4,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,7,8;
      ~((FST:A#B->A) (h:A#B) = (x:A))
      ==> ((x:A),(ASSOC:A->(A#B)list->B) (x:A) (t:(A#B)list) = (h:A#B) \/
           (MEM:A#B->(A#B)list->bool)
           ((x:A),(ASSOC:A->(A#B)list->B) (x:A) (t:(A#B)list))
           (t:(A#B)list)) =
          ((x:A) = (FST:A#B->A) (h:A#B) \/
           (MEM:A->(A)list->bool) (x:A)
           ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
           (t:(A#B)list))) [9]
      proof
        assume ~((FST:A#B->A) (h:A#B) = (x:A)) [10];
        ((x:A),(ASSOC:A->(A#B)list->B) (x:A) (t:(A#B)list) = (h:A#B) \/
         (MEM:A->(A)list->bool) (x:A)
         ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A)
         (t:(A#B)list))) =
        (MEM:A->(A)list->bool) (x:A)
        ((MAP:(A#B->A)->(A#B)list->(A)list) (FST:A#B->A) (t:(A#B)list)) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PAIR; FST]),4,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,10,11;
    qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,6,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MEM; MAP; ASSOC]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_APPEND = Miz3_inline.prove
 (`!P l1 l2:A list. ALL P (APPEND l1 l2) <=> ALL P l1 /\ ALL P l2`,
  ("@binding:lists.ml:405:4:ALL_APPEND:0", {miz|!(P:A->bool) (l1:(A)list) (l2:(A)list).
    (ALL:(A->bool)->(A)list->bool) (P:A->bool)
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list)) =
    ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (l1:(A)list) /\
     (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l2:(A)list)) [1]
proof
  let P be A->bool;
  !(l2:(A)list).
      (ALL:(A->bool)->(A)list->bool) (P:A->bool)
      ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list)) =
      ((ALL:(A->bool)->(A)list->bool) (P:A->bool) [] /\
       (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l2:(A)list)) [2]
    by ASM_REWRITE_TAC [ALL; APPEND; GSYM CONJ_ASSOC];
  !(h:A) (t:(A)list).
      (!(l2:(A)list).
           (ALL:(A->bool)->(A)list->bool) (P:A->bool)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
           (l2:(A)list)) =
           ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) /\
            (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l2:(A)list)))
      ==> (!(l2:(A)list).
               (ALL:(A->bool)->(A)list->bool) (P:A->bool)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (l2:(A)list)) =
               ((ALL:(A->bool)->(A)list->bool) (P:A->bool)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
                (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l2:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list).
               (ALL:(A->bool)->(A)list->bool) (P:A->bool)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (l2:(A)list)) =
               ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list) /\
                (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l2:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL; APPEND; GSYM CONJ_ASSOC]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MEM_EL = Miz3_inline.prove
 (`!(l:A list) n. n < LENGTH l ==> MEM (EL n l) l`,
  ("@binding:lists.ml:410:4:MEM_EL:0", {miz|!(l:(A)list) (n:num).
    (n:num) < (LENGTH:(A)list->num) (l:(A)list)
    ==> (MEM:A->(A)list->bool)
        ((EL:num->(A)list->A) (n:num) (l:(A)list))
        (l:(A)list) [1]
proof
  !(n:num).
      (n:num) < (LENGTH:(A)list->num) []
      ==> (MEM:A->(A)list->bool) ((EL:num->(A)list->A) (n:num) []) [] [2]
    by REWRITE_TAC [MEM; CONJUNCT1 LT; LENGTH];
  !(h:A) (t:(A)list).
      (!(n:num).
           (n:num) < (LENGTH:(A)list->num) (t:(A)list)
           ==> (MEM:A->(A)list->bool)
               ((EL:num->(A)list->A) (n:num) (t:(A)list))
               (t:(A)list))
      ==> (!(n:num).
               (n:num) <
               (LENGTH:(A)list->num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ==> (MEM:A->(A)list->bool)
                   ((EL:num->(A)list->A) (n:num)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(n:num).
               (n:num) < (LENGTH:(A)list->num) (t:(A)list)
               ==> (MEM:A->(A)list->bool)
                   ((EL:num->(A)list->A) (n:num) (t:(A)list))
                   (t:(A)list) [4];
    0 < (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))
    ==> (EL:num->(A)list->A) 0
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
        (h:A) \/
        (MEM:A->(A)list->bool)
        ((EL:num->(A)list->A) 0
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
        (t:(A)list) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [EL; HD; LT_SUC; TL]),4;
    !(n:num).
        ((n:num) < (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))
         ==> (EL:num->(A)list->A) (n:num)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
             (h:A) \/
             (MEM:A->(A)list->bool)
             ((EL:num->(A)list->A) (n:num)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
             (t:(A)list))
        ==> (SUC:num->num) (n:num) <
            (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))
        ==> (EL:num->(A)list->A) ((SUC:num->num) (n:num))
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (h:A) \/
            (MEM:A->(A)list->bool)
            ((EL:num->(A)list->A) ((SUC:num->num) (n:num))
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
            (t:(A)list) [6]
    proof
      let n be num;
      assume (n:num) <
             (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))
             ==> (EL:num->(A)list->A) (n:num)
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
                 (h:A) \/
                 (MEM:A->(A)list->bool)
                 ((EL:num->(A)list->A) (n:num)
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                 (t:(A)list) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [EL; HD; LT_SUC; TL]),4,7;
    !(n:num).
        (n:num) < (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))
        ==> (EL:num->(A)list->A) (n:num)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (h:A) \/
            (MEM:A->(A)list->bool)
            ((EL:num->(A)list->A) (n:num)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
            (t:(A)list) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; CONJUNCT1 LT; LENGTH]),4,8;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MEM_EXISTS_EL = Miz3_inline.prove
 (`!(l:A list) x. MEM x l <=> ?i. i < LENGTH l /\ x = EL i l`,
  ("@binding:lists.ml:415:4:MEM_EXISTS_EL:0", {miz|!(l:(A)list) (x:A).
    (MEM:A->(A)list->bool) (x:A) (l:(A)list) =
    (?(i:num).
         (i:num) < (LENGTH:(A)list->num) (l:(A)list) /\
         (x:A) = (EL:num->(A)list->A) (i:num) (l:(A)list)) [1]
proof
  !(x:A).
      (MEM:A->(A)list->bool) (x:A) [] =
      (?(i:num).
           (i:num) < (LENGTH:(A)list->num) [] /\
           (x:A) = (EL:num->(A)list->A) (i:num) []) [2]
    by ASM_REWRITE_TAC [LENGTH; EL; MEM; CONJUNCT1 LT];
  !(h:A) (t:(A)list).
      (!(x:A).
           (MEM:A->(A)list->bool) (x:A) (t:(A)list) =
           (?(i:num).
                (i:num) < (LENGTH:(A)list->num) (t:(A)list) /\
                (x:A) = (EL:num->(A)list->A) (i:num) (t:(A)list)))
      ==> (!(x:A).
               (MEM:A->(A)list->bool) (x:A)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
               (?(i:num).
                    (i:num) <
                    (LENGTH:(A)list->num)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
                    (x:A) =
                    (EL:num->(A)list->A) (i:num)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(x:A).
               (MEM:A->(A)list->bool) (x:A) (t:(A)list) =
               (?(i:num).
                    (i:num) < (LENGTH:(A)list->num) (t:(A)list) /\
                    (x:A) = (EL:num->(A)list->A) (i:num) (t:(A)list)) [4];
    !(x:A).
        ((x:A) = (h:A) \/
         (?(i:num).
              (i:num) < (LENGTH:(A)list->num) (t:(A)list) /\
              (x:A) = (EL:num->(A)list->A) (i:num) (t:(A)list))) =
        (?(i:num).
             (i:num) <
             (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) /\
             (x:A) =
             (EL:num->(A)list->A) (i:num)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [5]
    proof
      let x be A;
      ((x:A) = (h:A) \/
       (?(i:num).
            (i:num) < (LENGTH:(A)list->num) (t:(A)list) /\
            (x:A) = (EL:num->(A)list->A) (i:num) (t:(A)list))) =
      (0 < (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) /\
       (x:A) =
       (EL:num->(A)list->A) 0
       ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) \/
       (?(i:num).
            (SUC:num->num) (i:num) <
            (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) /\
            (x:A) =
            (EL:num->(A)list->A) ((SUC:num->num) (i:num))
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [6]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT_SUC; LT_0; EL; HD; TL]),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV
  [MESON [num_CASES] (parse_term "(?i. P i) <=> P 0 \\/ (?i. P(SUC i))")]),4,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LENGTH; EL; MEM; CONJUNCT1 LT]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_EL = Miz3_inline.prove
 (`!P (l:A list). (!i. i < LENGTH l ==> P (EL i l)) <=> ALL P l`,
  ("@binding:lists.ml:422:4:ALL_EL:0", {miz|!(P:A->bool) (l:(A)list).
    (!(i:num).
         (i:num) < (LENGTH:(A)list->num) (l:(A)list)
         ==> (P:A->bool) ((EL:num->(A)list->A) (i:num) (l:(A)list))) =
    (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) [1]
proof
  !(P:A->bool) (l:(A)list).
      (!(i:num).
           (i:num) < (LENGTH:(A)list->num) (l:(A)list)
           ==> (P:A->bool) ((EL:num->(A)list->A) (i:num) (l:(A)list))) =
      (!(x:A).
           (?(i:num).
                (i:num) < (LENGTH:(A)list->num) (l:(A)list) /\
                (x:A) = (EL:num->(A)list->A) (i:num) (l:(A)list))
           ==> (P:A->bool) (x:A)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ALL_MEM; MEM_EXISTS_EL]),2;
|miz}));;

let ALL2_MAP2 = Miz3_inline.prove
 (`!(f:A->B) (g:C->D) l m.
        ALL2 P (MAP f l) (MAP g m) = ALL2 (\x y. P (f x) (g y)) l m`,
  ("@binding:lists.ml:426:4:ALL2_MAP2:0", {miz|parameter P be B->D->bool;
!(f:A->B) (g:C->D) (l:(A)list) (m:(C)list).
    (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list))
    ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (m:(C)list)) =
    (ALL2:(A->C->bool)->(A)list->(C)list->bool)
    (\(x:A) (y:C). (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
    (l:(A)list)
    (m:(C)list) [1]
proof
  let f be A->B;
  let g be C->D;
  (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [])
  ((MAP:(C->D)->(C)list->(D)list) (g:C->D) []) =
  (ALL2:(A->C->bool)->(A)list->(C)list->bool)
  (\(x:A) (y:C). (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
  []
  [] [2] by ASM_REWRITE_TAC [ALL2; MAP];
  !(h:C) (t:(C)list).
      (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [])
      ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (t:(C)list)) =
      (ALL2:(A->C->bool)->(A)list->(C)list->bool)
      (\(x:A) (y:C). (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
      []
      (t:(C)list)
      ==> (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [])
          ((MAP:(C->D)->(C)list->(D)list) (g:C->D)
          ((CONS:C->(C)list->(C)list) (h:C) (t:(C)list))) =
          (ALL2:(A->C->bool)->(A)list->(C)list->bool)
          (\(x:A) (y:C).
               (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
          []
          ((CONS:C->(C)list->(C)list) (h:C) (t:(C)list)) [3]
  proof
    let h be C;
    let t be (C)list;
    assume (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [])
           ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (t:(C)list)) =
           (ALL2:(A->C->bool)->(A)list->(C)list->bool)
           (\(x:A) (y:C).
                (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
           []
           (t:(C)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2; MAP]),4;
  !(m:(C)list).
      (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [])
      ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (m:(C)list)) =
      (ALL2:(A->C->bool)->(A)list->(C)list->bool)
      (\(x:A) (y:C). (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
      []
      (m:(C)list) [5] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:A) (t:(A)list).
      (!(m:(C)list).
           (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list))
           ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (m:(C)list)) =
           (ALL2:(A->C->bool)->(A)list->(C)list->bool)
           (\(x:A) (y:C).
                (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
           (t:(A)list)
           (m:(C)list))
      ==> (!(m:(C)list).
               (ALL2:(B->D->bool)->(B)list->(D)list->bool)
               (P:B->D->bool)
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
               ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (m:(C)list)) =
               (ALL2:(A->C->bool)->(A)list->(C)list->bool)
               (\(x:A) (y:C).
                    (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(C)list)) [6]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(C)list).
               (ALL2:(B->D->bool)->(B)list->(D)list->bool)
               (P:B->D->bool)
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list))
               ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (m:(C)list)) =
               (ALL2:(A->C->bool)->(A)list->(C)list->bool)
               (\(x:A) (y:C).
                    (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
               (t:(A)list)
               (m:(C)list) [7];
    (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
    ((MAP:(C->D)->(C)list->(D)list) (g:C->D) []) =
    (ALL2:(A->C->bool)->(A)list->(C)list->bool)
    (\(x:A) (y:C). (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
    [] [8] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2; MAP]),7;
    !(h':C) (t':(C)list).
        (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
        ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
        ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (t':(C)list)) =
        (ALL2:(A->C->bool)->(A)list->(C)list->bool)
        (\(x:A) (y:C).
             (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        (t':(C)list)
        ==> (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
            ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
            ((MAP:(C->D)->(C)list->(D)list) (g:C->D)
            ((CONS:C->(C)list->(C)list) (h':C) (t':(C)list))) =
            (ALL2:(A->C->bool)->(A)list->(C)list->bool)
            (\(x:A) (y:C).
                 (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            ((CONS:C->(C)list->(C)list) (h':C) (t':(C)list)) [9]
    proof
      let h' be C;
      let t' be (C)list;
      assume (ALL2:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
             ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
             ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (t':(C)list)) =
             (ALL2:(A->C->bool)->(A)list->(C)list->bool)
             (\(x:A) (y:C).
                  (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             (t':(C)list) [10];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ALL2; MAP]),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let AND_ALL2 = Miz3_inline.prove
 (`!(P:A->B->bool) Q l m.
        ALL2 P l m /\ ALL2 Q l m <=> ALL2 (\x y. P x y /\ Q x y) l m`,
  ("@binding:lists.ml:432:4:AND_ALL2:0", {miz|!(P:A->B->bool) (Q:A->B->bool) (l:(A)list) (m:(B)list).
    ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
     (l:(A)list)
     (m:(B)list) /\
     (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
     (l:(A)list)
     (m:(B)list)) =
    (ALL2:(A->B->bool)->(A)list->(B)list->bool)
    (\(x:A) (y:B).
         (P:A->B->bool) (x:A) (y:B) /\ (Q:A->B->bool) (x:A) (y:B))
    (l:(A)list)
    (m:(B)list) [1]
proof
  let P be A->B->bool;
  let Q be A->B->bool;
  (ALL2:(A->B->bool)->(A)list->(B)list->bool)
  (\(x:A) (y:B).
       (P:A->B->bool) (x:A) (y:B) /\ (Q:A->B->bool) (x:A) (y:B))
  []
  [] =
  ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool) [] [] /\
   (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool) [] []) [2]
    by ASM_REWRITE_TAC [ALL2];
  !(h:B) (t:(B)list).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool)
      (\(x:A) (y:B).
           (P:A->B->bool) (x:A) (y:B) /\ (Q:A->B->bool) (x:A) (y:B))
      []
      (t:(B)list) =
      ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool) []
       (t:(B)list) /\
       (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool) []
       (t:(B)list))
      ==> (ALL2:(A->B->bool)->(A)list->(B)list->bool)
          (\(x:A) (y:B).
               (P:A->B->bool) (x:A) (y:B) /\ (Q:A->B->bool) (x:A) (y:B))
          []
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list)) =
          ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
           []
           ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list)) /\
           (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
           []
           ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) [3]
  proof
    let h be B;
    let t be (B)list;
    assume (ALL2:(A->B->bool)->(A)list->(B)list->bool)
           (\(x:A) (y:B).
                (P:A->B->bool) (x:A) (y:B) /\
                (Q:A->B->bool) (x:A) (y:B))
           []
           (t:(B)list) =
           ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
            []
            (t:(B)list) /\
            (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
            []
            (t:(B)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2]),4;
  !(m:(B)list).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool)
      (\(x:A) (y:B).
           (P:A->B->bool) (x:A) (y:B) /\ (Q:A->B->bool) (x:A) (y:B))
      []
      (m:(B)list) =
      ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool) []
       (m:(B)list) /\
       (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool) []
       (m:(B)list)) [5] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:A) (t:(A)list).
      (!(m:(B)list).
           (ALL2:(A->B->bool)->(A)list->(B)list->bool)
           (\(x:A) (y:B).
                (P:A->B->bool) (x:A) (y:B) /\
                (Q:A->B->bool) (x:A) (y:B))
           (t:(A)list)
           (m:(B)list) =
           ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
            (t:(A)list)
            (m:(B)list) /\
            (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
            (t:(A)list)
            (m:(B)list)))
      ==> (!(m:(B)list).
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (\(x:A) (y:B).
                    (P:A->B->bool) (x:A) (y:B) /\
                    (Q:A->B->bool) (x:A) (y:B))
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(B)list) =
               ((ALL2:(A->B->bool)->(A)list->(B)list->bool)
                (P:A->B->bool)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                (m:(B)list) /\
                (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                (Q:A->B->bool)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                (m:(B)list))) [6]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(B)list).
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (\(x:A) (y:B).
                    (P:A->B->bool) (x:A) (y:B) /\
                    (Q:A->B->bool) (x:A) (y:B))
               (t:(A)list)
               (m:(B)list) =
               ((ALL2:(A->B->bool)->(A)list->(B)list->bool)
                (P:A->B->bool)
                (t:(A)list)
                (m:(B)list) /\
                (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                (Q:A->B->bool)
                (t:(A)list)
                (m:(B)list)) [7];
    (ALL2:(A->B->bool)->(A)list->(B)list->bool)
    (\(x:A) (y:B).
         (P:A->B->bool) (x:A) (y:B) /\ (Q:A->B->bool) (x:A) (y:B))
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
    [] =
    ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
     [] /\
     (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
     []) [8] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2]),7;
    !(h':B) (t':(B)list).
        (ALL2:(A->B->bool)->(A)list->(B)list->bool)
        (\(x:A) (y:B).
             (P:A->B->bool) (x:A) (y:B) /\ (Q:A->B->bool) (x:A) (y:B))
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        (t':(B)list) =
        ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
         (t':(B)list) /\
         (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
         (t':(B)list))
        ==> (ALL2:(A->B->bool)->(A)list->(B)list->bool)
            (\(x:A) (y:B).
                 (P:A->B->bool) (x:A) (y:B) /\
                 (Q:A->B->bool) (x:A) (y:B))
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list)) =
            ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list)) /\
             (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) [9]
    proof
      let h' be B;
      let t' be (B)list;
      assume (ALL2:(A->B->bool)->(A)list->(B)list->bool)
             (\(x:A) (y:B).
                  (P:A->B->bool) (x:A) (y:B) /\
                  (Q:A->B->bool) (x:A) (y:B))
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             (t':(B)list) =
             ((ALL2:(A->B->bool)->(A)list->(B)list->bool)
              (P:A->B->bool)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
              (t':(B)list) /\
              (ALL2:(A->B->bool)->(A)list->(B)list->bool)
              (Q:A->B->bool)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
              (t':(B)list)) [10];
      (((P:A->B->bool) (h:A) (h':B) /\ (Q:A->B->bool) (h:A) (h':B)) /\
       (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
       (t:(A)list)
       (t':(B)list) /\
       (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
       (t:(A)list)
       (t':(B)list)) =
      (((P:A->B->bool) (h:A) (h':B) /\
        (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
        (t:(A)list)
        (t':(B)list)) /\
       (Q:A->B->bool) (h:A) (h':B) /\
       (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
       (t:(A)list)
       (t':(B)list)) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [CONJ_ACI]),7,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ALL2]),7,10,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
  !(l:(A)list) (m:(B)list).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool)
      (\(x:A) (y:B).
           (P:A->B->bool) (x:A) (y:B) /\ (Q:A->B->bool) (x:A) (y:B))
      (l:(A)list)
      (m:(B)list) =
      ((ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
       (l:(A)list)
       (m:(B)list) /\
       (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
       (l:(A)list)
       (m:(B)list)) [12] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),12;
|miz}));;

let ALLPAIRS_SYM = Miz3_inline.prove
 (`!(P:A->B->bool) l m. ALLPAIRS P l m <=> ALLPAIRS (\x y. P y x) m l`,
  ("@binding:lists.ml:439:4:ALLPAIRS_SYM:0", {miz|!(P:A->B->bool) (l:(A)list) (m:(B)list).
    (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
    (l:(A)list)
    (m:(B)list) =
    (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
    (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
    (m:(B)list)
    (l:(A)list) [1]
proof
  let P be A->B->bool;
  (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
  (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
  []
  [] [2] by ASM_REWRITE_TAC [ALLPAIRS; ALL];
  !(h:B) (t:(B)list).
      (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
      (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
      (t:(B)list)
      []
      ==> (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
          (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))
          [] [3]
  proof
    let h be B;
    let t be (B)list;
    assume (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
           (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
           (t:(B)list)
           [] [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALLPAIRS; ALL]),4;
  !(m:(B)list).
      (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
      (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
      (m:(B)list)
      [] [5] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(m:(B)list).
      (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool) []
      (m:(B)list) =
      (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
      (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
      (m:(B)list)
      [] [6] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALLPAIRS]),5;
  !(h:A) (t:(A)list).
      (!(m:(B)list).
           (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool)
           (P:A->B->bool)
           (t:(A)list)
           (m:(B)list) =
           (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
           (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
           (m:(B)list)
           (t:(A)list))
      ==> (!(m:(B)list).
               (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool)
               (P:A->B->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(B)list) =
               (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
               (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
               (m:(B)list)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [7]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(B)list).
               (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool)
               (P:A->B->bool)
               (t:(A)list)
               (m:(B)list) =
               (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
               (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
               (m:(B)list)
               (t:(A)list) [8];
    ((ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (h:A)) [] /\
     (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
     (t:(A)list)
     []) =
    (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
    (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
    []
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [9]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALLPAIRS; ALL]),8;
    !(h':B) (t':(B)list).
        ((ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (h:A))
         (t':(B)list) /\
         (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
         (t:(A)list)
         (t':(B)list)) =
        (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
        (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
        (t':(B)list)
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        ==> ((ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (h:A))
             ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list)) /\
             (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool)
             (P:A->B->bool)
             (t:(A)list)
             ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
            (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
            (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [10]
    proof
      let h' be B;
      let t' be (B)list;
      assume ((ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (h:A))
              (t':(B)list) /\
              (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool)
              (P:A->B->bool)
              (t:(A)list)
              (t':(B)list)) =
             (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
             (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
             (t':(B)list)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [11];
      (((P:A->B->bool) (h:A) (h':B) /\
        (ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (h:A))
        (t':(B)list)) /\
       (ALL:(A->bool)->(A)list->bool)
       (\(y:A). (P:A->B->bool) (y:A) (h':B))
       (t:(A)list) /\
       (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
       (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
       (t':(B)list)
       (t:(A)list)) =
      (((P:A->B->bool) (h:A) (h':B) /\
        (ALL:(A->bool)->(A)list->bool)
        (\(y:A). (P:A->B->bool) (y:A) (h':B))
        (t:(A)list)) /\
       (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
       (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
       (t':(B)list)
       ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),8,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ALLPAIRS; ALL]),8,11,12;
    !(m:(B)list).
        ((ALL:(B->bool)->(B)list->bool) ((P:A->B->bool) (h:A))
         (m:(B)list) /\
         (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
         (t:(A)list)
         (m:(B)list)) =
        (ALLPAIRS:(B->A->bool)->(B)list->(A)list->bool)
        (\(x:B) (y:A). (P:A->B->bool) (y:A) (x:B))
        (m:(B)list)
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),8,9,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALLPAIRS]),8,13;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
|miz}));;

let ALLPAIRS_MEM = Miz3_inline.prove
 (`!(P:A->B->bool) l m.
        (!x y. MEM x l /\ MEM y m ==> P x y) <=> ALLPAIRS P l m`,
  ("@binding:lists.ml:445:4:ALLPAIRS_MEM:0", {miz|!(P:A->B->bool) (l:(A)list) (m:(B)list).
    (!(x:A) (y:B).
         (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
         (MEM:B->(B)list->bool) (y:B) (m:(B)list)
         ==> (P:A->B->bool) (x:A) (y:B)) =
    (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
    (l:(A)list)
    (m:(B)list) [1]
proof
  let P be A->B->bool;
  !(m:(B)list).
      (!(x:A) (y:B).
           (MEM:A->(A)list->bool) (x:A) [] /\
           (MEM:B->(B)list->bool) (y:B) (m:(B)list)
           ==> (P:A->B->bool) (x:A) (y:B)) =
      (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool) []
      (m:(B)list) [2] by REWRITE_TAC [ALLPAIRS; GSYM ALL_MEM; MEM];
  !(h:A) (t:(A)list).
      (!(m:(B)list).
           (!(x:A) (y:B).
                (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
                (MEM:B->(B)list->bool) (y:B) (m:(B)list)
                ==> (P:A->B->bool) (x:A) (y:B)) =
           (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool)
           (P:A->B->bool)
           (t:(A)list)
           (m:(B)list))
      ==> (!(m:(B)list).
               (!(x:A) (y:B).
                    (MEM:A->(A)list->bool) (x:A)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
                    (MEM:B->(B)list->bool) (y:B) (m:(B)list)
                    ==> (P:A->B->bool) (x:A) (y:B)) =
               (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool)
               (P:A->B->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(B)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(B)list).
               (!(x:A) (y:B).
                    (MEM:A->(A)list->bool) (x:A) (t:(A)list) /\
                    (MEM:B->(B)list->bool) (y:B) (m:(B)list)
                    ==> (P:A->B->bool) (x:A) (y:B)) =
               (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool)
               (P:A->B->bool)
               (t:(A)list)
               (m:(B)list) [4];
    !(m:(B)list).
        (!(x:A) (y:B).
             ((x:A) = (h:A) \/
              (MEM:A->(A)list->bool) (x:A) (t:(A)list)) /\
             (MEM:B->(B)list->bool) (y:B) (m:(B)list)
             ==> (P:A->B->bool) (x:A) (y:B)) =
        ((!(x:B).
              (MEM:B->(B)list->bool) (x:B) (m:(B)list)
              ==> (P:A->B->bool) (h:A) (x:B)) /\
         (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
         (t:(A)list)
         (m:(B)list)) [5] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALLPAIRS; GSYM ALL_MEM; MEM]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALLPAIRS_MAP = Miz3_inline.prove
 (`!P (f:A->B) (g:C->D) l m.
        ALLPAIRS P (MAP f l) (MAP g m) <=>
        ALLPAIRS (\x y. P (f x) (g y)) l m`,
  ("@binding:lists.ml:452:4:ALLPAIRS_MAP:0", {miz|!(P:B->D->bool) (f:A->B) (g:C->D) (l:(A)list) (m:(C)list).
    (ALLPAIRS:(B->D->bool)->(B)list->(D)list->bool) (P:B->D->bool)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list))
    ((MAP:(C->D)->(C)list->(D)list) (g:C->D) (m:(C)list)) =
    (ALLPAIRS:(A->C->bool)->(A)list->(C)list->bool)
    (\(x:A) (y:C). (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C)))
    (l:(A)list)
    (m:(C)list) [1]
proof
  !(P:B->D->bool) (f:A->B) (g:C->D) (l:(A)list) (m:(C)list).
      (!(x:B) (y:D).
           (?(x':A).
                (MEM:A->(A)list->bool) (x':A) (l:(A)list) /\
                (x:B) = (f:A->B) (x':A)) /\
           (?(x':C).
                (MEM:C->(C)list->bool) (x':C) (m:(C)list) /\
                (y:D) = (g:C->D) (x':C))
           ==> (P:B->D->bool) (x:B) (y:D)) =
      (!(x:A) (y:C).
           (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
           (MEM:C->(C)list->bool) (y:C) (m:(C)list)
           ==> (P:B->D->bool) ((f:A->B) (x:A)) ((g:C->D) (y:C))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ALLPAIRS_MEM; MEM_MAP]),2;
|miz}));;

let ALLPAIRS_EQ = Miz3_inline.prove
 (`!l m. !P Q. ALL P (l:A list) /\ ALL Q (m:B list) /\
               (!p q. P p /\ Q q ==> (R p q <=> R' p q))
               ==> (ALLPAIRS R l m <=> ALLPAIRS R' l m)`,
  ("@binding:lists.ml:458:4:ALLPAIRS_EQ:0", {miz|parameter R R' be A->B->bool;
!(l:(A)list) (m:(B)list) (P:A->bool) (Q:B->bool).
    (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list) /\
    (ALL:(B->bool)->(B)list->bool) (Q:B->bool) (m:(B)list) /\
    (!(p:A) (q:B).
         (P:A->bool) (p:A) /\ (Q:B->bool) (q:B)
         ==> (R:A->B->bool) (p:A) (q:B) = (R':A->B->bool) (p:A) (q:B))
    ==> (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (R:A->B->bool)
        (l:(A)list)
        (m:(B)list) =
        (ALLPAIRS:(A->B->bool)->(A)list->(B)list->bool) (R':A->B->bool)
        (l:(A)list)
        (m:(B)list) [1]
proof
  !(l:(A)list) (m:(B)list) (P:A->bool) (Q:B->bool).
      (!(x:A).
           (MEM:A->(A)list->bool) (x:A) (l:(A)list)
           ==> (P:A->bool) (x:A)) /\
      (!(x:B).
           (MEM:B->(B)list->bool) (x:B) (m:(B)list)
           ==> (Q:B->bool) (x:B)) /\
      (!(p:A) (q:B).
           (P:A->bool) (p:A) /\ (Q:B->bool) (q:B)
           ==> (R:A->B->bool) (p:A) (q:B) = (R':A->B->bool) (p:A) (q:B))
      ==> (!(x:A) (y:B).
               (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
               (MEM:B->(B)list->bool) (y:B) (m:(B)list)
               ==> (R:A->B->bool) (x:A) (y:B)) =
          (!(x:A) (y:B).
               (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
               (MEM:B->(B)list->bool) (y:B) (m:(B)list)
               ==> (R':A->B->bool) (x:A) (y:B)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ALLPAIRS_MEM; GSYM ALL_MEM]),2;
|miz}));;

let ALL2_ALL = Miz3_inline.prove
 (`!P (l:A list). ALL2 P l l <=> ALL (\x. P x x) l`,
  ("@binding:lists.ml:464:4:ALL2_ALL:0", {miz|!(P:A->A->bool) (l:(A)list).
    (ALL2:(A->A->bool)->(A)list->(A)list->bool) (P:A->A->bool)
    (l:(A)list)
    (l:(A)list) =
    (ALL:(A->bool)->(A)list->bool) (\(x:A). (P:A->A->bool) (x:A) (x:A))
    (l:(A)list) [1]
proof
  let P be A->A->bool;
  (ALL2:(A->A->bool)->(A)list->(A)list->bool) (P:A->A->bool) [] [] =
  (ALL:(A->bool)->(A)list->bool) (\(x:A). (P:A->A->bool) (x:A) (x:A))
  [] [2] by ASM_REWRITE_TAC [ALL2; ALL];
  !(h:A) (t:(A)list).
      (ALL2:(A->A->bool)->(A)list->(A)list->bool) (P:A->A->bool)
      (t:(A)list)
      (t:(A)list) =
      (ALL:(A->bool)->(A)list->bool)
      (\(x:A). (P:A->A->bool) (x:A) (x:A))
      (t:(A)list)
      ==> (ALL2:(A->A->bool)->(A)list->(A)list->bool) (P:A->A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (ALL:(A->bool)->(A)list->bool)
          (\(x:A). (P:A->A->bool) (x:A) (x:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL2:(A->A->bool)->(A)list->(A)list->bool) (P:A->A->bool)
           (t:(A)list)
           (t:(A)list) =
           (ALL:(A->bool)->(A)list->bool)
           (\(x:A). (P:A->A->bool) (x:A) (x:A))
           (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2; ALL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let APPEND_EQ_NIL = Miz3_inline.prove
 (`!l m:A list. (APPEND l m = []) <=> (l = []) /\ (m = [])`,
  ("@binding:lists.ml:469:4:APPEND_EQ_NIL:0", {miz|!(l:(A)list) (m:(A)list).
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list) = []) =
    ((l:(A)list) = [] /\ (m:(A)list) = []) [1] by REWRITE_TAC [GSYM LENGTH_EQ_NIL; LENGTH_APPEND; ADD_EQ_0];
|miz}));;

let APPEND_LCANCEL = Miz3_inline.prove
 (`!l1 l2 l3:A list. APPEND l1 l2 = APPEND l1 l3 <=> l2 = l3`,
  ("@binding:lists.ml:473:4:APPEND_LCANCEL:0", {miz|!(l1:(A)list) (l2:(A)list) (l3:(A)list).
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l2:(A)list) =
     (APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l3:(A)list)) =
    (l2:(A)list) =
    (l3:(A)list) [1]
proof
  !(l2:(A)list) (l3:(A)list).
      ((APPEND:(A)list->(A)list->(A)list) [] (l2:(A)list) =
       (APPEND:(A)list->(A)list->(A)list) [] (l3:(A)list)) =
      (l2:(A)list) =
      (l3:(A)list) [2] by ASM_REWRITE_TAC [APPEND; CONS_11];
  !(h:A) (t:(A)list).
      (!(l2:(A)list) (l3:(A)list).
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (l2:(A)list) =
            (APPEND:(A)list->(A)list->(A)list) (t:(A)list) (l3:(A)list)) =
           (l2:(A)list) =
           (l3:(A)list))
      ==> (!(l2:(A)list) (l3:(A)list).
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                (l2:(A)list) =
                (APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                (l3:(A)list)) =
               (l2:(A)list) =
               (l3:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(l2:(A)list) (l3:(A)list).
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
                (l2:(A)list) =
                (APPEND:(A)list->(A)list->(A)list) (t:(A)list)
                (l3:(A)list)) =
               (l2:(A)list) =
               (l3:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [APPEND; CONS_11]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let APPEND_RCANCEL = Miz3_inline.prove
 (`!l1 l2 l3:A list. APPEND l1 l3 = APPEND l2 l3 <=> l1 = l2`,
  ("@binding:lists.ml:477:4:APPEND_RCANCEL:0", {miz|!(l1:(A)list) (l2:(A)list) (l3:(A)list).
    ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l3:(A)list) =
     (APPEND:(A)list->(A)list->(A)list) (l2:(A)list) (l3:(A)list)) =
    (l1:(A)list) =
    (l2:(A)list) [1]
proof
  !(l1:(A)list) (l2:(A)list) (l3:(A)list).
      ((REVERSE:(A)list->(A)list)
       ((APPEND:(A)list->(A)list->(A)list) (l1:(A)list) (l3:(A)list)) =
       (REVERSE:(A)list->(A)list)
       ((APPEND:(A)list->(A)list->(A)list) (l2:(A)list) (l3:(A)list))) =
      (REVERSE:(A)list->(A)list) (l1:(A)list) =
      (REVERSE:(A)list->(A)list) (l2:(A)list) [2]
    by REWRITE_TAC [REVERSE_APPEND; APPEND_LCANCEL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [MESON [REVERSE_REVERSE] (parse_term "l = l' <=> REVERSE l = REVERSE l'")]),2;
|miz}));;

let LENGTH_MAP2 = Miz3_inline.prove
 (`!(f:A->B->C) l m. LENGTH l = LENGTH m ==> LENGTH(MAP2 f l m) = LENGTH m`,
  ("@binding:lists.ml:483:4:LENGTH_MAP2:0", {miz|!(f:A->B->C) (l:(A)list) (m:(B)list).
    (LENGTH:(A)list->num) (l:(A)list) =
    (LENGTH:(B)list->num) (m:(B)list)
    ==> (LENGTH:(C)list->num)
        ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
         (l:(A)list)
        (m:(B)list)) =
        (LENGTH:(B)list->num) (m:(B)list) [1]
proof
  let f be A->B->C;
  (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) []
  ==> (LENGTH:(C)list->num)
      ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C) [] []) =
      (LENGTH:(B)list->num) [] [2]
    by ASM_SIMP_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC; MAP2; SUC_INJ];
  !(h:B) (t:(B)list).
      ((LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (t:(B)list)
       ==> (LENGTH:(C)list->num)
           ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C) []
           (t:(B)list)) =
           (LENGTH:(B)list->num) (t:(B)list))
      ==> (LENGTH:(A)list->num) [] =
          (LENGTH:(B)list->num)
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))
      ==> (LENGTH:(C)list->num)
          ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C) []
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) =
          (LENGTH:(B)list->num)
          ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list)) [3]
  proof
    let h be B;
    let t be (B)list;
    assume (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (t:(B)list)
           ==> (LENGTH:(C)list->num)
               ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
                []
               (t:(B)list)) =
               (LENGTH:(B)list->num) (t:(B)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC; MAP2; SUC_INJ]),4;
  !(m:(B)list).
      (LENGTH:(A)list->num) [] = (LENGTH:(B)list->num) (m:(B)list)
      ==> (LENGTH:(C)list->num)
          ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C) []
          (m:(B)list)) =
          (LENGTH:(B)list->num) (m:(B)list) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:A) (t:(A)list).
      (!(m:(B)list).
           (LENGTH:(A)list->num) (t:(A)list) =
           (LENGTH:(B)list->num) (m:(B)list)
           ==> (LENGTH:(C)list->num)
               ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
                (t:(A)list)
               (m:(B)list)) =
               (LENGTH:(B)list->num) (m:(B)list))
      ==> (!(m:(B)list).
               (LENGTH:(A)list->num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
               (LENGTH:(B)list->num) (m:(B)list)
               ==> (LENGTH:(C)list->num)
                   ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                    (f:A->B->C)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   (m:(B)list)) =
                   (LENGTH:(B)list->num) (m:(B)list)) [6]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(B)list).
               (LENGTH:(A)list->num) (t:(A)list) =
               (LENGTH:(B)list->num) (m:(B)list)
               ==> (LENGTH:(C)list->num)
                   ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                    (f:A->B->C)
                    (t:(A)list)
                   (m:(B)list)) =
                   (LENGTH:(B)list->num) (m:(B)list) [7];
    (LENGTH:(A)list->num)
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
    (LENGTH:(B)list->num) []
    ==> (LENGTH:(C)list->num)
        ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        []) =
        (LENGTH:(B)list->num) [] [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC; MAP2; SUC_INJ]),7;
    !(h':B) (t':(B)list).
        ((LENGTH:(A)list->num)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
         (LENGTH:(B)list->num) (t':(B)list)
         ==> (LENGTH:(C)list->num)
             ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             (t':(B)list)) =
             (LENGTH:(B)list->num) (t':(B)list))
        ==> (LENGTH:(A)list->num)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (LENGTH:(B)list->num)
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))
        ==> (LENGTH:(C)list->num)
            ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
            (LENGTH:(B)list->num)
            ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list)) [9]
    proof
      let h' be B;
      let t' be (B)list;
      assume (LENGTH:(A)list->num)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
             (LENGTH:(B)list->num) (t':(B)list)
             ==> (LENGTH:(C)list->num)
                 ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                  (f:A->B->C)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 (t':(B)list)) =
                 (LENGTH:(B)list->num) (t':(B)list) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC; MAP2; SUC_INJ]),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let EL_MAP2 = Miz3_inline.prove
 (`!(f:A->B->C) l m k.
        k < LENGTH l /\ k < LENGTH m
        ==> EL k (MAP2 f l m) = f (EL k l) (EL k m)`,
  ("@binding:lists.ml:488:4:EL_MAP2:0", {miz|!(f:A->B->C) (l:(A)list) (m:(B)list) (k:num).
    (k:num) < (LENGTH:(A)list->num) (l:(A)list) /\
    (k:num) < (LENGTH:(B)list->num) (m:(B)list)
    ==> (EL:num->(C)list->C) (k:num)
        ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
         (l:(A)list)
        (m:(B)list)) =
        (f:A->B->C) ((EL:num->(A)list->A) (k:num) (l:(A)list))
        ((EL:num->(B)list->B) (k:num) (m:(B)list)) [1]
proof
  let f be A->B->C;
  !(k:num).
      (k:num) < (LENGTH:(A)list->num) [] /\
      (k:num) < (LENGTH:(B)list->num) []
      ==> (EL:num->(C)list->C) (k:num)
          ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C) []
          []) =
          (f:A->B->C) ((EL:num->(A)list->A) (k:num) [])
          ((EL:num->(B)list->B) (k:num) []) [2]
    by ASM_SIMP_TAC [LENGTH; CONJUNCT1 LT];
  !(h:B) (t:(B)list).
      (!(k:num).
           (k:num) < (LENGTH:(A)list->num) [] /\
           (k:num) < (LENGTH:(B)list->num) (t:(B)list)
           ==> (EL:num->(C)list->C) (k:num)
               ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
                []
               (t:(B)list)) =
               (f:A->B->C) ((EL:num->(A)list->A) (k:num) [])
               ((EL:num->(B)list->B) (k:num) (t:(B)list)))
      ==> (!(k:num).
               (k:num) < (LENGTH:(A)list->num) [] /\
               (k:num) <
               (LENGTH:(B)list->num)
               ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))
               ==> (EL:num->(C)list->C) (k:num)
                   ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                    (f:A->B->C)
                    []
                   ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list))) =
                   (f:A->B->C) ((EL:num->(A)list->A) (k:num) [])
                   ((EL:num->(B)list->B) (k:num)
                   ((CONS:B->(B)list->(B)list) (h:B) (t:(B)list)))) [3]
  proof
    let h be B;
    let t be (B)list;
    assume !(k:num).
               (k:num) < (LENGTH:(A)list->num) [] /\
               (k:num) < (LENGTH:(B)list->num) (t:(B)list)
               ==> (EL:num->(C)list->C) (k:num)
                   ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                    (f:A->B->C)
                    []
                   (t:(B)list)) =
                   (f:A->B->C) ((EL:num->(A)list->A) (k:num) [])
                   ((EL:num->(B)list->B) (k:num) (t:(B)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; CONJUNCT1 LT]),4;
  !(m:(B)list) (k:num).
      (k:num) < (LENGTH:(A)list->num) [] /\
      (k:num) < (LENGTH:(B)list->num) (m:(B)list)
      ==> (EL:num->(C)list->C) (k:num)
          ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C) []
          (m:(B)list)) =
          (f:A->B->C) ((EL:num->(A)list->A) (k:num) [])
          ((EL:num->(B)list->B) (k:num) (m:(B)list)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:A) (t:(A)list).
      (!(m:(B)list) (k:num).
           (k:num) < (LENGTH:(A)list->num) (t:(A)list) /\
           (k:num) < (LENGTH:(B)list->num) (m:(B)list)
           ==> (EL:num->(C)list->C) (k:num)
               ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
                (t:(A)list)
               (m:(B)list)) =
               (f:A->B->C) ((EL:num->(A)list->A) (k:num) (t:(A)list))
               ((EL:num->(B)list->B) (k:num) (m:(B)list)))
      ==> (!(m:(B)list) (k:num).
               (k:num) <
               (LENGTH:(A)list->num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
               (k:num) < (LENGTH:(B)list->num) (m:(B)list)
               ==> (EL:num->(C)list->C) (k:num)
                   ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                    (f:A->B->C)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   (m:(B)list)) =
                   (f:A->B->C)
                   ((EL:num->(A)list->A) (k:num)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                   ((EL:num->(B)list->B) (k:num) (m:(B)list))) [6]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(B)list) (k:num).
               (k:num) < (LENGTH:(A)list->num) (t:(A)list) /\
               (k:num) < (LENGTH:(B)list->num) (m:(B)list)
               ==> (EL:num->(C)list->C) (k:num)
                   ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                    (f:A->B->C)
                    (t:(A)list)
                   (m:(B)list)) =
                   (f:A->B->C)
                   ((EL:num->(A)list->A) (k:num) (t:(A)list))
                   ((EL:num->(B)list->B) (k:num) (m:(B)list)) [7];
    !(k:num).
        (k:num) <
        (LENGTH:(A)list->num)
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
        (k:num) < (LENGTH:(B)list->num) []
        ==> (EL:num->(C)list->C) (k:num)
            ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            []) =
            (f:A->B->C)
            ((EL:num->(A)list->A) (k:num)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
            ((EL:num->(B)list->B) (k:num) []) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LENGTH; CONJUNCT1 LT]),7;
    !(h':B) (t':(B)list).
        (!(k:num).
             (k:num) <
             (LENGTH:(A)list->num)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
             (k:num) < (LENGTH:(B)list->num) (t':(B)list)
             ==> (EL:num->(C)list->C) (k:num)
                 ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                  (f:A->B->C)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 (t':(B)list)) =
                 (f:A->B->C)
                 ((EL:num->(A)list->A) (k:num)
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                 ((EL:num->(B)list->B) (k:num) (t':(B)list)))
        ==> (!(k:num).
                 (k:num) <
                 (LENGTH:(A)list->num)
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
                 (k:num) <
                 (LENGTH:(B)list->num)
                 ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))
                 ==> (EL:num->(C)list->C) (k:num)
                     ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                      (f:A->B->C)
                      ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                     ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
                     (f:A->B->C)
                     ((EL:num->(A)list->A) (k:num)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                     ((EL:num->(B)list->B) (k:num)
                     ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list)))) [9]
    proof
      let h' be B;
      let t' be (B)list;
      assume !(k:num).
                 (k:num) <
                 (LENGTH:(A)list->num)
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) /\
                 (k:num) < (LENGTH:(B)list->num) (t':(B)list)
                 ==> (EL:num->(C)list->C) (k:num)
                     ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                      (f:A->B->C)
                      ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                     (t':(B)list)) =
                     (f:A->B->C)
                     ((EL:num->(A)list->A) (k:num)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                     ((EL:num->(B)list->B) (k:num) (t':(B)list)) [10];
      0 < (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) /\
      0 < (SUC:num->num) ((LENGTH:(B)list->num) (t':(B)list))
      ==> (EL:num->(C)list->C) 0
          ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
          ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
          (f:A->B->C)
          ((EL:num->(A)list->A) 0
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
          ((EL:num->(B)list->B) 0
          ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LENGTH; MAP2; EL; HD; TL; LT_SUC]),7,10;
      !(k:num).
          ((k:num) < (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) /\
           (k:num) <
           (SUC:num->num) ((LENGTH:(B)list->num) (t':(B)list))
           ==> (EL:num->(C)list->C) (k:num)
               ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
               (f:A->B->C)
               ((EL:num->(A)list->A) (k:num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
               ((EL:num->(B)list->B) (k:num)
               ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))))
          ==> (SUC:num->num) (k:num) <
              (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) /\
              (SUC:num->num) (k:num) <
              (SUC:num->num) ((LENGTH:(B)list->num) (t':(B)list))
          ==> (EL:num->(C)list->C) ((SUC:num->num) (k:num))
              ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
              ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
              (f:A->B->C)
              ((EL:num->(A)list->A) ((SUC:num->num) (k:num))
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
              ((EL:num->(B)list->B) ((SUC:num->num) (k:num))
              ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) [12]
      proof
        let k be num;
        assume (k:num) <
               (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) /\
               (k:num) <
               (SUC:num->num) ((LENGTH:(B)list->num) (t':(B)list))
               ==> (EL:num->(C)list->C) (k:num)
                   ((MAP2:(A->B->C)->(A)list->(B)list->(C)list)
                    (f:A->B->C)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
                   (f:A->B->C)
                   ((EL:num->(A)list->A) (k:num)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                   ((EL:num->(B)list->B) (k:num)
                   ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LENGTH; MAP2; EL; HD; TL; LT_SUC]),7,10,13;
      !(k:num).
          (k:num) < (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) /\
          (k:num) < (SUC:num->num) ((LENGTH:(B)list->num) (t':(B)list))
          ==> (EL:num->(C)list->C) (k:num)
              ((MAP2:(A->B->C)->(A)list->(B)list->(C)list) (f:A->B->C)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
              ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) =
              (f:A->B->C)
              ((EL:num->(A)list->A) (k:num)
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
              ((EL:num->(B)list->B) (k:num)
              ((CONS:B->(B)list->(B)list) (h':B) (t':(B)list))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),7,10,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LENGTH; CONJUNCT1 LT]),7,10,14;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let MAP_EQ_NIL  = Miz3_inline.prove
 (`!(f:A->B) l. MAP f l = [] <=> l = []`,
  ("@binding:lists.ml:496:4:MAP_EQ_NIL:0", {miz|!(f:A->B) (l:(A)list).
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) = []) =
    (l:(A)list) =
    [] [1]
proof
  let f be A->B;
  ((((=) :bool->bool->bool)
    ((((=) :(B)list->(B)list->bool)
      (((MAP :(A->B)->(A)list->(B)list) (f :A->B)) (NIL :(A)list)))
     (NIL :(B)list)))
   ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))) [2]
    by REWRITE_TAC [MAP; NOT_CONS_NIL];
  !(h:A) (t:(A)list).
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) = []) =
      (t:(A)list) =
      []
      ==> ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
           []) =
          (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
          [] [3]
  proof
    let h be A;
    let t be (A)list;
    assume ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) = []) =
           (t:(A)list) =
           [] [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MAP; NOT_CONS_NIL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let INJECTIVE_MAP = Miz3_inline.prove
 (`!f:A->B. (!l m. MAP f l = MAP f m ==> l = m) <=>
            (!x y. f x = f y ==> x = y)`,
  ("@binding:lists.ml:500:4:INJECTIVE_MAP:0", {miz|!(f:A->B).
    (!(l:(A)list) (m:(A)list).
         (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
         (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list)
         ==> (l:(A)list) = (m:(A)list)) =
    (!(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A) ==> (x:A) = (y:A)) [1]
proof
  let f be A->B;
  (!(l:(A)list) (m:(A)list).
       (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
       (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list)
       ==> (l:(A)list) = (m:(A)list))
  ==> (!(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A) ==> (x:A) = (y:A)) [2]
  proof
    assume !(l:(A)list) (m:(A)list).
               (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
               (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list)
               ==> (l:(A)list) = (m:(A)list) [3];
    let x y be A;
    assume (f:A->B) (x:A) = (f:A->B) (y:A) [4];
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [(x:A)] =
     (MAP:(A->B)->(A)list->(B)list) (f:A->B) [(y:A)]
     ==> [(x:A)] = [(y:A)])
    ==> (x:A) = (y:A) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; CONS_11]),4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "[x:A]"; parse_term "[y:A]"]))),3,4,5;
  (!(x:A) (y:A). (f:A->B) (x:A) = (f:A->B) (y:A) ==> (x:A) = (y:A))
  ==> (!(l:(A)list) (m:(A)list).
           (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
           (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list)
           ==> (l:(A)list) = (m:(A)list)) [8]
  proof
    assume !(x:A) (y:A).
               (f:A->B) (x:A) = (f:A->B) (y:A) ==> (x:A) = (y:A) [9];
    ((((==>) :bool->bool->bool)
    ((((=) :(B)list->(B)list->bool)
    (((MAP :(A->B)->(A)list->(B)list) (f :A->B)) (NIL :(A)list)))
    (((MAP :(A->B)->(A)list->(B)list) (f :A->B)) (NIL :(A)list))))
    ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))) [10]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [MAP; NOT_CONS_NIL; CONS_11]),9;
    !(h:A) (t:(A)list).
        ((MAP:(A->B)->(A)list->(B)list) (f:A->B) [] =
         (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)
         ==> [] = (t:(A)list))
        ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] =
            (MAP:(A->B)->(A)list->(B)list) (f:A->B)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        ==> [] = (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [11]
    proof
      let h be A;
      let t be (A)list;
      assume (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] =
             (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)
             ==> [] = (t:(A)list) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MAP; NOT_CONS_NIL; CONS_11]),9,12;
    !(h:A) (t:(A)list).
        (!(m:(A)list).
             (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
             (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list)
             ==> (t:(A)list) = (m:(A)list))
        ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (MAP:(A->B)->(A)list->(B)list) (f:A->B) []
        ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [] [13]
    proof
      let h be A;
      let t be (A)list;
      assume !(m:(A)list).
                 (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
                 (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list)
                 ==> (t:(A)list) = (m:(A)list) [14];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [MAP; NOT_CONS_NIL; CONS_11]),9,14;
    !(h:A) (h':A) (t:(A)list) (t':(A)list).
        ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
         (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t':(A)list)
         ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
             (t':(A)list))
        ==> (!(m:(A)list).
                 (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
                 (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list)
                 ==> (t:(A)list) = (m:(A)list))
        ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (MAP:(A->B)->(A)list->(B)list) (f:A->B)
            ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list))
        ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
            (CONS:A->(A)list->(A)list) (h':A) (t':(A)list) [15]
    proof
      let h h' be A;
      let t t' be (A)list;
      assume (MAP:(A->B)->(A)list->(B)list) (f:A->B)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
             (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t':(A)list)
             ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
                 (t':(A)list) [16];
      assume !(m:(A)list).
                 (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
                 (MAP:(A->B)->(A)list->(B)list) (f:A->B) (m:(A)list)
                 ==> (t:(A)list) = (m:(A)list) [17];
      (f:A->B) (h:A) = (f:A->B) (h':A) /\
      (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
      (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t':(A)list)
      ==> (h:A) = (h':A) /\ (t:(A)list) = (t':(A)list) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),9,17,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MAP; NOT_CONS_NIL; CONS_11]),9,17,16,18;
  qed by MIZ3_HOL_BRANCHES [""] 4 (REPEAT LIST_INDUCT_TAC),9,10,11,13,15;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,8;
|miz}));;

let SURJECTIVE_MAP = Miz3_inline.prove
 (`!f:A->B. (!m. ?l. MAP f l = m) <=> (!y. ?x. f x = y)`,
  ("@binding:lists.ml:510:4:SURJECTIVE_MAP:0", {miz|!(f:A->B).
    (!(m:(B)list).
         ?(l:(A)list).
             (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
             (m:(B)list)) =
    (!(y:B). ?(x:A). (f:A->B) (x:A) = (y:B)) [1]
proof
  let f be A->B;
  (!(m:(B)list).
       ?(l:(A)list).
           (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
           (m:(B)list))
  ==> (!(y:B). ?(x:A). (f:A->B) (x:A) = (y:B)) [2]
  proof
    assume !(m:(B)list).
               ?(l:(A)list).
                   (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
                   (m:(B)list) [3];
    let y be B;
    (MAP:(A->B)->(A)list->(B)list) (f:A->B) [] = [(y:B)]
    ==> (?(x:A). (f:A->B) (x:A) = (y:B)) [4]
      by REWRITE_TAC [MAP; CONS_11; NOT_CONS_NIL; MAP_EQ_NIL];
    !(h:A) (t:(A)list).
        ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) = [(y:B)]
         ==> (?(x:A). (f:A->B) (x:A) = (y:B)))
        ==> (MAP:(A->B)->(A)list->(B)list) (f:A->B)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            [(y:B)]
        ==> (?(x:A). (f:A->B) (x:A) = (y:B)) [5]
    proof
      let h be A;
      let t be (A)list;
      assume (MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list) =
             [(y:B)]
             ==> (?(x:A). (f:A->B) (x:A) = (y:B)) [6];
      (f:A->B) (h:A) = (y:B) /\ (t:(A)list) = []
      ==> (?(x:A). (f:A->B) (x:A) = (y:B)) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MAP]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; CONS_11; NOT_CONS_NIL; MAP_EQ_NIL]),6,7;
    !(l:(A)list).
        (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) = [(y:B)]
        ==> (?(x:A). (f:A->B) (x:A) = (y:B)) [8]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
    (?(l:(A)list).
         (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) = [(y:B)])
    ==> (?(x:A). (f:A->B) (x:A) = (y:B)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "[y:B]")))),3,9;
  (!(y:B). ?(x:A). (f:A->B) (x:A) = (y:B))
  ==> (!(m:(B)list).
           ?(l:(A)list).
               (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
               (m:(B)list)) [11]
  proof
    assume !(y:B). ?(x:A). (f:A->B) (x:A) = (y:B) [12];
    (?(l:(A)list).
         (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) = []) /\
    (!(a0:B) (a1:(B)list).
         (?(l:(A)list).
              (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
              (a1:(B)list))
         ==> (?(l:(A)list).
                  (MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list) =
                  (CONS:B->(B)list->(B)list) (a0:B) (a1:(B)list))) [13]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MAP]),12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC list_INDUCT),12,13;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,11;
|miz}));;

let MAP_ID = Miz3_inline.prove
 (`!l. MAP (\x:A. x) l = l`,
  ("@binding:lists.ml:519:4:MAP_ID:0", {miz|!(l:(A)list).
    (MAP:(A->A)->(A)list->(A)list) (\(x:A). (x:A)) (l:(A)list) =
    (l:(A)list) [1]
proof
  (MAP:(A->A)->(A)list->(A)list) (\(x:A). (x:A)) [] = [] [2]
    by ASM_REWRITE_TAC [MAP];
  !(h:A) (t:(A)list).
      (MAP:(A->A)->(A)list->(A)list) (\(x:A). (x:A)) (t:(A)list) =
      (t:(A)list)
      ==> (MAP:(A->A)->(A)list->(A)list) (\(x:A). (x:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (MAP:(A->A)->(A)list->(A)list) (\(x:A). (x:A)) (t:(A)list) =
           (t:(A)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MAP_I = Miz3_inline.prove
 (`MAP (I:A->A) = I`,
  ("@binding:lists.ml:523:4:MAP_I:0", {miz|(MAP:(A->A)->(A)list->(A)list) (I:A->A) = (I:(A)list->(A)list) [1] by REWRITE_TAC [FUN_EQ_THM; I_DEF; MAP_ID];
|miz}));;

let BUTLAST_CLAUSES = Miz3_inline.prove
 (`BUTLAST([]:A list) = [] /\
   (!a:A. BUTLAST [a] = []) /\
   (!(a:A) h t. BUTLAST(CONS a (CONS h t)) = CONS a (BUTLAST(CONS h t)))`,
  ("@binding:lists.ml:527:4:BUTLAST_CLAUSES:0", {miz|(BUTLAST:(A)list->(A)list) [] = [] /\
(!(a:A). (BUTLAST:(A)list->(A)list) [(a:A)] = []) /\
(!(a:A) (h:A) (t:(A)list).
     (BUTLAST:(A)list->(A)list)
     ((CONS:A->(A)list->(A)list) (a:A)
     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
     (CONS:A->(A)list->(A)list) (a:A)
     ((BUTLAST:(A)list->(A)list)
     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [1] by REWRITE_TAC [BUTLAST; NOT_CONS_NIL];
|miz}));;

let BUTLAST_APPEND = Miz3_inline.prove
 (`!l m:A list. BUTLAST(APPEND l m) =
                if m = [] then BUTLAST l else APPEND l (BUTLAST m)`,
  ("@binding:lists.ml:533:4:BUTLAST_APPEND:0", {miz|!(l:(A)list) (m:(A)list).
    (BUTLAST:(A)list->(A)list)
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
    (if (m:(A)list) = []
     then (BUTLAST:(A)list->(A)list) (l:(A)list)
     else (APPEND:(A)list->(A)list->(A)list) (l:(A)list)
          ((BUTLAST:(A)list->(A)list) (m:(A)list))) [1]
proof
  !(m:(A)list).
      ~((m:(A)list) = [])
      ==> (BUTLAST:(A)list->(A)list)
          ((APPEND:(A)list->(A)list->(A)list) [] (m:(A)list)) =
          (APPEND:(A)list->(A)list->(A)list) []
          ((BUTLAST:(A)list->(A)list) (m:(A)list)) [2]
    by ASM_SIMP_TAC [APPEND; BUTLAST; APPEND_EQ_NIL];
  !(h:A) (t:(A)list).
      (!(m:(A)list).
           ~((m:(A)list) = [])
           ==> (BUTLAST:(A)list->(A)list)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (m:(A)list)) =
               (APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               ((BUTLAST:(A)list->(A)list) (m:(A)list)))
      ==> (!(m:(A)list).
               ~((m:(A)list) = [])
               ==> (BUTLAST:(A)list->(A)list)
                   ((APPEND:(A)list->(A)list->(A)list)
                    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   (m:(A)list)) =
                   (APPEND:(A)list->(A)list->(A)list)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   ((BUTLAST:(A)list->(A)list) (m:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(A)list).
               ~((m:(A)list) = [])
               ==> (BUTLAST:(A)list->(A)list)
                   ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
                   (m:(A)list)) =
                   (APPEND:(A)list->(A)list->(A)list) (t:(A)list)
                   ((BUTLAST:(A)list->(A)list) (m:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [APPEND; BUTLAST; APPEND_EQ_NIL]),4;
  !(l:(A)list) (m:(A)list).
      ~((m:(A)list) = [])
      ==> (BUTLAST:(A)list->(A)list)
          ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
          (APPEND:(A)list->(A)list->(A)list) (l:(A)list)
          ((BUTLAST:(A)list->(A)list) (m:(A)list)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [COND_RAND;
  APPEND_NIL;
  MESON [] (parse_term "(if p then T else q) <=> ~p ==> q")]),5;
|miz}));;

let APPEND_BUTLAST_LAST = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> APPEND (BUTLAST l) [LAST l] = l`,
  ("@binding:lists.ml:540:4:APPEND_BUTLAST_LAST:0", {miz|!(l:(A)list).
    ~((l:(A)list) = [])
    ==> (APPEND:(A)list->(A)list->(A)list)
        ((BUTLAST:(A)list->(A)list) (l:(A)list))
        [(LAST:(A)list->A) (l:(A)list)] =
        (l:(A)list) [1]
proof
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))))
   ((((=) :(A)list->(A)list->bool)
     (((APPEND :(A)list->(A)list->(A)list)
       ((BUTLAST :(A)list->(A)list) (NIL :(A)list)))
      (((CONS :A->(A)list->(A)list)
        ((LAST :(A)list->A) (NIL :(A)list))) (NIL :(A)list))))
    (NIL :(A)list))) [2] by REWRITE_TAC [LAST; BUTLAST; NOT_CONS_NIL];
  !(h:A) (t:(A)list).
      (~((t:(A)list) = [])
       ==> (APPEND:(A)list->(A)list->(A)list)
           ((BUTLAST:(A)list->(A)list) (t:(A)list))
           [(LAST:(A)list->A) (t:(A)list)] =
           (t:(A)list))
      ==> ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [])
      ==> (APPEND:(A)list->(A)list->(A)list)
          ((BUTLAST:(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
          [(LAST:(A)list->A)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))] =
          (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [3]
  proof
    let h be A;
    let t be (A)list;
    assume ~((t:(A)list) = [])
           ==> (APPEND:(A)list->(A)list->(A)list)
               ((BUTLAST:(A)list->(A)list) (t:(A)list))
               [(LAST:(A)list->A) (t:(A)list)] =
               (t:(A)list) [4];
    (t:(A)list) = []
    ==> (APPEND:(A)list->(A)list->(A)list) []
        [if (T:bool) then (h:A) else (LAST:(A)list->A) (t:(A)list)] =
        (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [5]
    proof
      assume (t:(A)list) = [] [6];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [APPEND]),4,6;
    ~((t:(A)list) = [])
    ==> (APPEND:(A)list->(A)list->(A)list)
        ((CONS:A->(A)list->(A)list) (h:A)
        ((BUTLAST:(A)list->(A)list) (t:(A)list)))
        [if (F:bool) then (h:A) else (LAST:(A)list->A) (t:(A)list)] =
        (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [7]
    proof
      assume ~((t:(A)list) = []) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [APPEND]),4,8;
    (APPEND:(A)list->(A)list->(A)list)
    (if (t:(A)list) = []
     then []
     else (CONS:A->(A)list->(A)list) (h:A)
          ((BUTLAST:(A)list->(A)list) (t:(A)list)))
    [if (t:(A)list) = [] then (h:A) else (LAST:(A)list->A) (t:(A)list)] =
    (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LAST; BUTLAST; NOT_CONS_NIL]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LAST_APPEND = Miz3_inline.prove
 (`!p q:A list. LAST(APPEND p q) = if q = [] then LAST p else LAST q`,
  ("@binding:lists.ml:545:4:LAST_APPEND:0", {miz|!(p:(A)list) (q:(A)list).
    (LAST:(A)list->A)
    ((APPEND:(A)list->(A)list->(A)list) (p:(A)list) (q:(A)list)) =
    (if (q:(A)list) = []
     then (LAST:(A)list->A) (p:(A)list)
     else (LAST:(A)list->A) (q:(A)list)) [1]
proof
  !(q:(A)list).
      (LAST:(A)list->A) (q:(A)list) =
      (if (q:(A)list) = []
       then (LAST:(A)list->A) []
       else (LAST:(A)list->A) (q:(A)list)) [2] by MESON_TAC [];
  !(q:(A)list).
      (LAST:(A)list->A)
      ((APPEND:(A)list->(A)list->(A)list) [] (q:(A)list)) =
      (if (q:(A)list) = []
       then (LAST:(A)list->A) []
       else (LAST:(A)list->A) (q:(A)list)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [APPEND; LAST; APPEND_EQ_NIL]),2;
  !(h:A) (t:(A)list).
      (!(q:(A)list).
           (LAST:(A)list->A)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (q:(A)list)) =
           (if (q:(A)list) = []
            then (LAST:(A)list->A) (t:(A)list)
            else (LAST:(A)list->A) (q:(A)list)))
      ==> (!(q:(A)list).
               (LAST:(A)list->A)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (q:(A)list)) =
               (if (q:(A)list) = []
                then (LAST:(A)list->A)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                else (LAST:(A)list->A) (q:(A)list))) [4]
  proof
    let h be A;
    let t be (A)list;
    assume !(q:(A)list).
               (LAST:(A)list->A)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (q:(A)list)) =
               (if (q:(A)list) = []
                then (LAST:(A)list->A) (t:(A)list)
                else (LAST:(A)list->A) (q:(A)list)) [5];
    !(q:(A)list).
        (if (t:(A)list) = [] /\ (q:(A)list) = []
         then (h:A)
         else if (q:(A)list) = []
              then (LAST:(A)list->A) (t:(A)list)
              else (LAST:(A)list->A) (q:(A)list)) =
        (if (q:(A)list) = []
         then if (t:(A)list) = []
              then (h:A)
              else (LAST:(A)list->A) (t:(A)list)
         else (LAST:(A)list->A) (q:(A)list)) [6]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [APPEND; LAST; APPEND_EQ_NIL]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let LENGTH_TL = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> LENGTH(TL l) = LENGTH l - 1`,
  ("@binding:lists.ml:550:4:LENGTH_TL:0", {miz|!(l:(A)list).
    ~((l:(A)list) = [])
    ==> (LENGTH:(A)list->num) ((TL:(A)list->(A)list) (l:(A)list)) =
        (LENGTH:(A)list->num) (l:(A)list) - 1 [1]
proof
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))))
   ((((=) :num->num->bool)
     ((LENGTH :(A)list->num) ((TL :(A)list->(A)list) (NIL :(A)list))))
    ((((-) :num->num->num) ((LENGTH :(A)list->num) (NIL :(A)list)))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [2]
    by REWRITE_TAC [LENGTH; TL; ARITH; SUC_SUB1];
  !(h:A) (t:(A)list).
      (~((t:(A)list) = [])
       ==> (LENGTH:(A)list->num) ((TL:(A)list->(A)list) (t:(A)list)) =
           (LENGTH:(A)list->num) (t:(A)list) - 1)
      ==> ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [])
      ==> (LENGTH:(A)list->num)
          ((TL:(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) -
          1 [3]
  proof
    let h be A;
    let t be (A)list;
    assume ~((t:(A)list) = [])
           ==> (LENGTH:(A)list->num)
               ((TL:(A)list->(A)list) (t:(A)list)) =
               (LENGTH:(A)list->num) (t:(A)list) - 1 [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; TL; ARITH; SUC_SUB1]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LAST_REVERSE = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> LAST(REVERSE l) = HD l`,
  ("@binding:lists.ml:554:4:LAST_REVERSE:0", {miz|!(l:(A)list).
    ~((l:(A)list) = [])
    ==> (LAST:(A)list->A) ((REVERSE:(A)list->(A)list) (l:(A)list)) =
        (HD:(A)list->A) (l:(A)list) [1]
proof
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))))
   ((((=) :A->A->bool)
     ((LAST :(A)list->A) ((REVERSE :(A)list->(A)list) (NIL :(A)list))))
    ((HD :(A)list->A) (NIL :(A)list)))) [2]
    by REWRITE_TAC [HD; REVERSE; LAST; LAST_APPEND; NOT_CONS_NIL];
  !(h:A) (t:(A)list).
      (~((t:(A)list) = [])
       ==> (LAST:(A)list->A) ((REVERSE:(A)list->(A)list) (t:(A)list)) =
           (HD:(A)list->A) (t:(A)list))
      ==> ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [])
      ==> (LAST:(A)list->A)
          ((REVERSE:(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (HD:(A)list->A)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume ~((t:(A)list) = [])
           ==> (LAST:(A)list->A)
               ((REVERSE:(A)list->(A)list) (t:(A)list)) =
               (HD:(A)list->A) (t:(A)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [HD; REVERSE; LAST; LAST_APPEND; NOT_CONS_NIL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let HD_REVERSE = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> HD(REVERSE l) = LAST l`,
  ("@binding:lists.ml:559:4:HD_REVERSE:0", {miz|!(l:(A)list).
    ~((l:(A)list) = [])
    ==> (HD:(A)list->A) ((REVERSE:(A)list->(A)list) (l:(A)list)) =
        (LAST:(A)list->A) (l:(A)list) [1] by MESON_TAC [LAST_REVERSE; REVERSE_REVERSE; REVERSE_EQ_EMPTY];
|miz}));;

let EL_APPEND = Miz3_inline.prove
 (`!k l m:A list.
        EL k (APPEND l m) = if k < LENGTH l then EL k l
                            else EL (k - LENGTH l) m`,
  ("@binding:lists.ml:563:4:EL_APPEND:0", {miz|!(k:num) (l:(A)list) (m:(A)list).
    (EL:num->(A)list->A) (k:num)
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
    (if (k:num) < (LENGTH:(A)list->num) (l:(A)list)
     then (EL:num->(A)list->A) (k:num) (l:(A)list)
     else (EL:num->(A)list->A)
          ((k:num) - (LENGTH:(A)list->num) (l:(A)list))
          (m:(A)list)) [1]
proof
  !(m:(A)list).
      (HD:(A)list->A)
      ((APPEND:(A)list->(A)list->(A)list) [] (m:(A)list)) =
      (if 0 < (LENGTH:(A)list->num) []
       then (HD:(A)list->A) []
       else (EL:num->(A)list->A) (0 - (LENGTH:(A)list->num) [])
            (m:(A)list)) [2]
    by REWRITE_TAC [HD; APPEND; LENGTH; SUB_0; EL; LT_0; CONJUNCT1 LT];
  !(h:A) (t:(A)list).
      (!(m:(A)list).
           (HD:(A)list->A)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (m:(A)list)) =
           (if 0 < (LENGTH:(A)list->num) (t:(A)list)
            then (HD:(A)list->A) (t:(A)list)
            else (EL:num->(A)list->A)
                 (0 - (LENGTH:(A)list->num) (t:(A)list))
                 (m:(A)list)))
      ==> (!(m:(A)list).
               (HD:(A)list->A)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(A)list)) =
               (if 0 <
                   (LENGTH:(A)list->num)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                then (HD:(A)list->A)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                else (EL:num->(A)list->A)
                     (0 -
                      (LENGTH:(A)list->num)
                      ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                     (m:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(A)list).
               (HD:(A)list->A)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (m:(A)list)) =
               (if 0 < (LENGTH:(A)list->num) (t:(A)list)
                then (HD:(A)list->A) (t:(A)list)
                else (EL:num->(A)list->A)
                     (0 - (LENGTH:(A)list->num) (t:(A)list))
                     (m:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [HD; APPEND; LENGTH; SUB_0; EL; LT_0; CONJUNCT1 LT]),4;
  !(l:(A)list) (m:(A)list).
      (HD:(A)list->A)
      ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
      (if 0 < (LENGTH:(A)list->num) (l:(A)list)
       then (HD:(A)list->A) (l:(A)list)
       else (EL:num->(A)list->A)
            (0 - (LENGTH:(A)list->num) (l:(A)list))
            (m:(A)list)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(l:(A)list) (m:(A)list).
      (EL:num->(A)list->A) 0
      ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
      (if 0 < (LENGTH:(A)list->num) (l:(A)list)
       then (EL:num->(A)list->A) 0 (l:(A)list)
       else (EL:num->(A)list->A)
            (0 - (LENGTH:(A)list->num) (l:(A)list))
            (m:(A)list)) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EL]),5;
  !(k:num).
      (!(l:(A)list) (m:(A)list).
           (EL:num->(A)list->A) (k:num)
           ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
           (if (k:num) < (LENGTH:(A)list->num) (l:(A)list)
            then (EL:num->(A)list->A) (k:num) (l:(A)list)
            else (EL:num->(A)list->A)
                 ((k:num) - (LENGTH:(A)list->num) (l:(A)list))
                 (m:(A)list)))
      ==> (!(l:(A)list) (m:(A)list).
               (EL:num->(A)list->A) ((SUC:num->num) (k:num))
               ((APPEND:(A)list->(A)list->(A)list) (l:(A)list)
               (m:(A)list)) =
               (if (SUC:num->num) (k:num) <
                   (LENGTH:(A)list->num) (l:(A)list)
                then (EL:num->(A)list->A) ((SUC:num->num) (k:num))
                     (l:(A)list)
                else (EL:num->(A)list->A)
                     ((SUC:num->num) (k:num) -
                      (LENGTH:(A)list->num) (l:(A)list))
                     (m:(A)list))) [7]
  proof
    let k be num;
    assume !(l:(A)list) (m:(A)list).
               (EL:num->(A)list->A) (k:num)
               ((APPEND:(A)list->(A)list->(A)list) (l:(A)list)
               (m:(A)list)) =
               (if (k:num) < (LENGTH:(A)list->num) (l:(A)list)
                then (EL:num->(A)list->A) (k:num) (l:(A)list)
                else (EL:num->(A)list->A)
                     ((k:num) - (LENGTH:(A)list->num) (l:(A)list))
                     (m:(A)list)) [8];
    !(m:(A)list).
        (EL:num->(A)list->A) (k:num)
        ((TL:(A)list->(A)list)
        ((APPEND:(A)list->(A)list->(A)list) [] (m:(A)list))) =
        (if (SUC:num->num) (k:num) < (LENGTH:(A)list->num) []
         then (EL:num->(A)list->A) (k:num) ((TL:(A)list->(A)list) [])
         else (EL:num->(A)list->A)
              ((SUC:num->num) (k:num) - (LENGTH:(A)list->num) [])
              (m:(A)list)) [9]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [HD; APPEND; LENGTH; SUB_0; EL; LT_0; CONJUNCT1 LT]),8;
    !(h:A) (t:(A)list).
        (!(m:(A)list).
             (EL:num->(A)list->A) (k:num)
             ((TL:(A)list->(A)list)
             ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
             (m:(A)list))) =
             (if (SUC:num->num) (k:num) <
                 (LENGTH:(A)list->num) (t:(A)list)
              then (EL:num->(A)list->A) (k:num)
                   ((TL:(A)list->(A)list) (t:(A)list))
              else (EL:num->(A)list->A)
                   ((SUC:num->num) (k:num) -
                    (LENGTH:(A)list->num) (t:(A)list))
                   (m:(A)list)))
        ==> (!(m:(A)list).
                 (EL:num->(A)list->A) (k:num)
                 ((TL:(A)list->(A)list)
                 ((APPEND:(A)list->(A)list->(A)list)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 (m:(A)list))) =
                 (if (SUC:num->num) (k:num) <
                     (LENGTH:(A)list->num)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                  then (EL:num->(A)list->A) (k:num)
                       ((TL:(A)list->(A)list)
                       ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                  else (EL:num->(A)list->A)
                       ((SUC:num->num) (k:num) -
                        (LENGTH:(A)list->num)
                        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                       (m:(A)list))) [10]
    proof
      let h be A;
      let t be (A)list;
      assume !(m:(A)list).
                 (EL:num->(A)list->A) (k:num)
                 ((TL:(A)list->(A)list)
                 ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
                 (m:(A)list))) =
                 (if (SUC:num->num) (k:num) <
                     (LENGTH:(A)list->num) (t:(A)list)
                  then (EL:num->(A)list->A) (k:num)
                       ((TL:(A)list->(A)list) (t:(A)list))
                  else (EL:num->(A)list->A)
                       ((SUC:num->num) (k:num) -
                        (LENGTH:(A)list->num) (t:(A)list))
                       (m:(A)list)) [11];
      !(m:(A)list).
          (EL:num->(A)list->A) (k:num)
          ((TL:(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A)
          ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (m:(A)list)))) =
          (if (SUC:num->num) (k:num) <
              (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list))
           then (EL:num->(A)list->A) (k:num)
                ((TL:(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
           else (EL:num->(A)list->A)
                ((SUC:num->num) (k:num) -
                 (SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)))
                (m:(A)list)) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [TL; LT_SUC; SUB_SUC]),8,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HD; APPEND; LENGTH; SUB_0; EL; LT_0; CONJUNCT1 LT]),8,11,12;
    !(l:(A)list) (m:(A)list).
        (EL:num->(A)list->A) (k:num)
        ((TL:(A)list->(A)list)
        ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list))) =
        (if (SUC:num->num) (k:num) < (LENGTH:(A)list->num) (l:(A)list)
         then (EL:num->(A)list->A) (k:num)
              ((TL:(A)list->(A)list) (l:(A)list))
         else (EL:num->(A)list->A)
              ((SUC:num->num) (k:num) -
               (LENGTH:(A)list->num) (l:(A)list))
              (m:(A)list)) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),8,9,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EL]),8,13;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),6,7;
|miz}));;

let EL_TL = Miz3_inline.prove
 (`!n. EL n (TL l):A = EL (n + 1) l`,
  ("@binding:lists.ml:572:4:EL_TL:0", {miz|parameter l be (A)list;
!(n:num).
    (EL:num->(A)list->A) (n:num) ((TL:(A)list->(A)list) (l:(A)list)) =
    (EL:num->(A)list->A) ((n:num) + 1) (l:(A)list) [1] by REWRITE_TAC [GSYM ADD1; EL];
|miz}));;

let EL_CONS = Miz3_inline.prove
 (`!n (h:A) t. EL n (CONS h t) = if n = 0 then h else EL (n - 1) t`,
  ("@binding:lists.ml:576:4:EL_CONS:0", {miz|!(n:num) (h:A) (t:(A)list).
    (EL:num->(A)list->A) (n:num)
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
    (if (n:num) = 0
     then (h:A)
     else (EL:num->(A)list->A) ((n:num) - 1) (t:(A)list)) [1]
proof
  !(h:A) (t:(A)list).
      (EL:num->(A)list->A) 0
      ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
      (if 0 = 0
       then (h:A)
       else (EL:num->(A)list->A) (0 - 1) (t:(A)list)) [2]
    by REWRITE_TAC [EL; HD; TL; NOT_SUC; SUC_SUB1];
  !(n:num).
      (!(h:A) (t:(A)list).
           (EL:num->(A)list->A) (n:num)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
           (if (n:num) = 0
            then (h:A)
            else (EL:num->(A)list->A) ((n:num) - 1) (t:(A)list)))
      ==> (!(h:A) (t:(A)list).
               (EL:num->(A)list->A) ((SUC:num->num) (n:num))
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
               (if (SUC:num->num) (n:num) = 0
                then (h:A)
                else (EL:num->(A)list->A) ((SUC:num->num) (n:num) - 1)
                     (t:(A)list))) [3]
  proof
    let n be num;
    assume !(h:A) (t:(A)list).
               (EL:num->(A)list->A) (n:num)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
               (if (n:num) = 0
                then (h:A)
                else (EL:num->(A)list->A) ((n:num) - 1) (t:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [EL; HD; TL; NOT_SUC; SUC_SUB1]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LAST_EL = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> LAST l = EL (LENGTH l - 1) l`,
  ("@binding:lists.ml:580:4:LAST_EL:0", {miz|!(l:(A)list).
    ~((l:(A)list) = [])
    ==> (LAST:(A)list->A) (l:(A)list) =
        (EL:num->(A)list->A) ((LENGTH:(A)list->num) (l:(A)list) - 1)
        (l:(A)list) [1]
proof
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))))
   ((((=) :A->A->bool) ((LAST :(A)list->A) (NIL :(A)list)))
    (((EL :num->(A)list->A)
      ((((-) :num->num->num) ((LENGTH :(A)list->num) (NIL :(A)list)))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     (NIL :(A)list)))) [2] by REWRITE_TAC [LAST; LENGTH; SUC_SUB1];
  !(h:A) (t:(A)list).
      (~((t:(A)list) = [])
       ==> (LAST:(A)list->A) (t:(A)list) =
           (EL:num->(A)list->A) ((LENGTH:(A)list->num) (t:(A)list) - 1)
           (t:(A)list))
      ==> ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [])
      ==> (LAST:(A)list->A)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
          (EL:num->(A)list->A)
          ((LENGTH:(A)list->num)
           ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) -
           1)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume ~((t:(A)list) = [])
           ==> (LAST:(A)list->A) (t:(A)list) =
               (EL:num->(A)list->A)
               ((LENGTH:(A)list->num) (t:(A)list) - 1)
               (t:(A)list) [4];
    ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [])
    ==> (if (t:(A)list) = []
         then (h:A)
         else (LAST:(A)list->A) (t:(A)list)) =
        (EL:num->(A)list->A) ((LENGTH:(A)list->num) (t:(A)list))
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [5]
    proof
      assume ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = []) [6];
      (t:(A)list) = []
      ==> (h:A) =
          (EL:num->(A)list->A) ((LENGTH:(A)list->num) (t:(A)list))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [7]
      proof
        assume (t:(A)list) = [] [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LENGTH; EL; HD; EL_CONS; LENGTH_EQ_NIL]),4,6,8;
      ~((t:(A)list) = [])
      ==> (LAST:(A)list->A) (t:(A)list) =
          (EL:num->(A)list->A) ((LENGTH:(A)list->num) (t:(A)list))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [9]
      proof
        assume ~((t:(A)list) = []) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LENGTH; EL; HD; EL_CONS; LENGTH_EQ_NIL]),4,6,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,6,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LAST; LENGTH; SUC_SUB1]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let HD_APPEND = Miz3_inline.prove
 (`!l m:A list. HD(APPEND l m) = if l = [] then HD m else HD l`,
  ("@binding:lists.ml:586:4:HD_APPEND:0", {miz|!(l:(A)list) (m:(A)list).
    (HD:(A)list->A)
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
    (if (l:(A)list) = []
     then (HD:(A)list->A) (m:(A)list)
     else (HD:(A)list->A) (l:(A)list)) [1]
proof
  (((!) :((A)list->bool)->bool)
   (\(m :(A)list).
    ((((=) :A->A->bool)
      ((HD :(A)list->A)
       (((APPEND :(A)list->(A)list->(A)list) (NIL :(A)list))
        (m :(A)list))))
     ((((COND :bool->A->A->A)
        ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list)))
       ((HD :(A)list->A) (m :(A)list)))
      ((HD :(A)list->A) (NIL :(A)list)))))) [2]
    by REWRITE_TAC [HD; APPEND; NOT_CONS_NIL];
  !(h:A) (t:(A)list).
      (!(m:(A)list).
           (HD:(A)list->A)
           ((APPEND:(A)list->(A)list->(A)list) (t:(A)list) (m:(A)list)) =
           (if (t:(A)list) = []
            then (HD:(A)list->A) (m:(A)list)
            else (HD:(A)list->A) (t:(A)list)))
      ==> (!(m:(A)list).
               (HD:(A)list->A)
               ((APPEND:(A)list->(A)list->(A)list)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (m:(A)list)) =
               (if (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = []
                then (HD:(A)list->A) (m:(A)list)
                else (HD:(A)list->A)
                     ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume !(m:(A)list).
               (HD:(A)list->A)
               ((APPEND:(A)list->(A)list->(A)list) (t:(A)list)
               (m:(A)list)) =
               (if (t:(A)list) = []
                then (HD:(A)list->A) (m:(A)list)
                else (HD:(A)list->A) (t:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [HD; APPEND; NOT_CONS_NIL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let CONS_HD_TL = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> l = CONS (HD l) (TL l)`,
  ("@binding:lists.ml:590:4:CONS_HD_TL:0", {miz|!(l:(A)list).
    ~((l:(A)list) = [])
    ==> (l:(A)list) =
        (CONS:A->(A)list->(A)list) ((HD:(A)list->A) (l:(A)list))
        ((TL:(A)list->(A)list) (l:(A)list)) [1]
proof
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(A)list->(A)list->bool) (NIL :(A)list)) (NIL :(A)list))))
   ((((=) :(A)list->(A)list->bool) (NIL :(A)list))
    (((CONS :A->(A)list->(A)list) ((HD :(A)list->A) (NIL :(A)list)))
     ((TL :(A)list->(A)list) (NIL :(A)list))))) [2]
    by REWRITE_TAC [NOT_CONS_NIL; HD; TL];
  !(h:A) (t:(A)list).
      (~((t:(A)list) = [])
       ==> (t:(A)list) =
           (CONS:A->(A)list->(A)list) ((HD:(A)list->A) (t:(A)list))
           ((TL:(A)list->(A)list) (t:(A)list)))
      ==> ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [])
      ==> (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) =
          (CONS:A->(A)list->(A)list)
          ((HD:(A)list->A)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
          ((TL:(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume ~((t:(A)list) = [])
           ==> (t:(A)list) =
               (CONS:A->(A)list->(A)list) ((HD:(A)list->A) (t:(A)list))
               ((TL:(A)list->(A)list) (t:(A)list)) [4];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NOT_CONS_NIL; HD; TL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let EL_MAP = Miz3_inline.prove
 (`!(f:A->B) n l. n < LENGTH l ==> EL n (MAP f l) = f(EL n l)`,
  ("@binding:lists.ml:594:4:EL_MAP:0", {miz|!(f:A->B) (n:num) (l:(A)list).
    (n:num) < (LENGTH:(A)list->num) (l:(A)list)
    ==> (EL:num->(B)list->B) (n:num)
        ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
        (f:A->B) ((EL:num->(A)list->A) (n:num) (l:(A)list)) [1]
proof
  let f be A->B;
  0 < (LENGTH:(A)list->num) []
  ==> (EL:num->(B)list->B) 0
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
      (f:A->B) ((EL:num->(A)list->A) 0 []) [2]
    by ASM_REWRITE_TAC [LENGTH; CONJUNCT1 LT; LT_0; EL; HD; TL; MAP; LT_SUC];
  !(h:A) (t:(A)list).
      (0 < (LENGTH:(A)list->num) (t:(A)list)
       ==> (EL:num->(B)list->B) 0
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
           (f:A->B) ((EL:num->(A)list->A) 0 (t:(A)list)))
      ==> 0 <
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (EL:num->(B)list->B) 0
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (f:A->B)
          ((EL:num->(A)list->A) 0
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume 0 < (LENGTH:(A)list->num) (t:(A)list)
           ==> (EL:num->(B)list->B) 0
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
               (f:A->B) ((EL:num->(A)list->A) 0 (t:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LENGTH; CONJUNCT1 LT; LT_0; EL; HD; TL; MAP; LT_SUC]),4;
  !(l:(A)list).
      0 < (LENGTH:(A)list->num) (l:(A)list)
      ==> (EL:num->(B)list->B) 0
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
          (f:A->B) ((EL:num->(A)list->A) 0 (l:(A)list)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(n:num).
      (!(l:(A)list).
           (n:num) < (LENGTH:(A)list->num) (l:(A)list)
           ==> (EL:num->(B)list->B) (n:num)
               ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
               (f:A->B) ((EL:num->(A)list->A) (n:num) (l:(A)list)))
      ==> (!(l:(A)list).
               (SUC:num->num) (n:num) <
               (LENGTH:(A)list->num) (l:(A)list)
               ==> (EL:num->(B)list->B) ((SUC:num->num) (n:num))
                   ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
                   (l:(A)list)) =
                   (f:A->B)
                   ((EL:num->(A)list->A) ((SUC:num->num) (n:num))
                   (l:(A)list))) [6]
  proof
    let n be num;
    assume !(l:(A)list).
               (n:num) < (LENGTH:(A)list->num) (l:(A)list)
               ==> (EL:num->(B)list->B) (n:num)
                   ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
                   (l:(A)list)) =
                   (f:A->B) ((EL:num->(A)list->A) (n:num) (l:(A)list)) [7];
    (SUC:num->num) (n:num) < (LENGTH:(A)list->num) []
    ==> (EL:num->(B)list->B) ((SUC:num->num) (n:num))
        ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
        (f:A->B) ((EL:num->(A)list->A) ((SUC:num->num) (n:num)) []) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LENGTH; CONJUNCT1 LT; LT_0; EL; HD; TL; MAP; LT_SUC]),7;
    !(h:A) (t:(A)list).
        ((SUC:num->num) (n:num) < (LENGTH:(A)list->num) (t:(A)list)
         ==> (EL:num->(B)list->B) ((SUC:num->num) (n:num))
             ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
             (f:A->B)
             ((EL:num->(A)list->A) ((SUC:num->num) (n:num))
             (t:(A)list)))
        ==> (SUC:num->num) (n:num) <
            (LENGTH:(A)list->num)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        ==> (EL:num->(B)list->B) ((SUC:num->num) (n:num))
            ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
            (f:A->B)
            ((EL:num->(A)list->A) ((SUC:num->num) (n:num))
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [9]
    proof
      let h be A;
      let t be (A)list;
      assume (SUC:num->num) (n:num) < (LENGTH:(A)list->num) (t:(A)list)
             ==> (EL:num->(B)list->B) ((SUC:num->num) (n:num))
                 ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
                 (f:A->B)
                 ((EL:num->(A)list->A) ((SUC:num->num) (n:num))
                 (t:(A)list)) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH; CONJUNCT1 LT; LT_0; EL; HD; TL; MAP; LT_SUC]),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),5,6;
|miz}));;

let MAP_REVERSE = Miz3_inline.prove
 (`!(f:A->B) l. REVERSE(MAP f l) = MAP f (REVERSE l)`,
  ("@binding:lists.ml:599:4:MAP_REVERSE:0", {miz|!(f:A->B) (l:(A)list).
    (REVERSE:(B)list->(B)list)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
    (MAP:(A->B)->(A)list->(B)list) (f:A->B)
    ((REVERSE:(A)list->(A)list) (l:(A)list)) [1]
proof
  let f be A->B;
  (REVERSE:(B)list->(B)list)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
  (MAP:(A->B)->(A)list->(B)list) (f:A->B)
  ((REVERSE:(A)list->(A)list) []) [2]
    by ASM_REWRITE_TAC [MAP; REVERSE; MAP_APPEND];
  !(h:A) (t:(A)list).
      (REVERSE:(B)list->(B)list)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
      (MAP:(A->B)->(A)list->(B)list) (f:A->B)
      ((REVERSE:(A)list->(A)list) (t:(A)list))
      ==> (REVERSE:(B)list->(B)list)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((REVERSE:(A)list->(A)list)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (REVERSE:(B)list->(B)list)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
           (MAP:(A->B)->(A)list->(B)list) (f:A->B)
           ((REVERSE:(A)list->(A)list) (t:(A)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; REVERSE; MAP_APPEND]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let ALL_FILTER = Miz3_inline.prove
 (`!P Q l:A list. ALL P (FILTER Q l) <=> ALL (\x. Q x ==> P x) l`,
  ("@binding:lists.ml:604:4:ALL_FILTER:0", {miz|!(P:A->bool) (Q:A->bool) (l:(A)list).
    (ALL:(A->bool)->(A)list->bool) (P:A->bool)
    ((FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool) (l:(A)list)) =
    (ALL:(A->bool)->(A)list->bool)
    (\(x:A). (Q:A->bool) (x:A) ==> (P:A->bool) (x:A))
    (l:(A)list) [1]
proof
  let P be A->bool;
  let Q be A->bool;
  (ALL:(A->bool)->(A)list->bool) (P:A->bool)
  ((FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool) []) =
  (ALL:(A->bool)->(A)list->bool)
  (\(x:A). (Q:A->bool) (x:A) ==> (P:A->bool) (x:A))
  [] [2] by REWRITE_TAC [ALL; FILTER];
  !(h:A) (t:(A)list).
      (ALL:(A->bool)->(A)list->bool) (P:A->bool)
      ((FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool) (t:(A)list)) =
      (ALL:(A->bool)->(A)list->bool)
      (\(x:A). (Q:A->bool) (x:A) ==> (P:A->bool) (x:A))
      (t:(A)list)
      ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool)
          ((FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (ALL:(A->bool)->(A)list->bool)
          (\(x:A). (Q:A->bool) (x:A) ==> (P:A->bool) (x:A))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL:(A->bool)->(A)list->bool) (P:A->bool)
           ((FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool)
           (t:(A)list)) =
           (ALL:(A->bool)->(A)list->bool)
           (\(x:A). (Q:A->bool) (x:A) ==> (P:A->bool) (x:A))
           (t:(A)list) [4];
    (Q:A->bool) (h:A)
    ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool)
        ((CONS:A->(A)list->(A)list) (h:A)
        ((FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool) (t:(A)list))) =
        (((T:bool) ==> (P:A->bool) (h:A)) /\
         (ALL:(A->bool)->(A)list->bool)
         (\(x:A). (Q:A->bool) (x:A) ==> (P:A->bool) (x:A))
         (t:(A)list)) [5]
    proof
      assume (Q:A->bool) (h:A) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ALL]),4,6;
    ~(Q:A->bool) (h:A)
    ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool)
        ((FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool) (t:(A)list)) =
        (((F:bool) ==> (P:A->bool) (h:A)) /\
         (ALL:(A->bool)->(A)list->bool)
         (\(x:A). (Q:A->bool) (x:A) ==> (P:A->bool) (x:A))
         (t:(A)list)) [7]
    proof
      assume ~(Q:A->bool) (h:A) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ALL]),4,8;
    (ALL:(A->bool)->(A)list->bool) (P:A->bool)
    (if (Q:A->bool) (h:A)
     then (CONS:A->(A)list->(A)list) (h:A)
          ((FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool)
          (t:(A)list))
     else (FILTER:(A->bool)->(A)list->(A)list) (Q:A->bool) (t:(A)list)) =
    (((Q:A->bool) (h:A) ==> (P:A->bool) (h:A)) /\
     (ALL:(A->bool)->(A)list->bool)
     (\(x:A). (Q:A->bool) (x:A) ==> (P:A->bool) (x:A))
     (t:(A)list)) [9] by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; FILTER]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let APPEND_SING = Miz3_inline.prove
 (`!(h:A) t. APPEND [h] t = CONS h t`,
  ("@binding:lists.ml:610:4:APPEND_SING:0", {miz|!(h:A) (t:(A)list).
    (APPEND:(A)list->(A)list->(A)list) [(h:A)] (t:(A)list) =
    (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [1] by REWRITE_TAC [APPEND];
|miz}));;

let MEM_APPEND_DECOMPOSE_LEFT = Miz3_inline.prove
 (`!x:A l. MEM x l <=> ?l1 l2. ~(MEM x l1) /\ l = APPEND l1 (CONS x l2)`,
  ("@binding:lists.ml:614:4:MEM_APPEND_DECOMPOSE_LEFT:0", {miz|!(x:A) (l:(A)list).
    (MEM:A->(A)list->bool) (x:A) (l:(A)list) =
    (?(l1:(A)list) (l2:(A)list).
         ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
         (l:(A)list) =
         (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
         ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [1]
proof
  !(x:A) (l:(A)list).
      (MEM:A->(A)list->bool) (x:A) (l:(A)list)
      ==> (?(l1:(A)list) (l2:(A)list).
               ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
               (l:(A)list) =
               (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
               ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [2]
  proof
    let x be A;
    !(y:A) (l:(A)list).
        ((MEM:A->(A)list->bool) (x:A) (l:(A)list)
         ==> (?(l1:(A)list) (l2:(A)list).
                  ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                  (l:(A)list) =
                  (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                  ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))))
        ==> (x:A) = (y:A) \/ (MEM:A->(A)list->bool) (x:A) (l:(A)list)
        ==> (?(l1:(A)list) (l2:(A)list).
                 ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                 (CONS:A->(A)list->(A)list) (y:A) (l:(A)list) =
                 (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                 ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [3]
    proof
      let y be A;
      let l be (A)list;
      (x:A) = (y:A)
      ==> ((MEM:A->(A)list->bool) (x:A) (l:(A)list)
           ==> (?(l1:(A)list) (l2:(A)list).
                    ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                    (l:(A)list) =
                    (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                    ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))))
      ==> (x:A) = (y:A) \/ (MEM:A->(A)list->bool) (x:A) (l:(A)list)
      ==> (?(l1:(A)list) (l2:(A)list).
               ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
               (CONS:A->(A)list->(A)list) (y:A) (l:(A)list) =
               (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
               ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [4]
      proof
        assume (x:A) = (y:A) [5];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MEM; APPEND]),5;
      ~((x:A) = (y:A))
      ==> ((MEM:A->(A)list->bool) (x:A) (l:(A)list)
           ==> (?(l1:(A)list) (l2:(A)list).
                    ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                    (l:(A)list) =
                    (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                    ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))))
      ==> (x:A) = (y:A) \/ (MEM:A->(A)list->bool) (x:A) (l:(A)list)
      ==> (?(l1:(A)list) (l2:(A)list).
               ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
               (CONS:A->(A)list->(A)list) (y:A) (l:(A)list) =
               (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
               ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [6]
      proof
        assume ~((x:A) = (y:A)) [7];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MEM; APPEND]),7;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x:A = y")),4,6;
    !(a0:A) (a1:(A)list).
        ((MEM:A->(A)list->bool) (x:A) (a1:(A)list)
         ==> (?(l1:(A)list) (l2:(A)list).
                  ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                  (a1:(A)list) =
                  (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                  ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))))
        ==> (x:A) = (a0:A) \/ (MEM:A->(A)list->bool) (x:A) (a1:(A)list)
        ==> (?(l1:(A)list) (l2:(A)list).
                 ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                 (CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list) =
                 (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                 ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:A"; parse_term "l:A list"]),3;
    ((MEM:A->(A)list->bool) (x:A) []
     ==> (?(l1:(A)list) (l2:(A)list).
              ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
              [] =
              (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
              ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list)))) /\
    (!(a0:A) (a1:(A)list).
         ((MEM:A->(A)list->bool) (x:A) (a1:(A)list)
          ==> (?(l1:(A)list) (l2:(A)list).
                   ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                   (a1:(A)list) =
                   (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                   ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))))
         ==> (MEM:A->(A)list->bool) (x:A)
             ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list))
         ==> (?(l1:(A)list) (l2:(A)list).
                  ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                  (CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list) =
                  (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                  ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list)))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM]),8;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),9;
  !(x:A) (l:(A)list).
      ((MEM:A->(A)list->bool) (x:A) (l:(A)list)
       ==> (?(l1:(A)list) (l2:(A)list).
                ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
                (l:(A)list) =
                (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list)))) /\
      ((?(l1:(A)list) (l2:(A)list).
            ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
            (l:(A)list) =
            (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
            ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list)))
       ==> (MEM:A->(A)list->bool) (x:A) (l:(A)list)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; MEM_APPEND; MEM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(p <=> q) <=> (p ==> q) /\\ (q ==> p)")]),10;
|miz}));;

let MEM_APPEND_DECOMPOSE = Miz3_inline.prove
 (`!x:A l. MEM x l <=> ?l1 l2. l = APPEND l1 (CONS x l2)`,
  ("@binding:lists.ml:622:4:MEM_APPEND_DECOMPOSE:0", {miz|!(x:A) (l:(A)list).
    (MEM:A->(A)list->bool) (x:A) (l:(A)list) =
    (?(l1:(A)list) (l2:(A)list).
         (l:(A)list) =
         (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
         ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [1]
proof
  !(x:A) (l:(A)list).
      (?(l1:(A)list) (l2:(A)list).
           ~(MEM:A->(A)list->bool) (x:A) (l1:(A)list) /\
           (l:(A)list) =
           (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
           ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list)))
      ==> (?(l1:(A)list) (l2:(A)list).
               (l:(A)list) =
               (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
               ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [2]
    by MESON_TAC [];
  !(x:A) (l:(A)list).
      (MEM:A->(A)list->bool) (x:A) (l:(A)list)
      ==> (?(l1:(A)list) (l2:(A)list).
               (l:(A)list) =
               (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
               ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MEM_APPEND_DECOMPOSE_LEFT]),2;
  !(x:A) (l:(A)list).
      ((MEM:A->(A)list->bool) (x:A) (l:(A)list)
       ==> (?(l1:(A)list) (l2:(A)list).
                (l:(A)list) =
                (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
                ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list)))) /\
      ((?(l1:(A)list) (l2:(A)list).
            (l:(A)list) =
            (APPEND:(A)list->(A)list->(A)list) (l1:(A)list)
            ((CONS:A->(A)list->(A)list) (x:A) (l2:(A)list)))
       ==> (MEM:A->(A)list->bool) (x:A) (l:(A)list)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; MEM_APPEND; MEM]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(p <=> q) <=> (p ==> q) /\\ (q ==> p)")]),4;
|miz}));;

let PAIRWISE_APPEND = Miz3_inline.prove
 (`!R:A->A->bool l m.
        PAIRWISE R (APPEND l m) <=>
        PAIRWISE R l /\ PAIRWISE R m /\ (!x y. MEM x l /\ MEM y m ==> R x y)`,
  ("@binding:lists.ml:628:4:PAIRWISE_APPEND:0", {miz|!(R:A->A->bool) (l:(A)list) (m:(A)list).
    (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
    ((APPEND:(A)list->(A)list->(A)list) (l:(A)list) (m:(A)list)) =
    ((PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool) (l:(A)list) /\
     (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool) (m:(A)list) /\
     (!(x:A) (y:A).
          (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
          (MEM:A->(A)list->bool) (y:A) (m:(A)list)
          ==> (R:A->A->bool) (x:A) (y:A))) [1]
proof
  let R be A->A->bool;
  !(a0:A) (a1:(A)list).
      (!(m:(A)list).
           (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
           ((APPEND:(A)list->(A)list->(A)list) (a1:(A)list)
           (m:(A)list)) =
           ((PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
            (a1:(A)list) /\
            (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
            (m:(A)list) /\
            (!(x:A) (y:A).
                 (MEM:A->(A)list->bool) (x:A) (a1:(A)list) /\
                 (MEM:A->(A)list->bool) (y:A) (m:(A)list)
                 ==> (R:A->A->bool) (x:A) (y:A))))
      ==> (!(m:(A)list).
               (((!(x:A).
                      (MEM:A->(A)list->bool) (x:A) (a1:(A)list)
                      ==> (R:A->A->bool) (a0:A) (x:A)) /\
                 (!(x:A).
                      (MEM:A->(A)list->bool) (x:A) (m:(A)list)
                      ==> (R:A->A->bool) (a0:A) (x:A))) /\
                (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
                ((APPEND:(A)list->(A)list->(A)list) (a1:(A)list)
                (m:(A)list))) =
               (((!(x:A).
                      (MEM:A->(A)list->bool) (x:A) (a1:(A)list)
                      ==> (R:A->A->bool) (a0:A) (x:A)) /\
                 (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
                 (a1:(A)list)) /\
                (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
                (m:(A)list) /\
                (!(x:A) (y:A).
                     ((x:A) = (a0:A) \/
                      (MEM:A->(A)list->bool) (x:A) (a1:(A)list)) /\
                     (MEM:A->(A)list->bool) (y:A) (m:(A)list)
                     ==> (R:A->A->bool) (x:A) (y:A)))) [2]
    by MESON_TAC [];
  (!(m:(A)list).
       (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
       ((APPEND:(A)list->(A)list->(A)list) [] (m:(A)list)) =
       ((PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool) [] /\
        (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
        (m:(A)list) /\
        (!(x:A) (y:A).
             (MEM:A->(A)list->bool) (x:A) [] /\
             (MEM:A->(A)list->bool) (y:A) (m:(A)list)
             ==> (R:A->A->bool) (x:A) (y:A)))) /\
  (!(a0:A) (a1:(A)list).
       (!(m:(A)list).
            (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
            ((APPEND:(A)list->(A)list->(A)list) (a1:(A)list)
            (m:(A)list)) =
            ((PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
             (a1:(A)list) /\
             (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
             (m:(A)list) /\
             (!(x:A) (y:A).
                  (MEM:A->(A)list->bool) (x:A) (a1:(A)list) /\
                  (MEM:A->(A)list->bool) (y:A) (m:(A)list)
                  ==> (R:A->A->bool) (x:A) (y:A))))
       ==> (!(m:(A)list).
                (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
                ((APPEND:(A)list->(A)list->(A)list)
                 ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list))
                (m:(A)list)) =
                ((PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
                 ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list)) /\
                 (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
                 (m:(A)list) /\
                 (!(x:A) (y:A).
                      (MEM:A->(A)list->bool) (x:A)
                      ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list)) /\
                      (MEM:A->(A)list->bool) (y:A) (m:(A)list)
                      ==> (R:A->A->bool) (x:A) (y:A))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [APPEND; PAIRWISE; MEM; ALL_APPEND; GSYM ALL_MEM]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),3;
|miz}));;

let PAIRWISE_MAP = Miz3_inline.prove
 (`!R f:A->B l.
        PAIRWISE R (MAP f l) <=> PAIRWISE (\x y. R (f x) (f y)) l`,
  ("@binding:lists.ml:636:4:PAIRWISE_MAP:0", {miz|!(R:B->B->bool) (f:A->B) (l:(A)list).
    (PAIRWISE:(B->B->bool)->(B)list->bool) (R:B->B->bool)
    ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (l:(A)list)) =
    (PAIRWISE:(A->A->bool)->(A)list->bool)
    (\(x:A) (y:A). (R:B->B->bool) ((f:A->B) (x:A)) ((f:A->B) (y:A)))
    (l:(A)list) [1]
proof
  let R be B->B->bool;
  let f be A->B;
  (PAIRWISE:(B->B->bool)->(B)list->bool) (R:B->B->bool)
  ((MAP:(A->B)->(A)list->(B)list) (f:A->B) []) =
  (PAIRWISE:(A->A->bool)->(A)list->bool)
  (\(x:A) (y:A). (R:B->B->bool) ((f:A->B) (x:A)) ((f:A->B) (y:A)))
  [] [2] by ASM_REWRITE_TAC [PAIRWISE; MAP; ALL_MAP; o_DEF];
  !(h:A) (t:(A)list).
      (PAIRWISE:(B->B->bool)->(B)list->bool) (R:B->B->bool)
      ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
      (PAIRWISE:(A->A->bool)->(A)list->bool)
      (\(x:A) (y:A). (R:B->B->bool) ((f:A->B) (x:A)) ((f:A->B) (y:A)))
      (t:(A)list)
      ==> (PAIRWISE:(B->B->bool)->(B)list->bool) (R:B->B->bool)
          ((MAP:(A->B)->(A)list->(B)list) (f:A->B)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
          (PAIRWISE:(A->A->bool)->(A)list->bool)
          (\(x:A) (y:A).
               (R:B->B->bool) ((f:A->B) (x:A)) ((f:A->B) (y:A)))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (PAIRWISE:(B->B->bool)->(B)list->bool) (R:B->B->bool)
           ((MAP:(A->B)->(A)list->(B)list) (f:A->B) (t:(A)list)) =
           (PAIRWISE:(A->A->bool)->(A)list->bool)
           (\(x:A) (y:A).
                (R:B->B->bool) ((f:A->B) (x:A)) ((f:A->B) (y:A)))
           (t:(A)list) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PAIRWISE; MAP; ALL_MAP; o_DEF]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let PAIRWISE_IMPLIES = Miz3_inline.prove
 (`!R:A->A->bool R' l.
        PAIRWISE R l /\ (!x y. MEM x l /\ MEM y l /\ R x y ==> R' x y)
        ==> PAIRWISE R' l`,
  ("@binding:lists.ml:642:4:PAIRWISE_IMPLIES:0", {miz|!(R:A->A->bool) (R':A->A->bool) (l:(A)list).
    (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool) (l:(A)list) /\
    (!(x:A) (y:A).
         (MEM:A->(A)list->bool) (x:A) (l:(A)list) /\
         (MEM:A->(A)list->bool) (y:A) (l:(A)list) /\
         (R:A->A->bool) (x:A) (y:A)
         ==> (R':A->A->bool) (x:A) (y:A))
    ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (R':A->A->bool)
        (l:(A)list) [1]
proof
  let R be A->A->bool;
  let R' be A->A->bool;
  !(a0:A) (a1:(A)list).
      ((PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
       (a1:(A)list) /\
       (!(x:A) (y:A).
            (MEM:A->(A)list->bool) (x:A) (a1:(A)list) /\
            (MEM:A->(A)list->bool) (y:A) (a1:(A)list) /\
            (R:A->A->bool) (x:A) (y:A)
            ==> (R':A->A->bool) (x:A) (y:A))
       ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (R':A->A->bool)
           (a1:(A)list))
      ==> ((!(x:A).
                (MEM:A->(A)list->bool) (x:A) (a1:(A)list)
                ==> (R:A->A->bool) (a0:A) (x:A)) /\
           (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
           (a1:(A)list)) /\
          (!(x:A) (y:A).
               ((x:A) = (a0:A) \/
                (MEM:A->(A)list->bool) (x:A) (a1:(A)list)) /\
               ((y:A) = (a0:A) \/
                (MEM:A->(A)list->bool) (y:A) (a1:(A)list)) /\
               (R:A->A->bool) (x:A) (y:A)
               ==> (R':A->A->bool) (x:A) (y:A))
      ==> (!(x:A).
               (MEM:A->(A)list->bool) (x:A) (a1:(A)list)
               ==> (R':A->A->bool) (a0:A) (x:A)) /\
          (PAIRWISE:(A->A->bool)->(A)list->bool) (R':A->A->bool)
          (a1:(A)list) [2] by MESON_TAC [];
  ((PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool) [] /\
   (!(x:A) (y:A).
        (MEM:A->(A)list->bool) (x:A) [] /\
        (MEM:A->(A)list->bool) (y:A) [] /\
        (R:A->A->bool) (x:A) (y:A)
        ==> (R':A->A->bool) (x:A) (y:A))
   ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (R':A->A->bool) []) /\
  (!(a0:A) (a1:(A)list).
       ((PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
        (a1:(A)list) /\
        (!(x:A) (y:A).
             (MEM:A->(A)list->bool) (x:A) (a1:(A)list) /\
             (MEM:A->(A)list->bool) (y:A) (a1:(A)list) /\
             (R:A->A->bool) (x:A) (y:A)
             ==> (R':A->A->bool) (x:A) (y:A))
        ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (R':A->A->bool)
            (a1:(A)list))
       ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
           ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list)) /\
           (!(x:A) (y:A).
                (MEM:A->(A)list->bool) (x:A)
                ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list)) /\
                (MEM:A->(A)list->bool) (y:A)
                ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list)) /\
                (R:A->A->bool) (x:A) (y:A)
                ==> (R':A->A->bool) (x:A) (y:A))
       ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (R':A->A->bool)
           ((CONS:A->(A)list->(A)list) (a0:A) (a1:(A)list))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PAIRWISE; GSYM ALL_MEM; MEM]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),3;
|miz}));;

let PAIRWISE_TRANSITIVE = Miz3_inline.prove
 (`!R x y:A l.
      (!x y z. R x y /\ R y z ==> R x z)
      ==> (PAIRWISE R (CONS x (CONS y l)) <=> R x y /\ PAIRWISE R (CONS y l))`,
  ("@binding:lists.ml:649:4:PAIRWISE_TRANSITIVE:0", {miz|!(R:A->A->bool) (x:A) (y:A) (l:(A)list).
    (!(x':A) (y':A) (z:A).
         (R:A->A->bool) (x':A) (y':A) /\ (R:A->A->bool) (y':A) (z:A)
         ==> (R:A->A->bool) (x':A) (z:A))
    ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
        ((CONS:A->(A)list->(A)list) (x:A)
        ((CONS:A->(A)list->(A)list) (y:A) (l:(A)list))) =
        ((R:A->A->bool) (x:A) (y:A) /\
         (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
         ((CONS:A->(A)list->(A)list) (y:A) (l:(A)list))) [1]
proof
  !(x:A) (y:A) (R:A->A->bool) (l:(A)list).
      (!(x':A) (y':A) (z:A).
           (R:A->A->bool) (x':A) (y':A) /\ (R:A->A->bool) (y':A) (z:A)
           ==> (R:A->A->bool) (x':A) (z:A))
      ==> (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
          ((CONS:A->(A)list->(A)list) (x:A)
          ((CONS:A->(A)list->(A)list) (y:A) (l:(A)list))) =
          ((R:A->A->bool) (x:A) (y:A) /\
           (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
           ((CONS:A->(A)list->(A)list) (y:A) (l:(A)list))) [2]
  proof
    let x y be A;
    let R be A->A->bool;
    let l be (A)list;
    assume !(x:A) (y:A) (z:A).
               (R:A->A->bool) (x:A) (y:A) /\ (R:A->A->bool) (y:A) (z:A)
               ==> (R:A->A->bool) (x:A) (z:A) [3];
    (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool) (l:(A)list)
    ==> (R:A->A->bool) (x:A) (y:A)
    ==> (ALL:(A->bool)->(A)list->bool) ((R:A->A->bool) (y:A))
        (l:(A)list)
    ==> (ALL:(A->bool)->(A)list->bool) ((R:A->A->bool) (x:A))
        (l:(A)list) [4]
    proof
      assume (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool)
             (l:(A)list) [5];
      assume (R:A->A->bool) (x:A) (y:A) [6];
      !(x':A).
          (MEM:A->(A)list->bool) (x':A) (l:(A)list)
          ==> (R:A->A->bool) (y:A) (x':A)
          ==> (R:A->A->bool) (x:A) (x':A) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,6,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] ALL_IMP)),3,6,5,7;
    (R:A->A->bool) (x:A) (y:A) /\
    (PAIRWISE:(A->A->bool)->(A)list->bool) (R:A->A->bool) (l:(A)list)
    ==> (ALL:(A->bool)->(A)list->bool) ((R:A->A->bool) (y:A))
        (l:(A)list)
    ==> (ALL:(A->bool)->(A)list->bool) ((R:A->A->bool) (x:A))
        (l:(A)list) [8] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [PAIRWISE;
  ALL;
  GSYM CONJ_ASSOC;
  TAUT
    (parse_term
       "(p /\\ q /\\ r /\\ s <=> p /\\ r /\\ s) <=>\n                    p /\\ s ==> r ==> q")]),3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LENGTH_LIST_OF_SEQ = Miz3_inline.prove
 (`!s:num->A n. LENGTH(list_of_seq s n) = n`,
  ("@binding:lists.ml:660:4:LENGTH_LIST_OF_SEQ:0", {miz|!(s:num->A) (n:num).
    (LENGTH:(A)list->num)
    ((list_of_seq:(num->A)->num->(A)list) (s:num->A) (n:num)) =
    (n:num) [1]
proof
  let s be num->A;
  (LENGTH:(A)list->num)
  ((list_of_seq:(num->A)->num->(A)list) (s:num->A) 0) =
  0 [2]
    by ASM_REWRITE_TAC [list_of_seq; LENGTH; LENGTH_APPEND; ADD_CLAUSES];
  !(n:num).
      (LENGTH:(A)list->num)
      ((list_of_seq:(num->A)->num->(A)list) (s:num->A) (n:num)) =
      (n:num)
      ==> (LENGTH:(A)list->num)
          ((list_of_seq:(num->A)->num->(A)list) (s:num->A)
          ((SUC:num->num) (n:num))) =
          (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (LENGTH:(A)list->num)
           ((list_of_seq:(num->A)->num->(A)list) (s:num->A) (n:num)) =
           (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [list_of_seq; LENGTH; LENGTH_APPEND; ADD_CLAUSES]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let EL_LIST_OF_SEQ = Miz3_inline.prove
 (`!s:num->A m n. m < n ==> EL m (list_of_seq s n) = s m`,
  ("@binding:lists.ml:665:4:EL_LIST_OF_SEQ:0", {miz|!(s:num->A) (m:num) (n:num).
    (m:num) < (n:num)
    ==> (EL:num->(A)list->A) (m:num)
        ((list_of_seq:(num->A)->num->(A)list) (s:num->A) (n:num)) =
        (s:num->A) (m:num) [1]
proof
  let s be num->A;
  !(m:num).
      (m:num) < 0
      ==> (EL:num->(A)list->A) (m:num)
          ((list_of_seq:(num->A)->num->(A)list) (s:num->A) 0) =
          (s:num->A) (m:num) [2]
    by REWRITE_TAC [list_of_seq; LT; EL_APPEND; LENGTH_LIST_OF_SEQ];
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (EL:num->(A)list->A) (m:num)
               ((list_of_seq:(num->A)->num->(A)list) (s:num->A)
               (n:num)) =
               (s:num->A) (m:num))
      ==> (!(m:num).
               (m:num) < (SUC:num->num) (n:num)
               ==> (EL:num->(A)list->A) (m:num)
                   ((list_of_seq:(num->A)->num->(A)list) (s:num->A)
                   ((SUC:num->num) (n:num))) =
                   (s:num->A) (m:num)) [3]
  proof
    let n be num;
    assume !(m:num).
               (m:num) < (n:num)
               ==> (EL:num->(A)list->A) (m:num)
                   ((list_of_seq:(num->A)->num->(A)list) (s:num->A)
                   (n:num)) =
                   (s:num->A) (m:num) [4];
    !(m:num).
        (m:num) = (n:num)
        ==> (if (m:num) < (n:num)
             then (EL:num->(A)list->A) (m:num)
                  ((list_of_seq:(num->A)->num->(A)list) (s:num->A)
                  (n:num))
             else (EL:num->(A)list->A) ((m:num) - (n:num))
                  [(s:num->A) (n:num)]) =
            (s:num->A) (m:num) [5]
    proof
      let m be num;
      assume (m:num) = (n:num) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SUB_REFL; EL; HD; LT_REFL]),4,6;
    !(m:num).
        (m:num) < (n:num)
        ==> (if (m:num) < (n:num)
             then (EL:num->(A)list->A) (m:num)
                  ((list_of_seq:(num->A)->num->(A)list) (s:num->A)
                  (n:num))
             else (EL:num->(A)list->A) ((m:num) - (n:num))
                  [(s:num->A) (n:num)]) =
            (s:num->A) (m:num) [7]
    proof
      let m be num;
      assume (m:num) < (n:num) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SUB_REFL; EL; HD; LT_REFL]),4,8;
    !(m:num).
        (m:num) = (n:num) \/ (m:num) < (n:num)
        ==> (if (m:num) < (n:num)
             then (EL:num->(A)list->A) (m:num)
                  ((list_of_seq:(num->A)->num->(A)list) (s:num->A)
                  (n:num))
             else (EL:num->(A)list->A) ((m:num) - (n:num))
                  [(s:num->A) (n:num)]) =
            (s:num->A) (m:num) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (REPEAT STRIP_TAC),4,5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [list_of_seq; LT; EL_APPEND; LENGTH_LIST_OF_SEQ]),4,9;
  !(n:num) (m:num).
      (m:num) < (n:num)
      ==> (EL:num->(A)list->A) (m:num)
          ((list_of_seq:(num->A)->num->(A)list) (s:num->A) (n:num)) =
          (s:num->A) (m:num) [10]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),10;
|miz}));;

let LIST_OF_SEQ_EQ_NIL = Miz3_inline.prove
 (`!s:num->A n. list_of_seq s n = [] <=> n = 0`,
  ("@binding:lists.ml:672:4:LIST_OF_SEQ_EQ_NIL:0", {miz|!(s:num->A) (n:num).
    ((list_of_seq:(num->A)->num->(A)list) (s:num->A) (n:num) = []) =
    (n:num) =
    0 [1] by REWRITE_TAC [GSYM LENGTH_EQ_NIL; LENGTH_LIST_OF_SEQ; LENGTH];
|miz}));;

let LIST_OF_SEQ_EQ_SELF = Miz3_inline.prove
 (`!l:A list. list_of_seq (\i. EL i l) (LENGTH l) = l`,
  ("@binding:lists.ml:676:4:LIST_OF_SEQ_EQ_SELF:0", {miz|!(l:(A)list).
    (list_of_seq:(num->A)->num->(A)list)
    (\(i:num). (EL:num->(A)list->A) (i:num) (l:(A)list))
    ((LENGTH:(A)list->num) (l:(A)list)) =
    (l:(A)list) [1] by SIMP_TAC [LIST_EQ; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ];
|miz}));;

let LENGTH_EQ_LIST_OF_SEQ = Miz3_inline.prove
 (`!(l:A list) n. LENGTH l = n <=> l = list_of_seq (\i. EL i l) n`,
  ("@binding:lists.ml:680:4:LENGTH_EQ_LIST_OF_SEQ:0", {miz|!(l:(A)list) (n:num).
    ((LENGTH:(A)list->num) (l:(A)list) = (n:num)) =
    (l:(A)list) =
    (list_of_seq:(num->A)->num->(A)list)
    (\(i:num). (EL:num->(A)list->A) (i:num) (l:(A)list))
    (n:num) [1] by MESON_TAC [LIST_OF_SEQ_EQ_SELF; LENGTH_LIST_OF_SEQ];
|miz}));;

let MAP_LIST_OF_SEQ = Miz3_inline.prove
 (`!f (g:A->B) n. MAP g (list_of_seq f n) = list_of_seq (g o f) n`,
  ("@binding:lists.ml:684:4:MAP_LIST_OF_SEQ:0", {miz|!(f:num->A) (g:A->B) (n:num).
    (MAP:(A->B)->(A)list->(B)list) (g:A->B)
    ((list_of_seq:(num->A)->num->(A)list) (f:num->A) (n:num)) =
    (list_of_seq:(num->B)->num->(B)list) ((g:A->B) o (f:num->A))
    (n:num) [1]
proof
  let f be num->A;
  let g be A->B;
  (MAP:(A->B)->(A)list->(B)list) (g:A->B)
  ((list_of_seq:(num->A)->num->(A)list) (f:num->A) 0) =
  (list_of_seq:(num->B)->num->(B)list) ((g:A->B) o (f:num->A)) 0 [2]
    by ASM_REWRITE_TAC [MAP; list_of_seq; MAP_APPEND; o_THM];
  !(n:num).
      (MAP:(A->B)->(A)list->(B)list) (g:A->B)
      ((list_of_seq:(num->A)->num->(A)list) (f:num->A) (n:num)) =
      (list_of_seq:(num->B)->num->(B)list) ((g:A->B) o (f:num->A))
      (n:num)
      ==> (MAP:(A->B)->(A)list->(B)list) (g:A->B)
          ((list_of_seq:(num->A)->num->(A)list) (f:num->A)
          ((SUC:num->num) (n:num))) =
          (list_of_seq:(num->B)->num->(B)list) ((g:A->B) o (f:num->A))
          ((SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (MAP:(A->B)->(A)list->(B)list) (g:A->B)
           ((list_of_seq:(num->A)->num->(A)list) (f:num->A) (n:num)) =
           (list_of_seq:(num->B)->num->(B)list) ((g:A->B) o (f:num->A))
           (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [MAP; list_of_seq; MAP_APPEND; o_THM]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let LIST_OF_SEQ = Miz3_inline.prove
 (`(!(f:num->A). list_of_seq f 0 = []) /\
   (!(f:num->A) n.
        list_of_seq f (SUC n) = CONS (f 0) (list_of_seq (f o SUC) n))`,
  ("@binding:lists.ml:689:4:LIST_OF_SEQ:0", {miz|(!(f:num->A). (list_of_seq:(num->A)->num->(A)list) (f:num->A) 0 = []) /\
(!(f:num->A) (n:num).
     (list_of_seq:(num->A)->num->(A)list) (f:num->A)
     ((SUC:num->num) (n:num)) =
     (CONS:A->(A)list->(A)list) ((f:num->A) 0)
     ((list_of_seq:(num->A)->num->(A)list)
      ((f:num->A) o (SUC:num->num))
     (n:num))) [1]
proof
  !(f:num->A) (n:num).
      (list_of_seq:(num->A)->num->(A)list) (f:num->A)
      ((SUC:num->num) (n:num)) =
      (CONS:A->(A)list->(A)list) ((f:num->A) 0)
      ((list_of_seq:(num->A)->num->(A)list)
       ((f:num->A) o (SUC:num->num))
      (n:num)) [2]
  proof
    let f be num->A;
    let n be num;
    0 < (SUC:num->num) (n:num)
    ==> (EL:num->(A)list->A) 0
        ((list_of_seq:(num->A)->num->(A)list) (f:num->A)
        ((SUC:num->num) (n:num))) =
        (if 0 = 0
         then (f:num->A) 0
         else (EL:num->(A)list->A) (0 - 1)
              ((list_of_seq:(num->A)->num->(A)list)
               ((f:num->A) o (SUC:num->num))
              (n:num))) [3] by ASM_SIMP_TAC [NOT_SUC; EL_LIST_OF_SEQ];
    !(n':num).
        ((n':num) < (SUC:num->num) (n:num)
         ==> (EL:num->(A)list->A) (n':num)
             ((list_of_seq:(num->A)->num->(A)list) (f:num->A)
             ((SUC:num->num) (n:num))) =
             (if (n':num) = 0
              then (f:num->A) 0
              else (EL:num->(A)list->A) ((n':num) - 1)
                   ((list_of_seq:(num->A)->num->(A)list)
                    ((f:num->A) o (SUC:num->num))
                   (n:num))))
        ==> (SUC:num->num) (n':num) < (SUC:num->num) (n:num)
        ==> (EL:num->(A)list->A) ((SUC:num->num) (n':num))
            ((list_of_seq:(num->A)->num->(A)list) (f:num->A)
            ((SUC:num->num) (n:num))) =
            (if (SUC:num->num) (n':num) = 0
             then (f:num->A) 0
             else (EL:num->(A)list->A) ((SUC:num->num) (n':num) - 1)
                  ((list_of_seq:(num->A)->num->(A)list)
                   ((f:num->A) o (SUC:num->num))
                  (n:num))) [4]
    proof
      let n' be num;
      assume (n':num) < (SUC:num->num) (n:num)
             ==> (EL:num->(A)list->A) (n':num)
                 ((list_of_seq:(num->A)->num->(A)list) (f:num->A)
                 ((SUC:num->num) (n:num))) =
                 (if (n':num) = 0
                  then (f:num->A) 0
                  else (EL:num->(A)list->A) ((n':num) - 1)
                       ((list_of_seq:(num->A)->num->(A)list)
                        ((f:num->A) o (SUC:num->num))
                       (n:num))) [5];
      (SUC:num->num) (n':num) < (SUC:num->num) (n:num)
      ==> (f:num->A) ((SUC:num->num) (n':num)) =
          (EL:num->(A)list->A) ((SUC:num->num) (n':num) - 1)
          ((list_of_seq:(num->A)->num->(A)list)
           ((f:num->A) o (SUC:num->num))
          (n:num)) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LT_SUC; SUC_SUB1; EL_LIST_OF_SEQ; o_THM]),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [NOT_SUC; EL_LIST_OF_SEQ]),5,6;
    !(n':num).
        (n':num) < (SUC:num->num) (n:num)
        ==> (EL:num->(A)list->A) (n':num)
            ((list_of_seq:(num->A)->num->(A)list) (f:num->A)
            ((SUC:num->num) (n:num))) =
            (if (n':num) = 0
             then (f:num->A) 0
             else (EL:num->(A)list->A) ((n':num) - 1)
                  ((list_of_seq:(num->A)->num->(A)list)
                   ((f:num->A) o (SUC:num->num))
                  (n:num))) [7]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LIST_EQ; LENGTH_LIST_OF_SEQ; LENGTH; EL_CONS]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJUNCT1 list_of_seq]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Syntax.                                                                   *)
(* ------------------------------------------------------------------------- *)

let mk_cons h t =
  try let cons = mk_const("CONS",[type_of h,aty]) in
      mk_comb(mk_comb(cons,h),t)
  with Failure _ -> failwith "mk_cons";;

let mk_list (tms,ty) =
  try let nil = mk_const("NIL",[ty,aty]) in
      if tms = [] then nil else
      let cons = mk_const("CONS",[ty,aty]) in
      itlist (mk_binop cons) tms nil
  with Failure _ -> failwith "mk_list";;

let mk_flist tms =
  try mk_list(tms,type_of(hd tms))
  with Failure _ -> failwith "mk_flist";;

(* ------------------------------------------------------------------------- *)
(* Extra monotonicity theorems for inductive definitions.                    *)
(* ------------------------------------------------------------------------- *)

let MONO_ALL = Miz3_inline.prove
 (`(!x:A. P x ==> Q x) ==> ALL P l ==> ALL Q l`,
  ("@binding:lists.ml:722:4:MONO_ALL:0", {miz|parameter P Q be A->bool;
parameter l be (A)list;
(!(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
==> (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list)
==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (l:(A)list) [1]
proof
  assume !(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A) [2];
  (ALL:(A->bool)->(A)list->bool) (P:A->bool) []
  ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) [] [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL]),2;
  !(h:A) (t:(A)list).
      ((ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
       ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list))
      ==> (ALL:(A->bool)->(A)list->bool) (P:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
      ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) [4]
  proof
    let h be A;
    let t be (A)list;
    assume (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
           ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [5];
    (P:A->bool) (h:A) /\
    (ALL:(A->bool)->(A)list->bool) (P:A->bool) (t:(A)list)
    ==> (Q:A->bool) (h:A) /\
        (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (t:(A)list) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),2,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ALL]),2,5,6;
  !(l:(A)list).
      (ALL:(A->bool)->(A)list->bool) (P:A->bool) (l:(A)list)
      ==> (ALL:(A->bool)->(A)list->bool) (Q:A->bool) (l:(A)list) [7]
    by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),2,3,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "l:A list"), (parse_term "l:A list"))),2,7;
|miz}));;

let MONO_ALL2 = Miz3_inline.prove
 (`(!x y. (P:A->B->bool) x y ==> Q x y) ==> ALL2 P l l' ==> ALL2 Q l l'`,
  ("@binding:lists.ml:727:4:MONO_ALL2:0", {miz|parameter P Q be A->B->bool;
parameter l be (A)list;
parameter l' be (B)list;
(!(x:A) (y:B).
     (P:A->B->bool) (x:A) (y:B) ==> (Q:A->B->bool) (x:A) (y:B))
==> (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
    (l:(A)list)
    (l':(B)list)
==> (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
    (l:(A)list)
    (l':(B)list) [1]
proof
  assume !(x:A) (y:B).
             (P:A->B->bool) (x:A) (y:B) ==> (Q:A->B->bool) (x:A) (y:B) [2];
  !(l':(B)list).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool) []
      (l':(B)list)
      ==> (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool) []
          (l':(B)list) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ALL2_DEF]),2;
  !(h:A) (t:(A)list).
      (!(l':(B)list).
           (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
           (t:(A)list)
           (l':(B)list)
           ==> (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (Q:A->B->bool)
               (t:(A)list)
               (l':(B)list))
      ==> (!(l':(B)list).
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (P:A->B->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (l':(B)list)
               ==> (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                   (Q:A->B->bool)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   (l':(B)list)) [4]
  proof
    let h be A;
    let t be (A)list;
    assume !(l':(B)list).
               (ALL2:(A->B->bool)->(A)list->(B)list->bool)
               (P:A->B->bool)
               (t:(A)list)
               (l':(B)list)
               ==> (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                   (Q:A->B->bool)
                   (t:(A)list)
                   (l':(B)list) [5];
    !(l':(B)list).
        (if (l':(B)list) = []
         then (F:bool)
         else (P:A->B->bool) (h:A) ((HD:(B)list->B) (l':(B)list)) /\
              (ALL2:(A->B->bool)->(A)list->(B)list->bool)
              (P:A->B->bool)
              (t:(A)list)
              ((TL:(B)list->(B)list) (l':(B)list)))
        ==> (if (l':(B)list) = []
             then (F:bool)
             else (Q:A->B->bool) (h:A) ((HD:(B)list->B) (l':(B)list)) /\
                  (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                  (Q:A->B->bool)
                  (t:(A)list)
                  ((TL:(B)list->(B)list) (l':(B)list))) [6]
    proof
      let l' be (B)list;
      (l':(B)list) = []
      ==> (F:bool)
      ==> (if (T:bool)
           then (F:bool)
           else (Q:A->B->bool) (h:A) ((HD:(B)list->B) (l':(B)list)) /\
                (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                (Q:A->B->bool)
                (t:(A)list)
                ((TL:(B)list->(B)list) (l':(B)list))) [7]
      proof
        assume (l':(B)list) = [] [8];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC []),2,5,8;
      ~((l':(B)list) = [])
      ==> (P:A->B->bool) (h:A) ((HD:(B)list->B) (l':(B)list)) /\
          (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
          (t:(A)list)
          ((TL:(B)list->(B)list) (l':(B)list))
      ==> (if (F:bool)
           then (F:bool)
           else (Q:A->B->bool) (h:A) ((HD:(B)list->B) (l':(B)list)) /\
                (ALL2:(A->B->bool)->(A)list->(B)list->bool)
                (Q:A->B->bool)
                (t:(A)list)
                ((TL:(B)list->(B)list) (l':(B)list))) [9]
      proof
        assume ~((l':(B)list) = []) [10];
        (P:A->B->bool) (h:A) ((HD:(B)list->B) (l':(B)list)) /\
        (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
        (t:(A)list)
        ((TL:(B)list->(B)list) (l':(B)list))
        ==> (Q:A->B->bool) (h:A) ((HD:(B)list->B) (l':(B)list)) /\
            (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
            (t:(A)list)
            ((TL:(B)list->(B)list) (l':(B)list)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),2,5,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC []),2,5,10,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),2,5,7,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL2_DEF]),2,5,6;
  !(l:(A)list) (l':(B)list).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
      (l:(A)list)
      (l':(B)list)
      ==> (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
          (l:(A)list)
          (l':(B)list) [12]
    by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),2,3,4;
  !(l':(B)list).
      (ALL2:(A->B->bool)->(A)list->(B)list->bool) (P:A->B->bool)
      (l:(A)list)
      (l':(B)list)
      ==> (ALL2:(A->B->bool)->(A)list->(B)list->bool) (Q:A->B->bool)
          (l:(A)list)
          (l':(B)list) [13]
    by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "l:A list"), (parse_term "l:A list"))),2,12;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "l':B list"), (parse_term "l':B list"))),2,13;
|miz}));;

monotonicity_theorems := [MONO_ALL; MONO_ALL2] @ !monotonicity_theorems;;

(* ------------------------------------------------------------------------- *)
(* Apply a conversion down a list.                                           *)
(* ------------------------------------------------------------------------- *)

let rec LIST_CONV conv tm =
  if is_cons tm then
    COMB2_CONV (RAND_CONV conv) (LIST_CONV conv) tm
  else if fst(dest_const tm) = "NIL" then REFL tm
  else failwith "LIST_CONV";;

(* ------------------------------------------------------------------------- *)
(* Some relatively efficient and tail-recursive (though very long and        *)
(* explicit) evaluation conversions for a subset of the list operations.     *)
(* ------------------------------------------------------------------------- *)

let LENGTH_CONV:conv =
  let pthc = prove
   (`LENGTH(t:A list) = LENGTH t + 0 /\
     LENGTH([]:A list) + n = n /\
     LENGTH(CONS (h:A) t) + n = LENGTH t + SUC n`,
    REWRITE_TAC[LENGTH; ADD_CLAUSES]) in
  let pths = CONJUNCTS pthc
  and avars = sort (<) (frees(concl pthc)) in
  fun tm ->
    match tm with
      Comb(Const("LENGTH",_),ltm) when is_list ltm ->
        let tyin = [hd(snd(dest_type(type_of ltm))),aty] in
        let [h_tm;n_tm;t_tm] = map (inst tyin) avars
        and [pth_init;pth_base;pth_step] = map (INST_TYPE tyin) pths in
        let rec conv th =
          let altm,ntm = dest_comb(rand(concl th)) in
          let ltm = rand(rand altm) in
          if is_cons ltm then
            let htm,ttm = dest_cons ltm in
            let th1 = INST [htm,h_tm; ttm,t_tm; ntm,n_tm] pth_step in
            let ftm,stm = dest_comb(rand(concl th1)) in
            let th2 = TRANS th1 (AP_TERM ftm (NUM_SUC_CONV stm)) in
            conv (TRANS th th2)
          else
            TRANS th (INST [ntm,n_tm] pth_base) in
         (try conv (INST [rand tm,t_tm] pth_init)
          with Failure _ -> failwith "LENGTH_CONV")
    | _ -> failwith "LENGTH_CONV";;

let EL_CONV:conv =
  let pthc = prove
    (`EL 0 (CONS (h:A) t) = h /\
      (n = SUC m ==> EL n (CONS h t) = EL m t)`,
    SIMP_TAC[EL; HD; TL]) in
  let pths = map UNDISCH_ALL (CONJUNCTS pthc)
  and avars = sort (<) (frees(concl pthc)) in
  fun tm ->
    match tm with
      Comb(Comb(Const("EL",_),ntm),ltm) when is_list ltm ->
        let tyin = [hd(snd(dest_type(type_of ltm))),aty] in
        let [h_tm;m_tm;n_tm;t_tm] = map (inst tyin) avars
        and [pth_base;pth_step] = map (INST_TYPE tyin) pths in
        let rec conv th =
          let entm,ltm = dest_comb(rand(concl th)) in
          let htm,ttm = dest_cons ltm in
          let etm,ntm = dest_comb entm in
          let n = dest_numeral ntm in
          if n =/ num_0 then
            TRANS th (INST [htm,h_tm; ttm,t_tm] pth_base)
          else
            let th1 = num_CONV ntm in
            let th2 = INST [ntm,n_tm; rand(rand(concl th1)),m_tm;
                            htm,h_tm; ttm,t_tm] pth_step in
            let th3 = TRANS th (PROVE_HYP th1 th2) in
            conv th3 in
        (try conv(REFL tm) with Failure _ -> failwith "EL_CONV")
    | _ -> failwith "EL_CONV";;

let REVERSE_CONV:conv =
  let pthc = prove
   (`l:A list = APPEND l [] /\
     APPEND (REVERSE []) l:A list = l /\
     APPEND (REVERSE (CONS h t)) l = APPEND (REVERSE t) (CONS h l)`,
    SIMP_TAC[APPEND; APPEND_NIL; REVERSE; GSYM APPEND_ASSOC]) in
  let pths = map UNDISCH_ALL (CONJUNCTS pthc)
  and avars = sort (<) (frees(concl pthc)) in
  fun tm ->
    match tm with
      Comb(Const("REVERSE",_),ltm) ->
        let tyin = [hd(snd(dest_type(type_of ltm))),aty] in
        let [h_tm;l_tm;t_tm] = map (inst tyin) avars
        and [pth_init;pth_base;pth_step] = map (INST_TYPE tyin) pths in
        let rec conv th =
          let ahtm,ltm = dest_comb(rand(concl th)) in
          let httm = rand(rand ahtm) in
          if is_cons httm then
            let htm,ttm = dest_cons httm in
            let th1 = INST [htm,h_tm; ltm,l_tm; ttm,t_tm] pth_step in
            conv (TRANS th th1)
          else
            TRANS th (INST [ltm,l_tm] pth_base) in
         (try conv (INST [tm,l_tm] pth_init)
          with Failure _ -> failwith "REVERSE_CONV")
    | _ -> failwith "REVERSE_CONV";;

let LIST_OF_SEQ_CONV:conv =
  let pthc = prove
   (`l:A list = APPEND l [] /\
     APPEND (list_of_seq f 0) l:A list = l /\
     (n = SUC m
      ==> APPEND (list_of_seq f n) l =
          APPEND (list_of_seq f m) (CONS (f m) l))`,
    SIMP_TAC[APPEND; APPEND_NIL; list_of_seq; GSYM APPEND_ASSOC]) in
  let pths = map UNDISCH_ALL (CONJUNCTS pthc)
  and avars = sort (<) (frees(concl pthc)) in
  fun tm ->
    match tm with
      Comb(Comb(Const("list_of_seq",_),ftm),ntm) ->
        let tyin = [snd(dest_fun_ty (type_of ftm)),aty] in
        let [f_tm;l_tm;m_tm;n_tm] = map (inst tyin) avars
        and [pth_init;pth_base;pth_step] = map (INST_TYPE tyin) pths
        and bflag = is_abs ftm in
        let rec conv th =
          let nftm,ltm = dest_comb(rand(concl th)) in
          let lftm,ntm = dest_comb (rand nftm) in
          let ftm = rand lftm in
          let n = dest_numeral ntm in
          if n =/ num_0 then
            TRANS th (INST [ftm,f_tm; ltm,l_tm] pth_base)
          else
            let th1 = num_CONV ntm in
            let th2 = INST [ntm,n_tm; rand(rand(concl th1)),m_tm;
                            ftm,f_tm; ltm,l_tm] pth_step in
            let th3 = TRANS th (PROVE_HYP th1 th2) in
            let th4 = if not bflag then th3 else
              let jtm,ctxtm = dest_comb(rand(concl th3)) in
              let cttm,xtm = dest_comb ctxtm in
              let ctm,ttm = dest_comb cttm in
              TRANS th3
                (AP_TERM jtm (AP_THM (AP_TERM ctm (BETA_CONV ttm)) xtm)) in
            conv th4 in
        (try conv (INST [tm,l_tm] pth_init)
         with Failure _ -> failwith "LIST_OF_SEQ_CONV")
    | _ -> failwith "LIST_OF_SEQ_CONV";;

(* ------------------------------------------------------------------------- *)
(* Type of characters, like the HOL88 "ascii" type, with syntax              *)
(* constructors and equality conversions for chars and strings.              *)
(* ------------------------------------------------------------------------- *)

let char_INDUCT,char_RECURSION = define_type
 "char = ASCII bool bool bool bool bool bool bool bool";;

new_type_abbrev("string",`:char list`);;

let dest_char,mk_char,dest_string,mk_string,CHAR_EQ_CONV,STRING_EQ_CONV =
  let bool_of_term t =
    match t with
      Const("T",_) -> true
    | Const("F",_) -> false
    | _ -> failwith "bool_of_term" in
  let code_of_term t =
    let f,tms = strip_comb t in
    if not(is_const f && fst(dest_const f) = "ASCII")
       || not(length tms = 8) then failwith "code_of_term"
    else
       itlist (fun b f -> if b then 1 + 2 * f else 2 * f)
              (map bool_of_term (rev tms)) 0 in
  let char_of_term = Char.chr o code_of_term in
  let dest_string tm =
    try let tms = dest_list tm in
        if fst(dest_type(hd(snd(dest_type(type_of tm))))) <> "char"
        then fail() else
        let ccs = map (String.make 1 o char_of_term) tms in
        String.escaped (implode ccs)
    with Failure _ -> failwith "dest_string" in
  let mk_bool b =
    let true_tm,false_tm = `T`,`F` in
    if b then true_tm else false_tm in
  let mk_code =
    let ascii_tm = `ASCII` in
    let mk_code c =
      let lis = map (fun i -> mk_bool((c / (1 lsl i)) mod 2 = 1)) (0--7) in
      itlist (fun x y -> mk_comb(y,x)) lis ascii_tm in
    let codes = Array.map mk_code (Array.of_list (0--255)) in
    fun c -> Array.get codes c in
  let mk_char = mk_code o Char.code in
  let mk_string s =
    let ns = map (fun i -> Char.code(String.get s i))
                 (0--(String.length s - 1)) in
    mk_list(map mk_code ns,`:char`) in
  let CHAR_DISTINCTNESS =
    let avars,bvars,cvars =
     [`a0:bool`;`a1:bool`;`a2:bool`;`a3:bool`;`a4:bool`;`a5:bool`;`a6:bool`],
     [`b1:bool`;`b2:bool`;`b3:bool`;`b4:bool`;`b5:bool`;`b6:bool`;`b7:bool`],
     [`c1:bool`;`c2:bool`;`c3:bool`;`c4:bool`;`c5:bool`;`c6:bool`;`c7:bool`] in
    let ASCII_NEQS_FT = (map EQF_INTRO o CONJUNCTS o prove)
     (`~(ASCII F b1 b2 b3 b4 b5 b6 b7 = ASCII T c1 c2 c3 c4 c5 c6 c7) /\
       ~(ASCII a0 F b2 b3 b4 b5 b6 b7 = ASCII a0 T c2 c3 c4 c5 c6 c7) /\
       ~(ASCII a0 a1 F b3 b4 b5 b6 b7 = ASCII a0 a1 T c3 c4 c5 c6 c7) /\
       ~(ASCII a0 a1 a2 F b4 b5 b6 b7 = ASCII a0 a1 a2 T c4 c5 c6 c7) /\
       ~(ASCII a0 a1 a2 a3 F b5 b6 b7 = ASCII a0 a1 a2 a3 T c5 c6 c7) /\
       ~(ASCII a0 a1 a2 a3 a4 F b6 b7 = ASCII a0 a1 a2 a3 a4 T c6 c7) /\
       ~(ASCII a0 a1 a2 a3 a4 a5 F b7 = ASCII a0 a1 a2 a3 a4 a5 T c7) /\
       ~(ASCII a0 a1 a2 a3 a4 a5 a6 F = ASCII a0 a1 a2 a3 a4 a5 a6 T)`,
      REWRITE_TAC[injectivity "char"]) in
    let ASCII_NEQS_TF =
      let ilist = zip bvars cvars @ zip cvars bvars in
      let f = EQF_INTRO o INST ilist o GSYM o EQF_ELIM in
      map f ASCII_NEQS_FT in
    let rec prefix n l =
      if n = 0 then [] else
      match l with
        h::t -> h :: prefix (n-1) t
      | _ -> l in
    let rec findneq n prefix a b =
      match a,b with
        b1::a, b2::b -> if b1 <> b2 then n,rev prefix,bool_of_term b2,a,b else
                        findneq (n+1) (b1 :: prefix) a b
      | _, _ -> fail() in
    fun c1 c2 ->
      let _,a = strip_comb c1
      and _,b = strip_comb c2 in
      let n,p,b,s1,s2 = findneq 0 [] a b in
      let ss1 = funpow n tl bvars
      and ss2 = funpow n tl cvars in
      let pp = prefix n avars in
      let pth = if b then ASCII_NEQS_FT else ASCII_NEQS_TF in
      INST (zip p pp @ zip s1 ss1 @ zip s2 ss2) (el n pth) in
  let STRING_DISTINCTNESS =
    let xtm,xstm = `x:char`,`xs:string`
    and ytm,ystm = `y:char`,`ys:string`
    and niltm = `[]:string` in
    let NIL_EQ_THM = EQT_INTRO (REFL niltm)
    and CONS_EQ_THM,CONS_NEQ_THM = (CONJ_PAIR o prove)
     (`(CONS x xs:string = CONS x ys <=> xs = ys) /\
       ((x = y <=> F) ==> (CONS x xs:string = CONS y ys <=> F))`,
      REWRITE_TAC[CONS_11] THEN MESON_TAC[])
    and NIL_NEQ_CONS,CONS_NEQ_NIL = (CONJ_PAIR o prove)
     (`(NIL:string = CONS x xs <=> F) /\
       (CONS x xs:string = NIL <=> F)`,
      REWRITE_TAC[NOT_CONS_NIL]) in
    let rec STRING_DISTINCTNESS s1 s2 =
      if s1 = niltm
      then if s2 = niltm then NIL_EQ_THM
           else let c2,s2 = rand (rator s2),rand s2 in
                INST [c2,xtm;s2,xstm] NIL_NEQ_CONS
      else let c1,s1 = rand (rator s1),rand s1 in
           if s2 = niltm then INST [c1,xtm;s1,xstm] CONS_NEQ_NIL
           else let c2,s2 = rand (rator s2),rand s2 in
           if c1 = c2
           then let th1 = INST [c1,xtm; s1,xstm; s2,ystm] CONS_EQ_THM
                and th2 = STRING_DISTINCTNESS s1 s2 in
                TRANS th1 th2
           else let ilist = [c1,xtm; c2,ytm; s1,xstm; s2,ystm] in
                let itm = INST ilist CONS_NEQ_THM in
                MP itm (CHAR_DISTINCTNESS c1 c2) in
    STRING_DISTINCTNESS in
  let CHAR_EQ_CONV : conv =
    fun tm ->
      let c1,c2 = dest_eq tm in
      if compare c1 c2 = 0 then EQT_INTRO (REFL c1) else
      CHAR_DISTINCTNESS c1 c2
  and STRING_EQ_CONV tm =
    let ltm,rtm = dest_eq tm in
    if compare ltm rtm = 0 then EQT_INTRO (REFL ltm) else
    STRING_DISTINCTNESS ltm rtm in
  char_of_term,mk_char,dest_string,mk_string,CHAR_EQ_CONV,STRING_EQ_CONV;;

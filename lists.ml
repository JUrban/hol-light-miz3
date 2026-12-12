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
(ALL2 P [] [] <=> true) /\
(ALL2 P (CONS h1 t1) [] <=> false) /\
(ALL2 P [] (CONS h2 t2) <=> false) /\
(ALL2 P (CONS h1 t1) (CONS h2 t2) <=> P h1 h2 /\ ALL2 P t1 t2) by REWRITE_TAC [distinctness "list"; ALL2_DEF; HD; TL];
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
MAP2 f [] [] = [] /\
MAP2 f (CONS h1 t1) (CONS h2 t2) = CONS (f h1 h2) (MAP2 f t1 t2) by REWRITE_TAC [MAP2_DEF; HD; TL];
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
ITLIST2 f [] [] b = b /\
ITLIST2 f (CONS h1 t1) (CONS h2 t2) b = f h1 h2 (ITLIST2 f t1 t2 b) by REWRITE_TAC [ITLIST2_DEF; HD; TL];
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
ZIP ([] :(A)list) ([] :(B)list) = [] /\
ZIP (CONS h1 t1) (CONS h2 t2) = CONS (h1,h2) (ZIP t1 t2) by REWRITE_TAC [ZIP_DEF; HD; TL];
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
  ("@binding:lists.ml:148:4:NOT_CONS_NIL:0", {miz|!(h:A) t. (~(CONS h t = [])) by REWRITE_TAC [distinctness "list"];
|miz}));;

let LAST_CLAUSES = Miz3_inline.prove
 (`(LAST [h:A] = h) /\
   (LAST (CONS h (CONS k t)) = LAST (CONS k t))`,
  ("@binding:lists.ml:152:4:LAST_CLAUSES:0", {miz|parameter h k be A;
parameter t be (A)list;
LAST [h] = h /\ LAST (CONS h (CONS k t)) = LAST (CONS k t) by REWRITE_TAC [LAST; NOT_CONS_NIL];
|miz}));;

let APPEND_NIL = Miz3_inline.prove
 (`!l:A list. APPEND l [] = l`,
  ("@binding:lists.ml:157:4:APPEND_NIL:0", {miz|!(l:(A)list). (APPEND l [] = l)
proof
  set P = (\l:(A)list. APPEND l [] = l);
  (P []) [empty] by SIMP_TAC, APPEND;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let APPEND_ASSOC = Miz3_inline.prove
 (`!(l:A list) m n. APPEND l (APPEND m n) = APPEND (APPEND l m) n`,
  ("@binding:lists.ml:161:4:APPEND_ASSOC:0", {miz|!(l:(A)list) m n. (APPEND l (APPEND m n) = APPEND (APPEND l m) n)
proof
  set P = (\l:(A)list. forall m n. APPEND l (APPEND m n) = APPEND (APPEND l m) n);
  (P []) [empty] by SIMP_TAC, APPEND;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let REVERSE_APPEND = Miz3_inline.prove
 (`!(l:A list) m. REVERSE (APPEND l m) = APPEND (REVERSE m) (REVERSE l)`,
  ("@binding:lists.ml:165:4:REVERSE_APPEND:0", {miz|!(l:(A)list) m. (REVERSE (APPEND l m) = APPEND (REVERSE m) (REVERSE l))
proof
  set P = (\l:(A)list. forall m. REVERSE (APPEND l m) = APPEND (REVERSE m) (REVERSE l));
  (P []) [empty] by SIMP_TAC, APPEND, APPEND_NIL, REVERSE;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, APPEND_ASSOC, REVERSE, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let REVERSE_REVERSE = Miz3_inline.prove
 (`!l:A list. REVERSE(REVERSE l) = l`,
  ("@binding:lists.ml:170:4:REVERSE_REVERSE:0", {miz|!(l:(A)list). (REVERSE (REVERSE l) = l)
proof
  set P = (\l:(A)list. REVERSE (REVERSE l) = l);
  (P []) [empty] by SIMP_TAC, REVERSE;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, REVERSE, REVERSE_APPEND, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let REVERSE_EQ_EMPTY = Miz3_inline.prove
 (`!l:A list. REVERSE l = [] <=> l = []`,
  ("@binding:lists.ml:174:4:REVERSE_EQ_EMPTY:0", {miz|!(l:(A)list). (REVERSE l = [] <=> l = []) by MESON_TAC [REVERSE_REVERSE; REVERSE];
|miz}));;

let CONS_11 = Miz3_inline.prove
 (`!(h1:A) h2 t1 t2. (CONS h1 t1 = CONS h2 t2) <=> (h1 = h2) /\ (t1 = t2)`,
  ("@binding:lists.ml:178:4:CONS_11:0", {miz|!(h1:A) h2 t1 t2. (CONS h1 t1 = CONS h2 t2 <=> h1 = h2 /\ t1 = t2) by REWRITE_TAC [injectivity "list"];
|miz}));;

let list_CASES = Miz3_inline.prove
 (`!l:(A)list. (l = []) \/ ?h t. l = CONS h t`,
  ("@binding:lists.ml:182:4:list_CASES:0", {miz|!(l:(A)list). (l = [] \/ (exists h t. l = CONS h t))
proof
  ([] :(A)list) = ([] :(A)list) \/ (exists h t. ([] :(A)list) = CONS h t) [base] by REWRITE_TAC [CONS_11; NOT_CONS_NIL];
  now [step]
    let h be A;
    let t be (A)list;
    assume t = [] \/ (exists h t'. t = CONS h t') [hyp];
    thus CONS h t = [] \/ (exists h' t'. CONS h t = CONS h' t') by (REWRITE_TAC [CONS_11; NOT_CONS_NIL] THEN MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let LIST_EQ = Miz3_inline.prove
 (`!l1 l2:A list.
        l1 = l2 <=>
        LENGTH l1 = LENGTH l2 /\ !n. n < LENGTH l2 ==> EL n l1 = EL n l2`,
  ("@binding:lists.ml:187:4:LIST_EQ:0", {miz|!(l1:(A)list) l2. (l1 = l2 <=>
LENGTH l1 = LENGTH l2 /\
(forall n. n < LENGTH l2 ==> EL n l1 = EL n l2))
proof
  ([] :(A)list) = ([] :(A)list) <=>
  LENGTH ([] :(A)list) = LENGTH ([] :(A)list) /\
  (forall n.
       n < LENGTH ([] :(A)list)
       ==> EL n ([] :(A)list) = EL n ([] :(A)list)) [branch] by REWRITE_TAC [NOT_CONS_NIL; CONS_11; LENGTH; CONJUNCT1 LT; NOT_SUC];
  now [branch2]
    let h be A;
    let t be (A)list;
    thus ([] :(A)list) = CONS h t <=>
    LENGTH ([] :(A)list) = LENGTH (CONS h t) /\
    (forall n.
         n < LENGTH (CONS h t) ==> EL n ([] :(A)list) = EL n (CONS h t)) by REWRITE_TAC [NOT_CONS_NIL; CONS_11; LENGTH; CONJUNCT1 LT; NOT_SUC];
  end;
  now [branch3]
    let h be A;
    let t be (A)list;
    thus CONS h t = ([] :(A)list) <=>
    LENGTH (CONS h t) = LENGTH ([] :(A)list) /\
    (forall n.
         n < LENGTH ([] :(A)list) ==> EL n (CONS h t) = EL n ([] :(A)list)) by REWRITE_TAC [NOT_CONS_NIL; CONS_11; LENGTH; CONJUNCT1 LT; NOT_SUC];
  end;
  now [branch4]
    let h h' be A;
    let t t' be (A)list;
    assume forall l2.
        t = l2 <=>
        LENGTH t = LENGTH l2 /\
        (forall n. n < LENGTH l2 ==> EL n t = EL n l2) [hyp3];
    assume CONS h t = t' <=>
    LENGTH (CONS h t) = LENGTH t' /\
    (forall n. n < LENGTH t' ==> EL n (CONS h t) = EL n t') [hyp4];
    thus CONS h t = CONS h' t' <=>
    LENGTH (CONS h t) = LENGTH (CONS h' t') /\
    (forall n.
         n < LENGTH (CONS h' t') ==> EL n (CONS h t) = EL n (CONS h' t'))
    proof
      h = h' /\
      LENGTH t = LENGTH t' /\
      (forall n. n < LENGTH t' ==> EL n t = EL n t') <=>
      LENGTH t = LENGTH t' /\
      (0 < SUC (LENGTH t') ==> EL 0 (CONS h t) = EL 0 (CONS h' t')) /\
      (forall n.
           SUC n < SUC (LENGTH t')
           ==> EL (SUC n) (CONS h t) = EL (SUC n) (CONS h' t')) [sufficient3] by REWRITE_TAC [EL; HD; TL; LT_0; LT_SUC; CONJ_ACI];
      h = h' /\
      LENGTH t = LENGTH t' /\
      (forall n. n < LENGTH t' ==> EL n t = EL n t') <=>
      LENGTH t = LENGTH t' /\
      (forall n. n < SUC (LENGTH t') ==> EL n (CONS h t) = EL n (CONS h' t')) [sufficient2] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV)
        [MESON [num_CASES] `(!n. P n) <=> P 0 /\ (!n. P(SUC n))`], hyp3, hyp4, sufficient3;
      h = h' /\ t = t' <=>
      SUC (LENGTH t) = SUC (LENGTH t') /\
      (forall n. n < SUC (LENGTH t') ==> EL n (CONS h t) = EL n (CONS h' t')) [sufficient] by ASM_REWRITE_TAC [SUC_INJ], hyp3, hyp4, sufficient2;
    qed by REWRITE_TAC [NOT_CONS_NIL; CONS_11; LENGTH; CONJUNCT1 LT; NOT_SUC], sufficient;
  end;
qed by REPEAT LIST_INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

let LENGTH_APPEND = Miz3_inline.prove
 (`!(l:A list) m. LENGTH(APPEND l m) = LENGTH l + LENGTH m`,
  ("@binding:lists.ml:198:4:LENGTH_APPEND:0", {miz|!(l:(A)list) m. (LENGTH (APPEND l m) = LENGTH l + LENGTH m)
proof
  set P = (\l:(A)list. forall m. LENGTH (APPEND l m) = LENGTH l + LENGTH m);
  (P []) [empty] by SIMP_TAC, ADD_CLAUSES, APPEND, LENGTH;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ADD_CLAUSES, APPEND, LENGTH, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let MAP_APPEND = Miz3_inline.prove
 (`!f:A->B. !l1 l2. MAP f (APPEND l1 l2) = APPEND (MAP f l1) (MAP f l2)`,
  ("@binding:lists.ml:202:4:MAP_APPEND:0", {miz|!(f:A->B) l1 l2. (MAP f (APPEND l1 l2) = APPEND (MAP f l1) (MAP f l2))
proof
  let f be A->B;
  set P = (\l1:(A)list. forall l2. MAP f (APPEND l1 l2) = APPEND (MAP f l1) (MAP f l2));
  (P []) [empty] by SIMP_TAC, APPEND, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, MAP, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LENGTH_MAP = Miz3_inline.prove
 (`!l. !f:A->B. LENGTH (MAP f l) = LENGTH l`,
  ("@binding:lists.ml:206:4:LENGTH_MAP:0", {miz|!l (f:A->B). (LENGTH (MAP f l) = LENGTH l)
proof
  set P = (\l:(A)list. forall (f :A->B). LENGTH (MAP (f :A->B) l) = LENGTH l);
  (P []) [empty] by SIMP_TAC, LENGTH, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, LENGTH, MAP, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LENGTH_EQ_NIL = Miz3_inline.prove
 (`!l:A list. (LENGTH l = 0) <=> (l = [])`,
  ("@binding:lists.ml:210:4:LENGTH_EQ_NIL:0", {miz|!(l:(A)list). (LENGTH l = 0 <=> l = [])
proof
  set P = (\l:(A)list. LENGTH l = 0 <=> l = []);
  (P []) [empty] by SIMP_TAC, LENGTH;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, LENGTH, NOT_CONS_NIL, NOT_SUC, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LENGTH_EQ_CONS = Miz3_inline.prove
 (`!(l:A list) n. LENGTH l = SUC n <=> ?h t. (l = CONS h t) /\ (LENGTH t = n)`,
  ("@binding:lists.ml:214:4:LENGTH_EQ_CONS:0", {miz|!(l:(A)list) n. (LENGTH l = SUC n <=> (exists h t. l = CONS h t /\ LENGTH t = n))
proof
  forall n.
      LENGTH ([] :(A)list) = SUC n <=>
      (exists h t. ([] :(A)list) = CONS h t /\ LENGTH t = n) [base] by REWRITE_TAC [LENGTH; NOT_SUC; NOT_CONS_NIL];
  now [step]
    let h be A;
    let t be (A)list;
    assume forall n.
        LENGTH t = SUC n <=> (exists h t'. t = CONS h t' /\ LENGTH t' = n) [hyp];
    thus forall n.
        LENGTH (CONS h t) = SUC n <=>
        (exists h' t'. CONS h t = CONS h' t' /\ LENGTH t' = n)
    proof
      forall n.
          SUC (LENGTH t) = SUC n <=>
          (exists h' t'. CONS h t = CONS h' t' /\ LENGTH t' = n) [sufficient] by (ASM_REWRITE_TAC [SUC_INJ; CONS_11] THEN MESON_TAC []), hyp;
    qed by REWRITE_TAC [LENGTH; NOT_SUC; NOT_CONS_NIL], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let LENGTH_REVERSE = Miz3_inline.prove
 (`!l:A list. LENGTH(REVERSE l) = LENGTH l`,
  ("@binding:lists.ml:219:4:LENGTH_REVERSE:0", {miz|!(l:(A)list). (LENGTH (REVERSE l) = LENGTH l)
proof
  set P = (\l:(A)list. LENGTH (REVERSE l) = LENGTH l);
  (P []) [empty] by SIMP_TAC, REVERSE;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ADD_CLAUSES, LENGTH, LENGTH_APPEND, REVERSE, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let MAP_o = Miz3_inline.prove
 (`!f:A->B. !g:B->C. !l. MAP (g o f) l = MAP g (MAP f l)`,
  ("@binding:lists.ml:225:4:MAP_o:0", {miz|!(f:A->B) (g:B->C) l. (MAP (g o f) l = MAP g (MAP f l))
proof
  let f be A->B;
  let g be B->C;
  set P = (\l:(A)list. MAP (g o f) l = MAP g (MAP f l));
  (P []) [empty] by SIMP_TAC, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, MAP, o_THM, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let MAP_EQ = Miz3_inline.prove
 (`!(f:A->B) g l. ALL (\x. f x = g x) l ==> (MAP f l = MAP g l)`,
  ("@binding:lists.ml:230:4:MAP_EQ:0", {miz|!(f:A->B) g l. (ALL (\x. f x = g x) l ==> MAP f l = MAP g l)
proof
  let f be A->B;
  let g be A->B;
  set P = (\l:(A)list. ALL (\x. f x = g x) l ==> MAP f l = MAP g l);
  (P []) [empty] by SIMP_TAC, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, MAP, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let ALL_IMP = Miz3_inline.prove
 (`!P Q l:A list. (!x. MEM x l /\ P x ==> Q x) /\ ALL P l ==> ALL Q l`,
  ("@binding:lists.ml:235:4:ALL_IMP:0", {miz|!(P:A->bool) Q l. ((forall x. MEM x l /\ P x ==> Q x) /\ ALL P l ==> ALL Q l)
proof
  let P be A->bool;
  let Q be A->bool;
  set P = (\l:(A)list. (forall x. MEM x l /\ P x ==> Q x) /\ ALL P l ==> ALL Q l);
  (P []) [empty] by SIMP_TAC, ALL;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, MEM, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let NOT_EX = Miz3_inline.prove
 (`!P l:A list. ~(EX P l) <=> ALL (\x. ~(P x)) l`,
  ("@binding:lists.ml:240:4:NOT_EX:0", {miz|!(P:A->bool) l. (~EX P l <=> ALL (\x. ~P x) l)
proof
  let P be A->bool;
  set P = (\l:(A)list. ~EX P l <=> ALL (\x. ~P x) l);
  (P []) [empty] by SIMP_TAC, ALL, EX;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, DE_MORGAN_THM, EX, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let NOT_ALL = Miz3_inline.prove
 (`!P l:A list. ~(ALL P l) <=> EX (\x. ~(P x)) l`,
  ("@binding:lists.ml:245:4:NOT_ALL:0", {miz|!(P:A->bool) l. (~ALL P l <=> EX (\x. ~P x) l)
proof
  let P be A->bool;
  set P = (\l:(A)list. ~ALL P l <=> EX (\x. ~P x) l);
  (P []) [empty] by SIMP_TAC, ALL, EX;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, DE_MORGAN_THM, EX, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let ALL_MAP = Miz3_inline.prove
 (`!P (f:A->B) l. ALL P (MAP f l) <=> ALL (P o f) l`,
  ("@binding:lists.ml:250:4:ALL_MAP:0", {miz|!P (f:A->B) l. (ALL P (MAP f l) <=> ALL (P o f) l)
proof
  let P be B->bool;
  let f be A->B;
  set P = (\l:(A)list. ALL P (MAP f l) <=> ALL (P o f) l);
  (P []) [empty] by SIMP_TAC, ALL, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, MAP, o_THM, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let ALL_EQ = Miz3_inline.prove
 (`!l:A list.
        ALL R l /\ (!x. R x ==> (P x <=> Q x)) ==> (ALL P l <=> ALL Q l)`,
  ("@binding:lists.ml:255:4:ALL_EQ:0", {miz|parameter R P Q be A->bool;
!l. (ALL R l /\ (forall x. R x ==> (P x <=> Q x)) ==> (ALL P l <=> ALL Q l))
proof
  ALL R [] /\ (forall x. R x ==> (P x <=> Q x))
  ==> (ALL P [] <=> ALL Q []) [base] by REWRITE_TAC [ALL];
  now [step]
    let h be A;
    let t be (A)list;
    assume ALL R t /\ (forall x. R x ==> (P x <=> Q x)) ==> (ALL P t <=> ALL Q t) [hyp];
    thus ALL R (CONS h t) /\ (forall x. R x ==> (P x <=> Q x))
    ==> (ALL P (CONS h t) <=> ALL Q (CONS h t))
    proof
      (R h /\ ALL R t) /\ (forall x. R x ==> (P x <=> Q x))
      ==> (P h /\ ALL P t <=> Q h /\ ALL Q t) [sufficient]
      proof
        assume (R h /\ ALL R t) /\ (forall x. R x ==> (P x <=> Q x)) [hyp2];
        R h [part] by MESON_TAC, hyp2;
        ALL R t [part2] by MESON_TAC, hyp2;
        forall x. R x ==> (P x <=> Q x) [part3] by MESON_TAC, hyp2;
        P h <=> Q h [first] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, part, part2, part3;
        ALL P t <=> ALL Q t [second] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, part, part2, part3;
      qed by BINOP_TAC, hyp, part, part2, part3, first, second;
    qed by REWRITE_TAC [ALL], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let ALL_T = Miz3_inline.prove
 (`!l:A list. ALL (\x. T) l`,
  ("@binding:lists.ml:262:4:ALL_T:0", {miz|!(l:(A)list). (ALL (\x. true) l)
proof
  set P = (\l:(A)list. ALL (\x. true) l);
  (P []) [empty] by SIMP_TAC, ALL;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let MAP_EQ_ALL2 = Miz3_inline.prove
 (`!(f:A->B) l m. ALL2 (\x y. f x = f y) l m ==> MAP f l = MAP f m`,
  ("@binding:lists.ml:266:4:MAP_EQ_ALL2:0", {miz|!(f:A->B) l m. (ALL2 (\x y. f x = f y) l m ==> MAP f l = MAP f m)
proof
  let f be A->B;
  (ALL2 (\x y. f x = f y) [] [] ==> MAP f [] = MAP f []) [branch] by ASM_REWRITE_TAC [MAP; ALL2; CONS_11];
  now [branch2]
    let h be A;
    let t be (A)list;
    thus ALL2 (\x y. f x = f y) [] (CONS h t) ==> MAP f [] = MAP f (CONS h t) by ASM_REWRITE_TAC [MAP; ALL2; CONS_11];
  end;
  now [branch3]
    let h be A;
    let t be (A)list;
    thus (ALL2 (\x y. f x = f y) (CONS h t) [] ==> MAP f (CONS h t) = MAP f []) by ASM_REWRITE_TAC [MAP; ALL2; CONS_11];
  end;
  now [branch4]
    let h h' be A;
    let t t' be (A)list;
    assume forall m. ALL2 (\x y. f x = f y) t m ==> MAP f t = MAP f m [hyp3];
    assume ALL2 (\x y. f x = f y) (CONS h t) t' ==> MAP f (CONS h t) = MAP f t' [hyp4];
    thus ALL2 (\x y. f x = f y) (CONS h t) (CONS h' t')
    ==> MAP f (CONS h t) = MAP f (CONS h' t') by (ASM_REWRITE_TAC [MAP; ALL2; CONS_11] THEN ASM_MESON_TAC []), hyp3, hyp4;
  end;
qed by REPEAT LIST_INDUCT_TAC, branch, branch2, branch3, branch4;
|miz}));;

let ALL2_MAP = Miz3_inline.prove
 (`!P (f:A->B) l. ALL2 P (MAP f l) l <=> ALL (\a. P (f a) a) l`,
  ("@binding:lists.ml:272:4:ALL2_MAP:0", {miz|!(P:B->A->bool) f l. (ALL2 P (MAP f l) l <=> ALL (\a. P (f a) a) l)
proof
  let P be B->A->bool;
  let f be A->B;
  set P = (\l:(A)list. ALL2 P (MAP f l) l <=> ALL (\a. P (f a) a) l);
  (P []) [empty] by SIMP_TAC, ALL, ALL2, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, ALL2, MAP, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let MAP_EQ_DEGEN = Miz3_inline.prove
 (`!l (f:A->A). ALL (\x. f(x) = x) l ==> (MAP f l = l)`,
  ("@binding:lists.ml:277:4:MAP_EQ_DEGEN:0", {miz|!(l:(A)list) f. (ALL (\x. f x = x) l ==> MAP f l = l)
proof
  set P = (\l:(A)list. forall f. ALL (\x. f x = x) l ==> MAP f l = l);
  (P []) [empty] by SIMP_TAC, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, MAP, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let ALL2_AND_RIGHT = Miz3_inline.prove
 (`!l m P Q. ALL2 (\(x:A) (y:B). P x /\ Q x y) l m <=> ALL P l /\ ALL2 Q l m`,
  ("@binding:lists.ml:283:4:ALL2_AND_RIGHT:0", {miz|!(l:(A)list) (m:(B)list) P Q. (ALL2 (\x y. P x /\ Q x y) l m <=> ALL P l /\ ALL2 Q l m)
proof
  forall m P (Q :A->B->bool).
      ALL2 (\x y. P x /\ (Q :A->B->bool) x y) [] m <=>
      ALL P [] /\ ALL2 (Q :A->B->bool) [] m [base]
  proof
    forall m P (Q :A->B->bool).
        ALL2 (\x y. P x /\ (Q :A->B->bool) x y) [] m <=>
        ALL2 (Q :A->B->bool) [] m [sufficient]
    proof
      (forall P (Q :A->B->bool).
          ALL2 (\x y. P x /\ (Q :A->B->bool) x y) [] [] <=>
          ALL2 (Q :A->B->bool) [] []) [base2] by ASM_REWRITE_TAC [ALL; ALL2];
      now [step]
        let h be B;
        let t be (B)list;
        thus forall (P :A->bool) Q.
            ALL2 (\x y. (P :A->bool) x /\ Q x y) [] (CONS h t) <=>
            ALL2 Q [] (CONS h t) by ASM_REWRITE_TAC [ALL; ALL2];
      end;
    qed by LIST_INDUCT_TAC, base2, step;
  qed by ASM_REWRITE_TAC [ALL; ALL2], sufficient;
  now [step2]
    let h be A;
    let t be (A)list;
    assume forall m P (Q :A->B->bool).
        ALL2 (\x y. P x /\ (Q :A->B->bool) x y) t m <=>
        ALL P t /\ ALL2 (Q :A->B->bool) t m [hyp2];
    thus forall m P (Q :A->B->bool).
        ALL2 (\x y. P x /\ (Q :A->B->bool) x y) (CONS h t) m <=>
        ALL P (CONS h t) /\ ALL2 (Q :A->B->bool) (CONS h t) m
    proof
      forall m P (Q :A->B->bool).
          ALL2 (\x y. P x /\ (Q :A->B->bool) x y) (CONS h t) m <=>
          (P h /\ ALL P t) /\ ALL2 (Q :A->B->bool) (CONS h t) m [sufficient2]
      proof
        (forall P (Q :A->B->bool).
            ALL2 (\x y. P x /\ (Q :A->B->bool) x y) (CONS h t) [] <=>
            (P h /\ ALL P t) /\ ALL2 (Q :A->B->bool) (CONS h t) []) [base3] by ASM_REWRITE_TAC [ALL; ALL2];
        now [step3]
          let h' be B;
          let t' be (B)list;
          assume forall P Q.
              ALL2 (\x y. P x /\ Q x y) (CONS h t) t' <=>
              (P h /\ ALL P t) /\ ALL2 Q (CONS h t) t' [hyp3];
          thus forall P Q.
              ALL2 (\x y. P x /\ Q x y) (CONS h t) (CONS h' t') <=>
              (P h /\ ALL P t) /\ ALL2 Q (CONS h t) (CONS h' t') by (ASM_REWRITE_TAC [ALL; ALL2] THEN REWRITE_TAC [CONJ_ACI]), hyp2, hyp3;
        end;
      qed by LIST_INDUCT_TAC, base3, step3;
    qed by ASM_REWRITE_TAC [ALL; ALL2], hyp2, sufficient2;
  end;
qed by LIST_INDUCT_TAC, base, step2;
|miz}));;

let ITLIST_APPEND = Miz3_inline.prove
 (`!(f:A->B->B) a l1 l2.
        ITLIST f (APPEND l1 l2) a = ITLIST f l1 (ITLIST f l2 a)`,
  ("@binding:lists.ml:289:4:ITLIST_APPEND:0", {miz|!(f:A->B->B) a l1 l2. (ITLIST f (APPEND l1 l2) a = ITLIST f l1 (ITLIST f l2 a))
proof
  let f be A->B->B;
  let a be B;
  set P = (\l1:(A)list. forall l2. ITLIST f (APPEND l1 l2) a = ITLIST f l1 (ITLIST f l2 a));
  (P []) [empty] by SIMP_TAC, APPEND, ITLIST;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, ITLIST, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let ITLIST_EXTRA = Miz3_inline.prove
 (`!(f:A->B->B) l. ITLIST f (APPEND l [a]) b = ITLIST f l (f a b)`,
  ("@binding:lists.ml:295:4:ITLIST_EXTRA:0", {miz|parameter a be A;
parameter b be B;
forall f l. ITLIST f (APPEND l [a]) b = ITLIST f l (f a b) by REWRITE_TAC [ITLIST_APPEND; ITLIST];
|miz}));;

let ALL_MP = Miz3_inline.prove
 (`!P Q (l:A list). ALL (\x. P x ==> Q x) l /\ ALL P l ==> ALL Q l`,
  ("@binding:lists.ml:299:4:ALL_MP:0", {miz|!(P:A->bool) Q l. (ALL (\x. P x ==> Q x) l /\ ALL P l ==> ALL Q l)
proof
  let P be A->bool;
  let Q be A->bool;
  set P = (\l:(A)list. ALL (\x. P x ==> Q x) l /\ ALL P l ==> ALL Q l);
  (P []) [empty] by SIMP_TAC, ALL;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let AND_ALL = Miz3_inline.prove
 (`!l:A list. ALL P l /\ ALL Q l <=> ALL (\x. P x /\ Q x) l`,
  ("@binding:lists.ml:304:4:AND_ALL:0", {miz|parameter P Q be A->bool;
forall l. ALL P l /\ ALL Q l <=> ALL (\x. P x /\ Q x) l
proof
  forall l. ALL (\x. P x /\ Q x) l <=> ALL P l /\ ALL Q l [sufficient]
  proof
    (ALL (\x. P x /\ Q x) [] <=> ALL P [] /\ ALL Q []) [base] by ASM_REWRITE_TAC [ALL; CONJ_ACI];
    now [step]
      let h be A;
      let t be (A)list;
      assume ALL (\x. P x /\ Q x) t <=> ALL P t /\ ALL Q t [hyp];
      thus ALL (\x. P x /\ Q x) (CONS h t) <=>
      ALL P (CONS h t) /\ ALL Q (CONS h t) by ASM_REWRITE_TAC [ALL; CONJ_ACI], hyp;
    end;
  qed by LIST_INDUCT_TAC, base, step;
qed by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), sufficient;
|miz}));;

let EX_IMP = Miz3_inline.prove
 (`!P Q (l:A list). (!x. MEM x l /\ P x ==> Q x) /\ EX P l ==> EX Q l`,
  ("@binding:lists.ml:309:4:EX_IMP:0", {miz|!(P:A->bool) Q l. ((forall x. MEM x l /\ P x ==> Q x) /\ EX P l ==> EX Q l)
proof
  let P be A->bool;
  let Q be A->bool;
  ((forall x. MEM x [] /\ P x ==> Q x) /\ EX P [] ==> EX Q []) [base] by REWRITE_TAC [MEM; EX];
  now [step]
    let h be A;
    let t be (A)list;
    assume (forall x. MEM x t /\ P x ==> Q x) /\ EX P t ==> EX Q t [hyp];
    thus (forall x. MEM x (CONS h t) /\ P x ==> Q x) /\ EX P (CONS h t)
    ==> EX Q (CONS h t) by (REWRITE_TAC [MEM; EX] THEN ASM_MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let ALL_MEM = Miz3_inline.prove
 (`!P (l:A list). (!x. MEM x l ==> P x) <=> ALL P l`,
  ("@binding:lists.ml:314:4:ALL_MEM:0", {miz|!(P:A->bool) l. ((forall x. MEM x l ==> P x) <=> ALL P l)
proof
  let P be A->bool;
  ((forall x. MEM x [] ==> P x) <=> ALL P []) [base] by REWRITE_TAC [ALL; MEM];
  now [step]
    let h be A;
    let t be (A)list;
    assume (forall x. MEM x t ==> P x) <=> ALL P t [hyp];
    thus (forall x. MEM x (CONS h t) ==> P x) <=> ALL P (CONS h t) by (REWRITE_TAC [ALL; MEM] THEN ASM_MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let LENGTH_REPLICATE = Miz3_inline.prove
 (`!n x:A. LENGTH(REPLICATE n x) = n`,
  ("@binding:lists.ml:319:4:LENGTH_REPLICATE:0", {miz|!n (x:A). (LENGTH (REPLICATE n x) = n)
proof
  forall (x :A). LENGTH (REPLICATE 0 (x :A)) = 0 [base] by ASM_REWRITE_TAC [LENGTH; REPLICATE];
  now [step]
    let n be num;
    assume forall (x :A). LENGTH (REPLICATE n (x :A)) = n [hyp];
    thus forall (x :A). LENGTH (REPLICATE (SUC n) (x :A)) = SUC n by ASM_REWRITE_TAC [LENGTH; REPLICATE], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MEM_REPLICATE = Miz3_inline.prove
 (`!n x y:A. MEM x (REPLICATE n y) <=> x = y /\ ~(n = 0)`,
  ("@binding:lists.ml:323:4:MEM_REPLICATE:0", {miz|!n (x:A) y. (MEM x (REPLICATE n y) <=> x = y /\ ~(n = 0))
proof
  forall (x :A) y. MEM (x :A) (REPLICATE 0 y) <=> (x :A) = y /\ ~(0 = 0) [base] by ASM_REWRITE_TAC [MEM; REPLICATE; NOT_SUC];
  now [step]
    let n be num;
    assume forall (x :A) y. MEM (x :A) (REPLICATE n y) <=> (x :A) = y /\ ~(n = 0) [hyp];
    thus forall (x :A) y.
        MEM (x :A) (REPLICATE (SUC n) y) <=> (x :A) = y /\ ~(SUC n = 0) by (ASM_REWRITE_TAC [MEM; REPLICATE; NOT_SUC] THEN MESON_TAC []), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EX_MAP = Miz3_inline.prove
 (`!P (f:A->B) l. EX P (MAP f l) <=> EX (P o f) l`,
  ("@binding:lists.ml:328:4:EX_MAP:0", {miz|!P (f:A->B) l. (EX P (MAP f l) <=> EX (P o f) l)
proof
  let P be B->bool;
  let f be A->B;
  set P = (\l:(A)list. EX P (MAP f l) <=> EX (P o f) l);
  (P []) [empty] by SIMP_TAC, EX, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, EX, MAP, o_THM, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let EXISTS_EX = Miz3_inline.prove
 (`!(P:A->B->bool) l. (?x. EX (P x) l) <=> EX (\s. ?x. P x s) l`,
  ("@binding:lists.ml:333:4:EXISTS_EX:0", {miz|!(P:A->B->bool) l. ((exists x. EX (P x) l) <=> EX (\s. exists x. P x s) l)
proof
  let P be A->B->bool;
  ((exists x. EX (P x) []) <=> EX (\s. exists x. P x s) []) [base] by ASM_REWRITE_TAC [EX];
  now [step]
    let h be B;
    let t be (B)list;
    assume (exists x. EX (P x) t) <=> EX (\s. exists x. P x s) t [hyp];
    thus (exists x. EX (P x) (CONS h t)) <=> EX (\s. exists x. P x s) (CONS h t) by (ASM_REWRITE_TAC [EX] THEN ASM_MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let FORALL_ALL = Miz3_inline.prove
 (`!(P:A->B->bool) l. (!x. ALL (P x) l) <=> ALL (\s. !x. P x s) l`,
  ("@binding:lists.ml:338:4:FORALL_ALL:0", {miz|!(P:A->B->bool) l. ((forall x. ALL (P x) l) <=> ALL (\s. forall x. P x s) l)
proof
  let P be A->B->bool;
  ((forall x. ALL (P x) []) <=> ALL (\s. forall x. P x s) []) [base] by ASM_REWRITE_TAC [ALL];
  now [step]
    let h be B;
    let t be (B)list;
    assume (forall x. ALL (P x) t) <=> ALL (\s. forall x. P x s) t [hyp];
    thus (forall x. ALL (P x) (CONS h t)) <=>
    ALL (\s. forall x. P x s) (CONS h t) by (ASM_REWRITE_TAC [ALL] THEN ASM_MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let MEM_APPEND = Miz3_inline.prove
 (`!(x:A) l1 l2. MEM x (APPEND l1 l2) <=> MEM x l1 \/ MEM x l2`,
  ("@binding:lists.ml:343:4:MEM_APPEND:0", {miz|!(x:A) l1 l2. (MEM x (APPEND l1 l2) <=> MEM x l1 \/ MEM x l2)
proof
  let x be A;
  set P = (\l1:(A)list. forall l2. MEM x (APPEND l1 l2) <=> MEM x l1 \/ MEM x l2);
  (P []) [empty] by SIMP_TAC, APPEND, MEM;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, DISJ_ACI, MEM, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let MEM_MAP = Miz3_inline.prove
 (`!(f:A->B) y l. MEM y (MAP f l) <=> ?x. MEM x l /\ (y = f x)`,
  ("@binding:lists.ml:347:4:MEM_MAP:0", {miz|!(f:A->B) y l. (MEM y (MAP f l) <=> (exists x. MEM x l /\ y = f x))
proof
  let f be A->B;
  let y be B;
  MEM y (MAP f []) <=> (exists x. MEM x [] /\ y = f x) [base] by ASM_REWRITE_TAC [MEM; MAP];
  now [step]
    let h be A;
    let t be (A)list;
    assume MEM y (MAP f t) <=> (exists x. MEM x t /\ y = f x) [hyp];
    thus MEM y (MAP f (CONS h t)) <=> (exists x. MEM x (CONS h t) /\ y = f x) by (ASM_REWRITE_TAC [MEM; MAP] THEN MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let FILTER_APPEND = Miz3_inline.prove
 (`!(P:A->bool) l1 l2.
        FILTER P (APPEND l1 l2) = APPEND (FILTER P l1) (FILTER P l2)`,
  ("@binding:lists.ml:352:4:FILTER_APPEND:0", {miz|!(P:A->bool) l1 l2. (FILTER P (APPEND l1 l2) = APPEND (FILTER P l1) (FILTER P l2))
proof
  let P be A->bool;
  forall l2. FILTER P (APPEND [] l2) = APPEND (FILTER P []) (FILTER P l2) [base] by ASM_REWRITE_TAC [FILTER; APPEND];
  now [step]
    let h be A;
    let t be (A)list;
    assume forall l2. FILTER P (APPEND t l2) = APPEND (FILTER P t) (FILTER P l2) [hyp];
    thus forall l2.
        FILTER P (APPEND (CONS h t) l2) =
        APPEND (FILTER P (CONS h t)) (FILTER P l2)
    proof
      forall l2.
          (if P h
           then CONS h (APPEND (FILTER P t) (FILTER P l2))
           else APPEND (FILTER P t) (FILTER P l2)) =
          APPEND (if P h then CONS h (FILTER P t) else FILTER P t)
          (FILTER P l2) [sufficient]
      proof
        let l2 be (A)list;
        cases;
        suppose P h [case_hyp];
        qed by ASM_REWRITE_TAC [APPEND], case_hyp;
        suppose ~P h [case_hyp2];
        qed by REWRITE_TAC, case_hyp2;
      end;
    qed by ASM_REWRITE_TAC [FILTER; APPEND], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let FILTER_MAP = Miz3_inline.prove
 (`!P (f:A->B) l. FILTER P (MAP f l) = MAP f (FILTER (P o f) l)`,
  ("@binding:lists.ml:358:4:FILTER_MAP:0", {miz|!P (f:A->B) l. (FILTER P (MAP f l) = MAP f (FILTER (P o f) l))
proof
  let P be B->bool;
  let f be A->B;
  FILTER P (MAP f []) = MAP f (FILTER (P o f) []) [base] by ASM_REWRITE_TAC [MAP; FILTER; o_THM];
  now [step]
    let h be A;
    let t be (A)list;
    assume FILTER P (MAP f t) = MAP f (FILTER (P o f) t) [hyp];
    thus FILTER P (MAP f (CONS h t)) = MAP f (FILTER (P o f) (CONS h t))
    proof
      (if P (f h)
       then CONS (f h) (MAP f (FILTER (P o f) t))
       else MAP f (FILTER (P o f) t)) =
      MAP f (if P (f h) then CONS h (FILTER (P o f) t) else FILTER (P o f) t) [sufficient]
      proof
        cases;
        suppose P (f h) [case_hyp];
        qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [MAP]), hyp, case_hyp;
        suppose ~P (f h) [case_hyp2];
        qed by REWRITE_TAC, case_hyp2;
      end;
    qed by ASM_REWRITE_TAC [MAP; FILTER; o_THM], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let MEM_FILTER = Miz3_inline.prove
 (`!P l (x:A). MEM x (FILTER P l) <=> P x /\ MEM x l`,
  ("@binding:lists.ml:364:4:MEM_FILTER:0", {miz|!(P:A->bool) l x. (MEM x (FILTER P l) <=> P x /\ MEM x l)
proof
  let P be A->bool;
  (forall x. MEM x (FILTER P []) <=> P x /\ MEM x []) [base] by ASM_REWRITE_TAC [MEM; FILTER];
  now [step]
    let h be A;
    let t be (A)list;
    assume forall x. MEM x (FILTER P t) <=> P x /\ MEM x t [hyp];
    thus forall x. MEM x (FILTER P (CONS h t)) <=> P x /\ MEM x (CONS h t)
    proof
      forall x.
          MEM x (if P h then CONS h (FILTER P t) else FILTER P t) <=>
          P x /\ (x = h \/ MEM x t) [sufficient]
      proof
        let x be A;
        cases;
        suppose P h [case_hyp];
          MEM x (CONS h (FILTER P t)) <=> P x /\ (x = h \/ MEM x t) [reduced] by (ASM_REWRITE_TAC [MEM] THEN ASM_MESON_TAC []), hyp, case_hyp;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~P h [case_hyp2];
          MEM x (FILTER P t) <=> P x /\ (x = h \/ MEM x t) [reduced2] by (ASM_REWRITE_TAC [MEM] THEN ASM_MESON_TAC []), hyp, case_hyp2;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    qed by ASM_REWRITE_TAC [MEM; FILTER], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let LENGTH_FILTER = Miz3_inline.prove
 (`!P l:A list. LENGTH(FILTER P l) <= LENGTH l`,
  ("@binding:lists.ml:370:4:LENGTH_FILTER:0", {miz|!(P:A->bool) l. (LENGTH (FILTER P l) <= LENGTH l)
proof
  let P be A->bool;
  LENGTH (FILTER P ([] :(A)list)) <= LENGTH ([] :(A)list) [base] by ASM_REWRITE_TAC [FILTER; LE_REFL];
  now [step]
    let h be A;
    let t be (A)list;
    assume LENGTH (FILTER P t) <= LENGTH t [hyp];
    thus LENGTH (FILTER P (CONS h t)) <= LENGTH (CONS h t)
    proof
      LENGTH (if P h then CONS h (FILTER P t) else FILTER P t) <=
      LENGTH (CONS h t) [sufficient]
      proof
        cases;
        suppose P h [case_hyp];
        qed by ASM_REWRITE_TAC [LENGTH; LE_SUC], hyp, case_hyp;
        suppose ~P h [case_hyp2];
          LENGTH (FILTER P t) <= LENGTH (CONS h t) [reduced] by (ASM_REWRITE_TAC [LENGTH; LE_SUC] THEN ASM_MESON_TAC [LE_TRANS; LE]), hyp, case_hyp2;
        qed by REWRITE_TAC, case_hyp2, reduced;
      end;
    qed by ASM_REWRITE_TAC [FILTER; LE_REFL], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let EX_MEM = Miz3_inline.prove
 (`!P (l:A list). (?x. P x /\ MEM x l) <=> EX P l`,
  ("@binding:lists.ml:376:4:EX_MEM:0", {miz|!(P:A->bool) l. ((exists x. P x /\ MEM x l) <=> EX P l)
proof
  let P be A->bool;
  ((exists x. P x /\ MEM x []) <=> EX P []) [base] by ASM_REWRITE_TAC [EX; MEM];
  now [step]
    let h be A;
    let t be (A)list;
    assume (exists x. P x /\ MEM x t) <=> EX P t [hyp];
    thus (exists x. P x /\ MEM x (CONS h t)) <=> EX P (CONS h t) by (ASM_REWRITE_TAC [EX; MEM] THEN ASM_MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let MAP_FST_ZIP = Miz3_inline.prove
 (`!(l1:A list) (l2:B list).
    LENGTH l1 = LENGTH l2 ==> MAP FST (ZIP l1 l2) = l1`,
  ("@binding:lists.ml:381:4:MAP_FST_ZIP:0", {miz|!(l1:(A)list) (l2:(B)list). (LENGTH l1 = LENGTH l2 ==> MAP FST (ZIP l1 l2) = l1)
proof
  forall (l2 :(B)list).
      LENGTH ([] :(A)list) = LENGTH (l2 :(B)list)
      ==> MAP FST (ZIP ([] :(A)list) (l2 :(B)list)) = ([] :(A)list) [base]
  proof
    LENGTH ([] :(A)list) = LENGTH ([] :(B)list)
    ==> MAP FST (ZIP ([] :(A)list) ([] :(B)list)) = ([] :(A)list) [base2] by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC];
    now [step]
      let h be B;
      let t be (B)list;
      thus LENGTH ([] :(A)list) = LENGTH (CONS h t)
      ==> MAP FST (ZIP ([] :(A)list) (CONS h t)) = ([] :(A)list) by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC];
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let h be A;
    let t be (A)list;
    assume forall (l2 :(B)list).
        LENGTH t = LENGTH (l2 :(B)list)
        ==> MAP FST (ZIP t (l2 :(B)list)) = t [hyp2];
    thus forall (l2 :(B)list).
        LENGTH (CONS h t) = LENGTH (l2 :(B)list)
        ==> MAP FST (ZIP (CONS h t) (l2 :(B)list)) = CONS h t
    proof
      LENGTH (CONS h t) = LENGTH ([] :(B)list)
      ==> MAP FST (ZIP (CONS h t) ([] :(B)list)) = CONS h t [base3] by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC];
      now [step3]
        let h' be B;
        let t' be (B)list;
        thus LENGTH (CONS h t) = LENGTH (CONS h' t')
        ==> MAP FST (ZIP (CONS h t) (CONS h' t')) = CONS h t by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC], hyp2;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by LIST_INDUCT_TAC, base, step2;
|miz}));;

let MAP_SND_ZIP = Miz3_inline.prove
 (`!(l1:A list) (l2:B list).
    LENGTH l1 = LENGTH l2 ==> MAP SND (ZIP l1 l2) = l2`,
  ("@binding:lists.ml:387:4:MAP_SND_ZIP:0", {miz|!(l1:(A)list) (l2:(B)list). (LENGTH l1 = LENGTH l2 ==> MAP SND (ZIP l1 l2) = l2)
proof
  forall (l2 :(B)list).
      LENGTH ([] :(A)list) = LENGTH (l2 :(B)list)
      ==> MAP SND (ZIP ([] :(A)list) (l2 :(B)list)) = (l2 :(B)list) [base]
  proof
    LENGTH ([] :(A)list) = LENGTH ([] :(B)list)
    ==> MAP SND (ZIP ([] :(A)list) ([] :(B)list)) = ([] :(B)list) [base2] by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC];
    now [step]
      let h be B;
      let t be (B)list;
      thus LENGTH ([] :(A)list) = LENGTH (CONS h t)
      ==> MAP SND (ZIP ([] :(A)list) (CONS h t)) = CONS h t by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC];
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let h be A;
    let t be (A)list;
    assume forall (l2 :(B)list).
        LENGTH t = LENGTH (l2 :(B)list)
        ==> MAP SND (ZIP t (l2 :(B)list)) = (l2 :(B)list) [hyp2];
    thus forall (l2 :(B)list).
        LENGTH (CONS h t) = LENGTH (l2 :(B)list)
        ==> MAP SND (ZIP (CONS h t) (l2 :(B)list)) = (l2 :(B)list)
    proof
      LENGTH (CONS h t) = LENGTH ([] :(B)list)
      ==> MAP SND (ZIP (CONS h t) ([] :(B)list)) = ([] :(B)list) [base3] by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC];
      now [step3]
        let h' be B;
        let t' be (B)list;
        thus LENGTH (CONS h t) = LENGTH (CONS h' t')
        ==> MAP SND (ZIP (CONS h t) (CONS h' t')) = CONS h' t' by ASM_SIMP_TAC [LENGTH; SUC_INJ; MAP; FST; ZIP; NOT_SUC], hyp2;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by LIST_INDUCT_TAC, base, step2;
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
  ("@binding:lists.ml:399:4:MEM_ASSOC:0", {miz|!(l:(A#B)list) x. (MEM (x,ASSOC x l) l <=> MEM x (MAP FST l))
proof
  forall x.
      MEM (x,ASSOC x ([] :(A#B)list)) ([] :(A#B)list) <=>
      MEM x (MAP FST ([] :(A#B)list)) [base] by ASM_REWRITE_TAC [MEM; MAP; ASSOC];
  now [step]
    let h be A#B;
    let t be (A#B)list;
    assume forall x. MEM (x,ASSOC x t) t <=> MEM x (MAP FST t) [hyp];
    thus forall x.
        MEM (x,ASSOC x (CONS h t)) (CONS h t) <=>
        MEM x (MAP FST (CONS h t))
    proof
      forall x.
          x,(if FST h = x then SND h else ASSOC x t) = h \/
          MEM (x,(if FST h = x then SND h else ASSOC x t)) t <=>
          x = FST h \/ MEM x (MAP FST t) [sufficient]
      proof
        let x be A;
        cases;
        suppose FST h = x [case_hyp];
          x,SND h = h \/ MEM (x,SND h) t <=> x = FST h \/ MEM x (MAP FST t) [reduced] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [PAIR; FST]), hyp, case_hyp;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(FST h = x) [case_hyp2];
          x,ASSOC x t = h \/ MEM (x,ASSOC x t) t <=>
          x = FST h \/ MEM x (MAP FST t) [reduced2] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [PAIR; FST]), hyp, case_hyp2;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    qed by ASM_REWRITE_TAC [MEM; MAP; ASSOC], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let ALL_APPEND = Miz3_inline.prove
 (`!P l1 l2:A list. ALL P (APPEND l1 l2) <=> ALL P l1 /\ ALL P l2`,
  ("@binding:lists.ml:405:4:ALL_APPEND:0", {miz|!(P:A->bool) l1 l2. (ALL P (APPEND l1 l2) <=> ALL P l1 /\ ALL P l2)
proof
  let P be A->bool;
  forall l2. ALL P (APPEND [] l2) <=> ALL P [] /\ ALL P l2 [base] by ASM_REWRITE_TAC [ALL; APPEND; GSYM CONJ_ASSOC];
  now [step]
    let h be A;
    let t be (A)list;
    assume forall l2. ALL P (APPEND t l2) <=> ALL P t /\ ALL P l2 [hyp];
    thus forall l2.
        ALL P (APPEND (CONS h t) l2) <=> ALL P (CONS h t) /\ ALL P l2 by ASM_REWRITE_TAC [ALL; APPEND; GSYM CONJ_ASSOC], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let MEM_EL = Miz3_inline.prove
 (`!(l:A list) n. n < LENGTH l ==> MEM (EL n l) l`,
  ("@binding:lists.ml:410:4:MEM_EL:0", {miz|!(l:(A)list) n. (n < LENGTH l ==> MEM (EL n l) l)
proof
  forall n.
      n < LENGTH ([] :(A)list) ==> MEM (EL n ([] :(A)list)) ([] :(A)list) [base] by REWRITE_TAC [MEM; CONJUNCT1 LT; LENGTH];
  now [step]
    let h be A;
    let t be (A)list;
    assume forall n. n < LENGTH t ==> MEM (EL n t) t [hyp];
    thus forall n. n < LENGTH (CONS h t) ==> MEM (EL n (CONS h t)) (CONS h t)
    proof
      forall n.
          n < SUC (LENGTH t)
          ==> EL n (CONS h t) = h \/ MEM (EL n (CONS h t)) t [sufficient]
      proof
        0 < SUC (LENGTH t) ==> EL 0 (CONS h t) = h \/ MEM (EL 0 (CONS h t)) t [base2] by ASM_SIMP_TAC [EL; HD; LT_SUC; TL];
        now [step2]
          let n be num;
          thus SUC n < SUC (LENGTH t)
          ==> EL (SUC n) (CONS h t) = h \/ MEM (EL (SUC n) (CONS h t)) t by ASM_SIMP_TAC [EL; HD; LT_SUC; TL], hyp;
        end;
      qed by INDUCT_TAC, base2, step2;
    qed by REWRITE_TAC [MEM; CONJUNCT1 LT; LENGTH], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let MEM_EXISTS_EL = Miz3_inline.prove
 (`!(l:A list) x. MEM x l <=> ?i. i < LENGTH l /\ x = EL i l`,
  ("@binding:lists.ml:415:4:MEM_EXISTS_EL:0", {miz|!(l:(A)list) x. (MEM x l <=> (exists i. i < LENGTH l /\ x = EL i l))
proof
  forall x.
      MEM x ([] :(A)list) <=>
      (exists i. i < LENGTH ([] :(A)list) /\ x = EL i ([] :(A)list)) [base] by ASM_REWRITE_TAC [LENGTH; EL; MEM; CONJUNCT1 LT];
  now [step]
    let h be A;
    let t be (A)list;
    assume forall x. MEM x t <=> (exists i. i < LENGTH t /\ x = EL i t) [hyp];
    thus forall x.
        MEM x (CONS h t) <=>
        (exists i. i < LENGTH (CONS h t) /\ x = EL i (CONS h t))
    proof
      forall x.
          x = h \/ (exists i. i < LENGTH t /\ x = EL i t) <=>
          (exists i. i < SUC (LENGTH t) /\ x = EL i (CONS h t)) [sufficient]
      proof
        let x be A;
        x = h \/ (exists i. i < LENGTH t /\ x = EL i t) <=>
        0 < SUC (LENGTH t) /\ x = EL 0 (CONS h t) \/
        (exists i. SUC i < SUC (LENGTH t) /\ x = EL (SUC i) (CONS h t)) [sufficient2] by REWRITE_TAC [LT_SUC; LT_0; EL; HD; TL];
      qed by GEN_REWRITE_TAC RAND_CONV
        [MESON [num_CASES] `(?i. P i) <=> P 0 \/ (?i. P(SUC i))`], hyp, sufficient2;
    qed by ASM_REWRITE_TAC [LENGTH; EL; MEM; CONJUNCT1 LT], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let ALL_EL = Miz3_inline.prove
 (`!P (l:A list). (!i. i < LENGTH l ==> P (EL i l)) <=> ALL P l`,
  ("@binding:lists.ml:422:4:ALL_EL:0", {miz|!(P:A->bool) l. ((forall i. i < LENGTH l ==> P (EL i l)) <=> ALL P l) by (REWRITE_TAC [GSYM ALL_MEM; MEM_EXISTS_EL] THEN MESON_TAC []);
|miz}));;

let ALL2_MAP2 = Miz3_inline.prove
 (`!(f:A->B) (g:C->D) l m.
        ALL2 P (MAP f l) (MAP g m) = ALL2 (\x y. P (f x) (g y)) l m`,
  ("@binding:lists.ml:426:4:ALL2_MAP2:0", {miz|parameter P be B->D->bool;
!(f:A->B) (g:C->D) l m. (ALL2 P (MAP f l) (MAP g m) <=> ALL2 (\x y. P (f x) (g y)) l m)
proof
  let f be A->B;
  let g be C->D;
  forall m.
      ALL2 P (MAP f []) (MAP g m) <=> ALL2 (\x y. P (f x) (g y)) [] m [base]
  proof
    (ALL2 P (MAP f []) (MAP g []) <=> ALL2 (\x y. P (f x) (g y)) [] []) [base2] by ASM_REWRITE_TAC [ALL2; MAP];
    now [step]
      let h be C;
      let t be (C)list;
      thus ALL2 P (MAP f []) (MAP g (CONS h t)) <=>
      ALL2 (\x y. P (f x) (g y)) [] (CONS h t) by ASM_REWRITE_TAC [ALL2; MAP];
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let h be A;
    let t be (A)list;
    assume forall m. ALL2 P (MAP f t) (MAP g m) <=> ALL2 (\x y. P (f x) (g y)) t m [hyp2];
    thus forall m.
        ALL2 P (MAP f (CONS h t)) (MAP g m) <=>
        ALL2 (\x y. P (f x) (g y)) (CONS h t) m
    proof
      (ALL2 P (MAP f (CONS h t)) (MAP g []) <=>
      ALL2 (\x y. P (f x) (g y)) (CONS h t) []) [base3] by ASM_REWRITE_TAC [ALL2; MAP];
      now [step3]
        let h' be C;
        let t' be (C)list;
        thus ALL2 P (MAP f (CONS h t)) (MAP g (CONS h' t')) <=>
        ALL2 (\x y. P (f x) (g y)) (CONS h t) (CONS h' t') by ASM_REWRITE_TAC [ALL2; MAP], hyp2;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by LIST_INDUCT_TAC, base, step2;
|miz}));;

let AND_ALL2 = Miz3_inline.prove
 (`!(P:A->B->bool) Q l m.
        ALL2 P l m /\ ALL2 Q l m <=> ALL2 (\x y. P x y /\ Q x y) l m`,
  ("@binding:lists.ml:432:4:AND_ALL2:0", {miz|!(P:A->B->bool) Q l m. (ALL2 P l m /\ ALL2 Q l m <=> ALL2 (\x y. P x y /\ Q x y) l m)
proof
  let P be A->B->bool;
  let Q be A->B->bool;
  forall l m.
      ALL2 (\x y. P x y /\ Q x y) l m <=> ALL2 P l m /\ ALL2 Q l m [sufficient]
  proof
    forall m.
        ALL2 (\x y. P x y /\ Q x y) [] m <=> ALL2 P [] m /\ ALL2 Q [] m [base]
    proof
      (ALL2 (\x y. P x y /\ Q x y) [] [] <=> ALL2 P [] [] /\ ALL2 Q [] []) [base2] by ASM_REWRITE_TAC [ALL2];
      now [step]
        let h be B;
        let t be (B)list;
        thus ALL2 (\x y. P x y /\ Q x y) [] (CONS h t) <=>
        ALL2 P [] (CONS h t) /\ ALL2 Q [] (CONS h t) by ASM_REWRITE_TAC [ALL2];
      end;
    qed by LIST_INDUCT_TAC, base2, step;
    now [step2]
      let h be A;
      let t be (A)list;
      assume forall m. ALL2 (\x y. P x y /\ Q x y) t m <=> ALL2 P t m /\ ALL2 Q t m [hyp2];
      thus forall m.
          ALL2 (\x y. P x y /\ Q x y) (CONS h t) m <=>
          ALL2 P (CONS h t) m /\ ALL2 Q (CONS h t) m
      proof
        (ALL2 (\x y. P x y /\ Q x y) (CONS h t) [] <=>
        ALL2 P (CONS h t) [] /\ ALL2 Q (CONS h t) []) [base3] by ASM_REWRITE_TAC [ALL2];
        now [step3]
          let h' be B;
          let t' be (B)list;
          assume ALL2 (\x y. P x y /\ Q x y) (CONS h t) t' <=>
          ALL2 P (CONS h t) t' /\ ALL2 Q (CONS h t) t' [hyp3];
          thus ALL2 (\x y. P x y /\ Q x y) (CONS h t) (CONS h' t') <=>
          ALL2 P (CONS h t) (CONS h' t') /\ ALL2 Q (CONS h t) (CONS h' t') by (ASM_REWRITE_TAC [ALL2] THEN REWRITE_TAC [CONJ_ACI]), hyp2, hyp3;
        end;
      qed by LIST_INDUCT_TAC, base3, step3;
    end;
  qed by LIST_INDUCT_TAC, base, step2;
qed by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), sufficient;
|miz}));;

let ALLPAIRS_SYM = Miz3_inline.prove
 (`!(P:A->B->bool) l m. ALLPAIRS P l m <=> ALLPAIRS (\x y. P y x) m l`,
  ("@binding:lists.ml:439:4:ALLPAIRS_SYM:0", {miz|!(P:A->B->bool) l m. (ALLPAIRS P l m <=> ALLPAIRS (\x y. P y x) m l)
proof
  let P be A->B->bool;
  (forall m. ALLPAIRS P [] m <=> ALLPAIRS (\x y. P y x) m []) [base]
  proof
    (forall m. ALLPAIRS (\x y. P y x) m []) [sufficient]
    proof
      (ALLPAIRS (\x y. P y x) [] []) [base2] by ASM_REWRITE_TAC [ALLPAIRS; ALL];
      now [step]
        let h be B;
        let t be (B)list;
        assume (ALLPAIRS (\x y. P y x) t []) [hyp];
        thus (ALLPAIRS (\x y. P y x) (CONS h t) []) by ASM_REWRITE_TAC [ALLPAIRS; ALL], hyp;
      end;
    qed by LIST_INDUCT_TAC, base2, step;
  qed by REWRITE_TAC [ALLPAIRS], sufficient;
  now [step2]
    let h be A;
    let t be (A)list;
    assume forall m. ALLPAIRS P t m <=> ALLPAIRS (\x y. P y x) m t [hyp2];
    thus forall m.
        ALLPAIRS P (CONS h t) m <=> ALLPAIRS (\x y. P y x) m (CONS h t)
    proof
      forall m.
          ALL (P h) m /\ ALLPAIRS P t m <=>
          ALLPAIRS (\x y. P y x) m (CONS h t) [sufficient2]
      proof
        ALL (P h) [] /\ ALLPAIRS P t [] <=>
        ALLPAIRS (\x y. P y x) [] (CONS h t) [base3] by ASM_REWRITE_TAC [ALLPAIRS; ALL], hyp2;
        now [step3]
          let h' be B;
          let t' be (B)list;
          assume ALL (P h) t' /\ ALLPAIRS P t t' <=>
          ALLPAIRS (\x y. P y x) t' (CONS h t) [hyp3];
          thus ALL (P h) (CONS h' t') /\ ALLPAIRS P t (CONS h' t') <=>
          ALLPAIRS (\x y. P y x) (CONS h' t') (CONS h t) by (ASM_REWRITE_TAC [ALLPAIRS; ALL] THEN ASM_MESON_TAC []), hyp2, hyp3;
        end;
      qed by LIST_INDUCT_TAC, base3, step3;
    qed by REWRITE_TAC [ALLPAIRS], sufficient2;
  end;
qed by LIST_INDUCT_TAC, base, step2;
|miz}));;

let ALLPAIRS_MEM = Miz3_inline.prove
 (`!(P:A->B->bool) l m.
        (!x y. MEM x l /\ MEM y m ==> P x y) <=> ALLPAIRS P l m`,
  ("@binding:lists.ml:445:4:ALLPAIRS_MEM:0", {miz|!(P:A->B->bool) l m. ((forall x y. MEM x l /\ MEM y m ==> P x y) <=> ALLPAIRS P l m)
proof
  let P be A->B->bool;
  forall m.
      (forall x y. MEM x [] /\ MEM y m ==> P x y) <=> ALLPAIRS P [] m [base] by REWRITE_TAC [ALLPAIRS; GSYM ALL_MEM; MEM];
  now [step]
    let h be A;
    let t be (A)list;
    assume forall m. (forall x y. MEM x t /\ MEM y m ==> P x y) <=> ALLPAIRS P t m [hyp];
    thus forall m.
        (forall x y. MEM x (CONS h t) /\ MEM y m ==> P x y) <=>
        ALLPAIRS P (CONS h t) m by (REWRITE_TAC [ALLPAIRS; GSYM ALL_MEM; MEM] THEN ASM_MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let ALLPAIRS_MAP = Miz3_inline.prove
 (`!P (f:A->B) (g:C->D) l m.
        ALLPAIRS P (MAP f l) (MAP g m) <=>
        ALLPAIRS (\x y. P (f x) (g y)) l m`,
  ("@binding:lists.ml:452:4:ALLPAIRS_MAP:0", {miz|!P (f:A->B) (g:C->D) l m. (ALLPAIRS P (MAP f l) (MAP g m) <=> ALLPAIRS (\x y. P (f x) (g y)) l m) by (REWRITE_TAC [GSYM ALLPAIRS_MEM; MEM_MAP] THEN MESON_TAC []);
|miz}));;

let ALLPAIRS_EQ = Miz3_inline.prove
 (`!l m. !P Q. ALL P (l:A list) /\ ALL Q (m:B list) /\
               (!p q. P p /\ Q q ==> (R p q <=> R' p q))
               ==> (ALLPAIRS R l m <=> ALLPAIRS R' l m)`,
  ("@binding:lists.ml:458:4:ALLPAIRS_EQ:0", {miz|parameter R R' be A->B->bool;
forall l m P Q.
    ALL P l /\
    ALL Q m /\
    (forall p q. P p /\ Q q ==> (R p q <=> R' p q))
    ==> (ALLPAIRS R l m <=> ALLPAIRS R' l m) by (REWRITE_TAC [GSYM ALLPAIRS_MEM; GSYM ALL_MEM] THEN MESON_TAC []);
|miz}));;

let ALL2_ALL = Miz3_inline.prove
 (`!P (l:A list). ALL2 P l l <=> ALL (\x. P x x) l`,
  ("@binding:lists.ml:464:4:ALL2_ALL:0", {miz|!(P:A->A->bool) l. (ALL2 P l l <=> ALL (\x. P x x) l)
proof
  let P be A->A->bool;
  set P = (\l:(A)list. ALL2 P l l <=> ALL (\x. P x x) l);
  (P []) [empty] by SIMP_TAC, ALL, ALL2;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, ALL2, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let APPEND_EQ_NIL = Miz3_inline.prove
 (`!l m:A list. (APPEND l m = []) <=> (l = []) /\ (m = [])`,
  ("@binding:lists.ml:469:4:APPEND_EQ_NIL:0", {miz|!(l:(A)list) m. (APPEND l m = [] <=> l = [] /\ m = []) by REWRITE_TAC [GSYM LENGTH_EQ_NIL; LENGTH_APPEND; ADD_EQ_0];
|miz}));;

let APPEND_LCANCEL = Miz3_inline.prove
 (`!l1 l2 l3:A list. APPEND l1 l2 = APPEND l1 l3 <=> l2 = l3`,
  ("@binding:lists.ml:473:4:APPEND_LCANCEL:0", {miz|!(l1:(A)list) l2 l3. (APPEND l1 l2 = APPEND l1 l3 <=> l2 = l3)
proof
  set P = (\l1:(A)list. forall l2 l3. APPEND l1 l2 = APPEND l1 l3 <=> l2 = l3);
  (P []) [empty] by SIMP_TAC, APPEND;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, CONS_11, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let APPEND_RCANCEL = Miz3_inline.prove
 (`!l1 l2 l3:A list. APPEND l1 l3 = APPEND l2 l3 <=> l1 = l2`,
  ("@binding:lists.ml:477:4:APPEND_RCANCEL:0", {miz|!(l1:(A)list) l2 l3. (APPEND l1 l3 = APPEND l2 l3 <=> l1 = l2)
proof
  forall (l1 :(A)list) l2 l3.
      REVERSE (APPEND (l1 :(A)list) l3) = REVERSE (APPEND l2 l3) <=>
      REVERSE (l1 :(A)list) = REVERSE l2 [sufficient] by REWRITE_TAC [REVERSE_APPEND; APPEND_LCANCEL];
qed by ONCE_REWRITE_TAC
  [MESON [REVERSE_REVERSE] `l = l' <=> REVERSE l = REVERSE l'`], sufficient;
|miz}));;

let LENGTH_MAP2 = Miz3_inline.prove
 (`!(f:A->B->C) l m. LENGTH l = LENGTH m ==> LENGTH(MAP2 f l m) = LENGTH m`,
  ("@binding:lists.ml:483:4:LENGTH_MAP2:0", {miz|!(f:A->B->C) l m. (LENGTH l = LENGTH m ==> LENGTH (MAP2 f l m) = LENGTH m)
proof
  let f be A->B->C;
  forall m.
      LENGTH ([] :(A)list) = LENGTH m
      ==> LENGTH (MAP2 f ([] :(A)list) m) = LENGTH m [base]
  proof
    LENGTH ([] :(A)list) = LENGTH ([] :(B)list)
    ==> LENGTH (MAP2 f ([] :(A)list) ([] :(B)list)) = LENGTH ([] :(B)list) [base2] by ASM_SIMP_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC; MAP2; SUC_INJ];
    now [step]
      let h be B;
      let t be (B)list;
      thus LENGTH ([] :(A)list) = LENGTH (CONS h t)
      ==> LENGTH (MAP2 f ([] :(A)list) (CONS h t)) = LENGTH (CONS h t) by ASM_SIMP_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC; MAP2; SUC_INJ];
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let h be A;
    let t be (A)list;
    assume forall m. LENGTH t = LENGTH m ==> LENGTH (MAP2 f t m) = LENGTH m [hyp2];
    thus forall m.
        LENGTH (CONS h t) = LENGTH m
        ==> LENGTH (MAP2 f (CONS h t) m) = LENGTH m
    proof
      LENGTH (CONS h t) = LENGTH ([] :(B)list)
      ==> LENGTH (MAP2 f (CONS h t) ([] :(B)list)) = LENGTH ([] :(B)list) [base3] by ASM_SIMP_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC; MAP2; SUC_INJ];
      now [step3]
        let h' be B;
        let t' be (B)list;
        thus LENGTH (CONS h t) = LENGTH (CONS h' t')
        ==> LENGTH (MAP2 f (CONS h t) (CONS h' t')) = LENGTH (CONS h' t') by ASM_SIMP_TAC [LENGTH; NOT_CONS_NIL; NOT_SUC; MAP2; SUC_INJ], hyp2;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by LIST_INDUCT_TAC, base, step2;
|miz}));;

let EL_MAP2 = Miz3_inline.prove
 (`!(f:A->B->C) l m k.
        k < LENGTH l /\ k < LENGTH m
        ==> EL k (MAP2 f l m) = f (EL k l) (EL k m)`,
  ("@binding:lists.ml:488:4:EL_MAP2:0", {miz|!(f:A->B->C) l m k. (k < LENGTH l /\ k < LENGTH m
==> EL k (MAP2 f l m) = f (EL k l) (EL k m))
proof
  let f be A->B->C;
  forall m k.
      k < LENGTH ([] :(A)list) /\ k < LENGTH m
      ==> EL k (MAP2 f ([] :(A)list) m) = f (EL k ([] :(A)list)) (EL k m) [base]
  proof
    forall k.
        k < LENGTH ([] :(A)list) /\ k < LENGTH ([] :(B)list)
        ==> EL k (MAP2 f ([] :(A)list) ([] :(B)list)) =
            f (EL k ([] :(A)list)) (EL k ([] :(B)list)) [base2] by ASM_SIMP_TAC [LENGTH; CONJUNCT1 LT];
    now [step]
      let h be B;
      let t be (B)list;
      thus forall k.
          k < LENGTH ([] :(A)list) /\ k < LENGTH (CONS h t)
          ==> EL k (MAP2 f ([] :(A)list) (CONS h t)) =
              f (EL k ([] :(A)list)) (EL k (CONS h t)) by ASM_SIMP_TAC [LENGTH; CONJUNCT1 LT];
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let h be A;
    let t be (A)list;
    assume forall m k.
        k < LENGTH t /\ k < LENGTH m
        ==> EL k (MAP2 f t m) = f (EL k t) (EL k m) [hyp2];
    thus forall m k.
        k < LENGTH (CONS h t) /\ k < LENGTH m
        ==> EL k (MAP2 f (CONS h t) m) = f (EL k (CONS h t)) (EL k m)
    proof
      forall k.
          k < LENGTH (CONS h t) /\ k < LENGTH ([] :(B)list)
          ==> EL k (MAP2 f (CONS h t) ([] :(B)list)) =
              f (EL k (CONS h t)) (EL k ([] :(B)list)) [base3] by ASM_SIMP_TAC [LENGTH; CONJUNCT1 LT];
      now [step3]
        let h' be B;
        let t' be (B)list;
        assume forall k.
            k < LENGTH (CONS h t) /\ k < LENGTH t'
            ==> EL k (MAP2 f (CONS h t) t') = f (EL k (CONS h t)) (EL k t') [hyp3];
        thus forall k.
            k < LENGTH (CONS h t) /\ k < LENGTH (CONS h' t')
            ==> EL k (MAP2 f (CONS h t) (CONS h' t')) =
                f (EL k (CONS h t)) (EL k (CONS h' t'))
        proof
          forall k.
              k < SUC (LENGTH t) /\ k < SUC (LENGTH t')
              ==> EL k (MAP2 f (CONS h t) (CONS h' t')) =
                  f (EL k (CONS h t)) (EL k (CONS h' t')) [sufficient]
          proof
            0 < SUC (LENGTH t) /\ 0 < SUC (LENGTH t')
            ==> EL 0 (MAP2 f (CONS h t) (CONS h' t')) =
                f (EL 0 (CONS h t)) (EL 0 (CONS h' t')) [base4] by ASM_SIMP_TAC [LENGTH; MAP2; EL; HD; TL; LT_SUC];
            now [step4]
              let k be num;
              thus SUC k < SUC (LENGTH t) /\ SUC k < SUC (LENGTH t')
              ==> EL (SUC k) (MAP2 f (CONS h t) (CONS h' t')) =
                  f (EL (SUC k) (CONS h t)) (EL (SUC k) (CONS h' t')) by ASM_SIMP_TAC [LENGTH; MAP2; EL; HD; TL; LT_SUC], hyp2;
            end;
          qed by INDUCT_TAC, base4, step4;
        qed by ASM_SIMP_TAC [LENGTH; CONJUNCT1 LT], hyp2, hyp3, sufficient;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by LIST_INDUCT_TAC, base, step2;
|miz}));;

let MAP_EQ_NIL  = Miz3_inline.prove
 (`!(f:A->B) l. MAP f l = [] <=> l = []`,
  ("@binding:lists.ml:496:4:MAP_EQ_NIL:0", {miz|!(f:A->B) l. (MAP f l = [] <=> l = [])
proof
  let f be A->B;
  set P = (\l:(A)list. MAP f l = [] <=> l = []);
  (P []) [empty] by SIMP_TAC, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, MAP, NOT_CONS_NIL, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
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
  ("@binding:lists.ml:510:4:SURJECTIVE_MAP:0", {miz|!(f:A->B). ((forall m. exists l. MAP f l = m) <=> (forall y. exists x. f x = y))
proof
  let f be A->B;
  now [forward]
    assume forall m. exists l. MAP f l = m [hyp];
    thus forall y. exists x. f x = y
    proof
      let y be B;
      (exists l. MAP f l = [y]) [fact] by SPEC `[y:B]`, hyp;
      (exists l. MAP f l = [y]) ==> (exists x. f x = y) [sufficient]
      proof
        forall l. MAP f l = [y] ==> (exists x. f x = y) [sufficient2]
        proof
          MAP f [] = [y] ==> (exists x. f x = y) [base] by REWRITE_TAC [MAP; CONS_11; NOT_CONS_NIL; MAP_EQ_NIL];
          now [step]
            let h be A;
            let t be (A)list;
            assume MAP f t = [y] ==> (exists x. f x = y) [hyp2];
            thus MAP f (CONS h t) = [y] ==> (exists x. f x = y) by (REWRITE_TAC [MAP; CONS_11; NOT_CONS_NIL; MAP_EQ_NIL] THEN ASM_MESON_TAC [MAP]), hyp2;
          end;
        qed by LIST_INDUCT_TAC, base, step;
      qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient2;
    qed by MATCH_MP_TAC, sufficient, fact;
  end;
  now [backward]
    assume forall y. exists x. f x = y [hyp3];
    thus forall m. exists l. MAP f l = m
    proof
      (exists l. MAP f l = []) /\
      (forall a0 a1.
           (exists l. MAP f l = a1) ==> (exists l. MAP f l = CONS a0 a1)) [sufficient3] by ASM_MESON_TAC [MAP], hyp3;
    qed by MATCH_MP_TAC list_INDUCT, sufficient3;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let MAP_ID = Miz3_inline.prove
 (`!l. MAP (\x:A. x) l = l`,
  ("@binding:lists.ml:519:4:MAP_ID:0", {miz|!(l:(A)list). (MAP (\x. x) l = l)
proof
  set P = (\l:(A)list. MAP (\x. x) l = l);
  (P []) [empty] by SIMP_TAC, MAP;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, MAP, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let MAP_I = Miz3_inline.prove
 (`MAP (I:A->A) = I`,
  ("@binding:lists.ml:523:4:MAP_I:0", {miz|(MAP :(A->A)->(A)list->(A)list) I = I by REWRITE_TAC [FUN_EQ_THM; I_DEF; MAP_ID];
|miz}));;

let BUTLAST_CLAUSES = Miz3_inline.prove
 (`BUTLAST([]:A list) = [] /\
   (!a:A. BUTLAST [a] = []) /\
   (!(a:A) h t. BUTLAST(CONS a (CONS h t)) = CONS a (BUTLAST(CONS h t)))`,
  ("@binding:lists.ml:527:4:BUTLAST_CLAUSES:0", {miz|BUTLAST ([] :(A)list) = ([] :(A)list) /\
(forall (a :A). BUTLAST [(a :A)] = ([] :(A)list)) /\
(forall (a :A) h t.
     BUTLAST (CONS (a :A) (CONS h t)) =
     CONS (a :A) (BUTLAST (CONS h t))) by REWRITE_TAC [BUTLAST; NOT_CONS_NIL];
|miz}));;

let BUTLAST_APPEND = Miz3_inline.prove
 (`!l m:A list. BUTLAST(APPEND l m) =
                if m = [] then BUTLAST l else APPEND l (BUTLAST m)`,
  ("@binding:lists.ml:533:4:BUTLAST_APPEND:0", {miz|!(l:(A)list) m. (BUTLAST (APPEND l m) =
(if m = [] then BUTLAST l else APPEND l (BUTLAST m)))
proof
  forall l (m :(A)list).
      ~((m :(A)list) = [])
      ==> BUTLAST (APPEND l (m :(A)list)) =
          APPEND l (BUTLAST (m :(A)list)) [sufficient]
  proof
    forall (m :(A)list).
        ~((m :(A)list) = [])
        ==> BUTLAST (APPEND [] (m :(A)list)) =
            APPEND [] (BUTLAST (m :(A)list)) [base] by ASM_SIMP_TAC [APPEND; BUTLAST; APPEND_EQ_NIL];
    now [step]
      let h be A;
      let t be (A)list;
      assume forall m. ~(m = []) ==> BUTLAST (APPEND t m) = APPEND t (BUTLAST m) [hyp];
      thus forall m.
          ~(m = [])
          ==> BUTLAST (APPEND (CONS h t) m) = APPEND (CONS h t) (BUTLAST m) by ASM_SIMP_TAC [APPEND; BUTLAST; APPEND_EQ_NIL], hyp;
    end;
  qed by LIST_INDUCT_TAC, base, step;
qed by SIMP_TAC
  [COND_RAND;
  APPEND_NIL;
  MESON [] `(if p then T else q) <=> ~p ==> q`], sufficient;
|miz}));;

let APPEND_BUTLAST_LAST = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> APPEND (BUTLAST l) [LAST l] = l`,
  ("@binding:lists.ml:540:4:APPEND_BUTLAST_LAST:0", {miz|!(l:(A)list). (~(l = []) ==> APPEND (BUTLAST l) [LAST l] = l)
proof
  ~(([] :(A)list) = ([] :(A)list))
  ==> APPEND (BUTLAST ([] :(A)list)) [LAST ([] :(A)list)] = ([] :(A)list) [base] by REWRITE_TAC [LAST; BUTLAST; NOT_CONS_NIL];
  now [step]
    let h be A;
    let t be (A)list;
    assume ~(t = []) ==> APPEND (BUTLAST t) [LAST t] = t [hyp];
    thus ~(CONS h t = [])
    ==> APPEND (BUTLAST (CONS h t)) [LAST (CONS h t)] = CONS h t
    proof
      APPEND (if t = [] then [] else CONS h (BUTLAST t))
      [if t = [] then h else LAST t] =
      CONS h t [sufficient]
      proof
        cases;
        suppose (t = []) [case_hyp];
        qed by ASM_SIMP_TAC [APPEND], case_hyp;
        suppose ~(t = []) [case_hyp2];
        qed by ASM_SIMP_TAC [APPEND], hyp, case_hyp2;
      end;
    qed by REWRITE_TAC [LAST; BUTLAST; NOT_CONS_NIL], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let LAST_APPEND = Miz3_inline.prove
 (`!p q:A list. LAST(APPEND p q) = if q = [] then LAST p else LAST q`,
  ("@binding:lists.ml:545:4:LAST_APPEND:0", {miz|!(p:(A)list) q. (LAST (APPEND p q) = (if q = [] then LAST p else LAST q))
proof
  forall (q :(A)list).
      LAST (APPEND [] (q :(A)list)) =
      (if (q :(A)list) = [] then LAST [] else LAST (q :(A)list)) [base] by (ASM_REWRITE_TAC [APPEND; LAST; APPEND_EQ_NIL] THEN MESON_TAC []);
  now [step]
    let h be A;
    let t be (A)list;
    assume forall q. LAST (APPEND t q) = (if q = [] then LAST t else LAST q) [hyp];
    thus forall q.
        LAST (APPEND (CONS h t) q) =
        (if q = [] then LAST (CONS h t) else LAST q) by (ASM_REWRITE_TAC [APPEND; LAST; APPEND_EQ_NIL] THEN MESON_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let LENGTH_TL = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> LENGTH(TL l) = LENGTH l - 1`,
  ("@binding:lists.ml:550:4:LENGTH_TL:0", {miz|!(l:(A)list). (~(l = []) ==> LENGTH (TL l) = LENGTH l - 1)
proof
  set P = (\l:(A)list. ~(l = []) ==> LENGTH (TL l) = LENGTH l - 1);
  (P []) [empty] by SIMP_TAC;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, LENGTH, SUC_SUB1, TL, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let LAST_REVERSE = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> LAST(REVERSE l) = HD l`,
  ("@binding:lists.ml:554:4:LAST_REVERSE:0", {miz|!(l:(A)list). (~(l = []) ==> LAST (REVERSE l) = HD l)
proof
  set P = (\l:(A)list. ~(l = []) ==> LAST (REVERSE l) = HD l);
  (P []) [empty] by SIMP_TAC;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, HD, LAST, LAST_APPEND, NOT_CONS_NIL, REVERSE, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let HD_REVERSE = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> HD(REVERSE l) = LAST l`,
  ("@binding:lists.ml:559:4:HD_REVERSE:0", {miz|!(l:(A)list). (~(l = []) ==> HD (REVERSE l) = LAST l) by MESON_TAC [LAST_REVERSE; REVERSE_REVERSE; REVERSE_EQ_EMPTY];
|miz}));;

let EL_APPEND = Miz3_inline.prove
 (`!k l m:A list.
        EL k (APPEND l m) = if k < LENGTH l then EL k l
                            else EL (k - LENGTH l) m`,
  ("@binding:lists.ml:563:4:EL_APPEND:0", {miz|!k (l:(A)list) m. (EL k (APPEND l m) =
(if k < LENGTH l then EL k l else EL (k - LENGTH l) m))
proof
  forall (l :(A)list) m.
      EL 0 (APPEND (l :(A)list) m) =
      (if 0 < LENGTH (l :(A)list)
       then EL 0 (l :(A)list)
       else EL (0 - LENGTH (l :(A)list)) m) [base]
  proof
    forall (l :(A)list) m.
        HD (APPEND (l :(A)list) m) =
        (if 0 < LENGTH (l :(A)list)
         then HD (l :(A)list)
         else EL (0 - LENGTH (l :(A)list)) m) [sufficient]
    proof
      forall m.
          HD (APPEND ([] :(A)list) m) =
          (if 0 < LENGTH ([] :(A)list)
           then HD ([] :(A)list)
           else EL (0 - LENGTH ([] :(A)list)) m) [base2] by REWRITE_TAC [HD; APPEND; LENGTH; SUB_0; EL; LT_0; CONJUNCT1 LT];
      now [step]
        let h be A;
        let t be (A)list;
        thus forall m.
            HD (APPEND (CONS h t) m) =
            (if 0 < LENGTH (CONS h t)
             then HD (CONS h t)
             else EL (0 - LENGTH (CONS h t)) m) by REWRITE_TAC [HD; APPEND; LENGTH; SUB_0; EL; LT_0; CONJUNCT1 LT];
      end;
    qed by LIST_INDUCT_TAC, base2, step;
  qed by REWRITE_TAC [EL], sufficient;
  now [step2]
    let k be num;
    assume forall (l :(A)list) m.
        EL k (APPEND (l :(A)list) m) =
        (if k < LENGTH (l :(A)list)
         then EL k (l :(A)list)
         else EL (k - LENGTH (l :(A)list)) m) [hyp2];
    thus forall (l :(A)list) m.
        EL (SUC k) (APPEND (l :(A)list) m) =
        (if SUC k < LENGTH (l :(A)list)
         then EL (SUC k) (l :(A)list)
         else EL (SUC k - LENGTH (l :(A)list)) m)
    proof
      forall (l :(A)list) m.
          EL k (TL (APPEND (l :(A)list) m)) =
          (if SUC k < LENGTH (l :(A)list)
           then EL k (TL (l :(A)list))
           else EL (SUC k - LENGTH (l :(A)list)) m) [sufficient2]
      proof
        forall m.
            EL k (TL (APPEND ([] :(A)list) m)) =
            (if SUC k < LENGTH ([] :(A)list)
             then EL k (TL ([] :(A)list))
             else EL (SUC k - LENGTH ([] :(A)list)) m) [base3] by REWRITE_TAC [HD; APPEND; LENGTH; SUB_0; EL; LT_0; CONJUNCT1 LT];
        now [step3]
          let h be A;
          let t be (A)list;
          assume forall m.
              EL k (TL (APPEND t m)) =
              (if SUC k < LENGTH t then EL k (TL t) else EL (SUC k - LENGTH t) m) [hyp3];
          thus forall m.
              EL k (TL (APPEND (CONS h t) m)) =
              (if SUC k < LENGTH (CONS h t)
               then EL k (TL (CONS h t))
               else EL (SUC k - LENGTH (CONS h t)) m) by (REWRITE_TAC [HD; APPEND; LENGTH; SUB_0; EL; LT_0; CONJUNCT1 LT] THEN ASM_REWRITE_TAC [TL; LT_SUC; SUB_SUC]), hyp2, hyp3;
        end;
      qed by LIST_INDUCT_TAC, base3, step3;
    qed by REWRITE_TAC [EL], sufficient2;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

let EL_TL = Miz3_inline.prove
 (`!n. EL n (TL l):A = EL (n + 1) l`,
  ("@binding:lists.ml:572:4:EL_TL:0", {miz|parameter l be (A)list;
forall n. EL n (TL l) = EL (n + 1) l by REWRITE_TAC [GSYM ADD1; EL];
|miz}));;

let EL_CONS = Miz3_inline.prove
 (`!n (h:A) t. EL n (CONS h t) = if n = 0 then h else EL (n - 1) t`,
  ("@binding:lists.ml:576:4:EL_CONS:0", {miz|!n (h:A) t. (EL n (CONS h t) = (if n = 0 then h else EL (n - 1) t))
proof
  forall (h :A) t.
      EL 0 (CONS (h :A) t) = (if 0 = 0 then (h :A) else EL (0 - 1) t) [base] by REWRITE_TAC [EL; HD; TL; NOT_SUC; SUC_SUB1];
  now [step]
    let n be num;
    thus forall (h :A) t.
        EL (SUC n) (CONS (h :A) t) =
        (if SUC n = 0 then (h :A) else EL (SUC n - 1) t) by REWRITE_TAC [EL; HD; TL; NOT_SUC; SUC_SUB1];
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LAST_EL = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> LAST l = EL (LENGTH l - 1) l`,
  ("@binding:lists.ml:580:4:LAST_EL:0", {miz|!(l:(A)list). (~(l = []) ==> LAST l = EL (LENGTH l - 1) l)
proof
  set P = (\l:(A)list. ~(l = []) ==> LAST l = EL (LENGTH l - 1) l);
  (P []) [empty] by SIMP_TAC;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, EL_CONS, LAST, LENGTH, LENGTH_EQ_NIL, SUC_SUB1, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let HD_APPEND = Miz3_inline.prove
 (`!l m:A list. HD(APPEND l m) = if l = [] then HD m else HD l`,
  ("@binding:lists.ml:586:4:HD_APPEND:0", {miz|!(l:(A)list) m. (HD (APPEND l m) = (if l = [] then HD m else HD l))
proof
  set P = (\l:(A)list. forall m. HD (APPEND l m) = (if l = [] then HD m else HD l));
  (P []) [empty] by SIMP_TAC, APPEND;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, APPEND, HD, NOT_CONS_NIL, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let CONS_HD_TL = Miz3_inline.prove
 (`!l:A list. ~(l = []) ==> l = CONS (HD l) (TL l)`,
  ("@binding:lists.ml:590:4:CONS_HD_TL:0", {miz|!(l:(A)list). (~(l = []) ==> l = CONS (HD l) (TL l))
proof
  set P = (\l:(A)list. ~(l = []) ==> l = CONS (HD l) (TL l));
  (P []) [empty] by SIMP_TAC;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, HD, TL, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let EL_MAP = Miz3_inline.prove
 (`!(f:A->B) n l. n < LENGTH l ==> EL n (MAP f l) = f(EL n l)`,
  ("@binding:lists.ml:594:4:EL_MAP:0", {miz|!(f:A->B) n l. (n < LENGTH l ==> EL n (MAP f l) = f (EL n l))
proof
  let f be A->B;
  forall l. 0 < LENGTH l ==> EL 0 (MAP f l) = f (EL 0 l) [base]
  proof
    0 < LENGTH ([] :(A)list)
    ==> EL 0 (MAP f ([] :(A)list)) = f (EL 0 ([] :(A)list)) [base2] by ASM_REWRITE_TAC [LENGTH; CONJUNCT1 LT; LT_0; EL; HD; TL; MAP; LT_SUC];
    now [step]
      let h be A;
      let t be (A)list;
      thus 0 < LENGTH (CONS h t) ==> EL 0 (MAP f (CONS h t)) = f (EL 0 (CONS h t)) by ASM_REWRITE_TAC [LENGTH; CONJUNCT1 LT; LT_0; EL; HD; TL; MAP; LT_SUC];
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let n be num;
    assume forall l. n < LENGTH l ==> EL n (MAP f l) = f (EL n l) [hyp2];
    thus forall l. SUC n < LENGTH l ==> EL (SUC n) (MAP f l) = f (EL (SUC n) l)
    proof
      SUC n < LENGTH ([] :(A)list)
      ==> EL (SUC n) (MAP f ([] :(A)list)) = f (EL (SUC n) ([] :(A)list)) [base3] by ASM_REWRITE_TAC [LENGTH; CONJUNCT1 LT; LT_0; EL; HD; TL; MAP; LT_SUC];
      now [step3]
        let h be A;
        let t be (A)list;
        thus SUC n < LENGTH (CONS h t)
        ==> EL (SUC n) (MAP f (CONS h t)) = f (EL (SUC n) (CONS h t)) by ASM_REWRITE_TAC [LENGTH; CONJUNCT1 LT; LT_0; EL; HD; TL; MAP; LT_SUC], hyp2;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

let MAP_REVERSE = Miz3_inline.prove
 (`!(f:A->B) l. REVERSE(MAP f l) = MAP f (REVERSE l)`,
  ("@binding:lists.ml:599:4:MAP_REVERSE:0", {miz|!(f:A->B) l. (REVERSE (MAP f l) = MAP f (REVERSE l))
proof
  let f be A->B;
  set P = (\l:(A)list. REVERSE (MAP f l) = MAP f (REVERSE l));
  (P []) [empty] by SIMP_TAC, MAP, REVERSE;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, MAP, MAP_APPEND, REVERSE, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let ALL_FILTER = Miz3_inline.prove
 (`!P Q l:A list. ALL P (FILTER Q l) <=> ALL (\x. Q x ==> P x) l`,
  ("@binding:lists.ml:604:4:ALL_FILTER:0", {miz|!(P:A->bool) Q l. (ALL P (FILTER Q l) <=> ALL (\x. Q x ==> P x) l)
proof
  let P be A->bool;
  let Q be A->bool;
  (ALL P (FILTER Q []) <=> ALL (\x. Q x ==> P x) []) [base] by REWRITE_TAC [ALL; FILTER];
  now [step]
    let h be A;
    let t be (A)list;
    assume ALL P (FILTER Q t) <=> ALL (\x. Q x ==> P x) t [hyp];
    thus ALL P (FILTER Q (CONS h t)) <=> ALL (\x. Q x ==> P x) (CONS h t)
    proof
      ALL P (if Q h then CONS h (FILTER Q t) else FILTER Q t) <=>
      (Q h ==> P h) /\ ALL (\x. Q x ==> P x) t [sufficient]
      proof
        cases;
        suppose Q h [case_hyp];
        qed by ASM_REWRITE_TAC [ALL], hyp, case_hyp;
        suppose ~Q h [case_hyp2];
        qed by ASM_REWRITE_TAC [ALL], hyp, case_hyp2;
      end;
    qed by REWRITE_TAC [ALL; FILTER], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let APPEND_SING = Miz3_inline.prove
 (`!(h:A) t. APPEND [h] t = CONS h t`,
  ("@binding:lists.ml:610:4:APPEND_SING:0", {miz|!(h:A) t. (APPEND [h] t = CONS h t) by REWRITE_TAC [APPEND];
|miz}));;

let MEM_APPEND_DECOMPOSE_LEFT = Miz3_inline.prove
 (`!x:A l. MEM x l <=> ?l1 l2. ~(MEM x l1) /\ l = APPEND l1 (CONS x l2)`,
  ("@binding:lists.ml:614:4:MEM_APPEND_DECOMPOSE_LEFT:0", {miz|!(x:A) l. (MEM x l <=> (exists l1 l2. ~MEM x l1 /\ l = APPEND l1 (CONS x l2)))
proof
  forall (x :A) l.
      (MEM (x :A) l
       ==> (exists l1 l2.
                ~MEM (x :A) l1 /\ l = APPEND l1 (CONS (x :A) l2))) /\
      ((exists l1 l2. ~MEM (x :A) l1 /\ l = APPEND l1 (CONS (x :A) l2))
       ==> MEM (x :A) l) [sufficient]
  proof
    forall (x :A) l.
        MEM (x :A) l
        ==> (exists l1 l2.
                 ~MEM (x :A) l1 /\ l = APPEND l1 (CONS (x :A) l2)) [sufficient2]
    proof
      let x be A;
      (MEM x [] ==> (exists l1 l2. ~MEM x l1 /\ [] = APPEND l1 (CONS x l2))) /\
      (forall a0 a1.
           (MEM x a1
            ==> (exists l1 l2. ~MEM x l1 /\ a1 = APPEND l1 (CONS x l2)))
           ==> MEM x (CONS a0 a1)
           ==> (exists l1 l2.
                    ~MEM x l1 /\ CONS a0 a1 = APPEND l1 (CONS x l2))) [sufficient3]
      proof
        forall a0 a1.
            (MEM x a1
             ==> (exists l1 l2. ~MEM x l1 /\ a1 = APPEND l1 (CONS x l2)))
            ==> x = a0 \/ MEM x a1
            ==> (exists l1 l2. ~MEM x l1 /\ CONS a0 a1 = APPEND l1 (CONS x l2)) [sufficient4]
        proof
          now [sufficient5]
            let y be A;
            let l be (A)list;
            thus (MEM x l ==> (exists l1 l2. ~MEM x l1 /\ l = APPEND l1 (CONS x l2)))
            ==> x = y \/ MEM x l
            ==> (exists l1 l2. ~MEM x l1 /\ CONS y l = APPEND l1 (CONS x l2))
            proof
              cases;
              suppose x = y [case_hyp];
              qed by ASM_MESON_TAC [MEM; APPEND], case_hyp;
              suppose ~(x = y) [case_hyp2];
              qed by ASM_MESON_TAC [MEM; APPEND], case_hyp2;
            end;
          end;
        qed by MAP_EVERY X_GEN_TAC [`y:A`; `l:A list`], sufficient5;
      qed by REWRITE_TAC [MEM], sufficient4;
    qed by MATCH_MP_TAC list_INDUCT, sufficient3;
  qed by SIMP_TAC [LEFT_IMP_EXISTS_THM; MEM_APPEND; MEM], sufficient2;
qed by REWRITE_TAC [TAUT `(p <=> q) <=> (p ==> q) /\ (q ==> p)`], sufficient;
|miz}));;

let MEM_APPEND_DECOMPOSE = Miz3_inline.prove
 (`!x:A l. MEM x l <=> ?l1 l2. l = APPEND l1 (CONS x l2)`,
  ("@binding:lists.ml:622:4:MEM_APPEND_DECOMPOSE:0", {miz|!(x:A) l. (MEM x l <=> (exists l1 l2. l = APPEND l1 (CONS x l2)))
proof
  forall (x :A) l.
      MEM (x :A) l ==> (exists l1 l2. l = APPEND l1 (CONS (x :A) l2)) [sufficient2] by (ONCE_REWRITE_TAC [MEM_APPEND_DECOMPOSE_LEFT] THEN MESON_TAC []);
  forall (x :A) l.
      (MEM (x :A) l ==> (exists l1 l2. l = APPEND l1 (CONS (x :A) l2))) /\
      ((exists l1 l2. l = APPEND l1 (CONS (x :A) l2)) ==> MEM (x :A) l) [sufficient] by SIMP_TAC [LEFT_IMP_EXISTS_THM; MEM_APPEND; MEM], sufficient2;
qed by REWRITE_TAC [TAUT `(p <=> q) <=> (p ==> q) /\ (q ==> p)`], sufficient;
|miz}));;

let PAIRWISE_APPEND = Miz3_inline.prove
 (`!R:A->A->bool l m.
        PAIRWISE R (APPEND l m) <=>
        PAIRWISE R l /\ PAIRWISE R m /\ (!x y. MEM x l /\ MEM y m ==> R x y)`,
  ("@binding:lists.ml:628:4:PAIRWISE_APPEND:0", {miz|!(R:A->A->bool) l m. (PAIRWISE R (APPEND l m) <=>
PAIRWISE R l /\
PAIRWISE R m /\
(forall x y. MEM x l /\ MEM y m ==> R x y))
proof
  let R be A->A->bool;
  (forall m.
       PAIRWISE R (APPEND [] m) <=>
       PAIRWISE R [] /\
       PAIRWISE R m /\
       (forall x y. MEM x [] /\ MEM y m ==> R x y)) /\
  (forall a0 a1.
       (forall m.
            PAIRWISE R (APPEND a1 m) <=>
            PAIRWISE R a1 /\
            PAIRWISE R m /\
            (forall x y. MEM x a1 /\ MEM y m ==> R x y))
       ==> (forall m.
                PAIRWISE R (APPEND (CONS a0 a1) m) <=>
                PAIRWISE R (CONS a0 a1) /\
                PAIRWISE R m /\
                (forall x y. MEM x (CONS a0 a1) /\ MEM y m ==> R x y))) [sufficient] by (REWRITE_TAC [APPEND; PAIRWISE; MEM; ALL_APPEND; GSYM ALL_MEM] THEN MESON_TAC []);
qed by MATCH_MP_TAC list_INDUCT, sufficient;
|miz}));;

let PAIRWISE_MAP = Miz3_inline.prove
 (`!R f:A->B l.
        PAIRWISE R (MAP f l) <=> PAIRWISE (\x y. R (f x) (f y)) l`,
  ("@binding:lists.ml:636:4:PAIRWISE_MAP:0", {miz|!R (f:A->B) l. (PAIRWISE R (MAP f l) <=> PAIRWISE (\x y. R (f x) (f y)) l)
proof
  let R be B->B->bool;
  let f be A->B;
  set P = (\l:(A)list. PAIRWISE R (MAP f l) <=> PAIRWISE (\x y. R (f x) (f y)) l);
  (P []) [empty] by SIMP_TAC, MAP, PAIRWISE;
  now [step]
    let h be A;
    let t be (A)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL_MAP, MAP, PAIRWISE, o_DEF, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}));;

let PAIRWISE_IMPLIES = Miz3_inline.prove
 (`!R:A->A->bool R' l.
        PAIRWISE R l /\ (!x y. MEM x l /\ MEM y l /\ R x y ==> R' x y)
        ==> PAIRWISE R' l`,
  ("@binding:lists.ml:642:4:PAIRWISE_IMPLIES:0", {miz|!(R:A->A->bool) R' l. (PAIRWISE R l /\ (forall x y. MEM x l /\ MEM y l /\ R x y ==> R' x y)
==> PAIRWISE R' l)
proof
  let R be A->A->bool;
  let R' be A->A->bool;
  (PAIRWISE R [] /\
   (forall x y. MEM x [] /\ MEM y [] /\ R x y ==> R' x y)
   ==> PAIRWISE R' []) /\
  (forall a0 a1.
       (PAIRWISE R a1 /\
        (forall x y. MEM x a1 /\ MEM y a1 /\ R x y ==> R' x y)
        ==> PAIRWISE R' a1)
       ==> PAIRWISE R (CONS a0 a1) /\
           (forall x y.
                MEM x (CONS a0 a1) /\ MEM y (CONS a0 a1) /\ R x y
                ==> R' x y)
       ==> PAIRWISE R' (CONS a0 a1)) [sufficient] by (REWRITE_TAC [PAIRWISE; GSYM ALL_MEM; MEM] THEN MESON_TAC []);
qed by MATCH_MP_TAC list_INDUCT, sufficient;
|miz}));;

let PAIRWISE_TRANSITIVE = Miz3_inline.prove
 (`!R x y:A l.
      (!x y z. R x y /\ R y z ==> R x z)
      ==> (PAIRWISE R (CONS x (CONS y l)) <=> R x y /\ PAIRWISE R (CONS y l))`,
  ("@binding:lists.ml:649:4:PAIRWISE_TRANSITIVE:0", {miz|!(R:A->A->bool) x y l. ((forall x y z. R x y /\ R y z ==> R x z)
==> (PAIRWISE R (CONS x (CONS y l)) <=> R x y /\ PAIRWISE R (CONS y l)))
proof
  let R be A->A->bool;
  let x y be A;
  let l be (A)list;
  assume forall x y z. R x y /\ R y z ==> R x z [hyp];
  R x y /\ PAIRWISE R l ==> ALL (R y) l ==> ALL (R x) l [sufficient]
  proof
    assume R x y /\ PAIRWISE R l [hyp2];
    forall x'. MEM x' l ==> R y x' ==> R x x' [sufficient2] by ASM_MESON_TAC [], hyp, hyp2;
  qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] ALL_IMP), sufficient2;
qed by REWRITE_TAC
  [PAIRWISE;
  ALL;
  GSYM CONJ_ASSOC;
  TAUT
    `(p /\ q /\ r /\ s <=> p /\ r /\ s) <=>
                    p /\ s ==> r ==> q`], sufficient;
|miz}));;

let LENGTH_LIST_OF_SEQ = Miz3_inline.prove
 (`!s:num->A n. LENGTH(list_of_seq s n) = n`,
  ("@binding:lists.ml:660:4:LENGTH_LIST_OF_SEQ:0", {miz|!(s:num->A) n. (LENGTH (list_of_seq s n) = n)
proof
  let s be num->A;
  LENGTH (list_of_seq s 0) = 0 [base] by ASM_REWRITE_TAC [list_of_seq; LENGTH; LENGTH_APPEND; ADD_CLAUSES];
  now [step]
    let n be num;
    assume LENGTH (list_of_seq s n) = n [hyp];
    thus LENGTH (list_of_seq s (SUC n)) = SUC n by ASM_REWRITE_TAC [list_of_seq; LENGTH; LENGTH_APPEND; ADD_CLAUSES], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let EL_LIST_OF_SEQ = Miz3_inline.prove
 (`!s:num->A m n. m < n ==> EL m (list_of_seq s n) = s m`,
  ("@binding:lists.ml:665:4:EL_LIST_OF_SEQ:0", {miz|!(s:num->A) m n. (m < n ==> EL m (list_of_seq s n) = s m)
proof
  let s be num->A;
  forall n m. m < n ==> EL m (list_of_seq s n) = s m [sufficient]
  proof
    forall m. m < 0 ==> EL m (list_of_seq s 0) = s m [base] by REWRITE_TAC [list_of_seq; LT; EL_APPEND; LENGTH_LIST_OF_SEQ];
    now [step]
      let n be num;
      assume forall m. m < n ==> EL m (list_of_seq s n) = s m [hyp];
      thus forall m. m < SUC n ==> EL m (list_of_seq s (SUC n)) = s m
      proof
        forall m.
            m = n \/ m < n
            ==> (if m < n then EL m (list_of_seq s n) else EL (m - n) [s n]) =
                s m [sufficient2]
        proof
          now [first]
            let m be num;
            assume m = n [hyp2];
            thus (if m < n then EL m (list_of_seq s n) else EL (m - n) [s n]) = s m by ASM_SIMP_TAC [SUB_REFL; EL; HD; LT_REFL], hyp2;
          end;
          now [second]
            let m be num;
            assume m < n [hyp3];
            thus (if m < n then EL m (list_of_seq s n) else EL (m - n) [s n]) = s m by ASM_SIMP_TAC [SUB_REFL; EL; HD; LT_REFL], hyp, hyp3;
          end;
        qed by REPEAT STRIP_TAC, hyp, first, second;
      qed by REWRITE_TAC [list_of_seq; LT; EL_APPEND; LENGTH_LIST_OF_SEQ], sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

let LIST_OF_SEQ_EQ_NIL = Miz3_inline.prove
 (`!s:num->A n. list_of_seq s n = [] <=> n = 0`,
  ("@binding:lists.ml:672:4:LIST_OF_SEQ_EQ_NIL:0", {miz|!(s:num->A) n. (list_of_seq s n = [] <=> n = 0) by REWRITE_TAC [GSYM LENGTH_EQ_NIL; LENGTH_LIST_OF_SEQ; LENGTH];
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
  let pthc = Miz3_inline.prove
   (`LENGTH(t:A list) = LENGTH t + 0 /\
     LENGTH([]:A list) + n = n /\
     LENGTH(CONS (h:A) t) + n = LENGTH t + SUC n`,
    ("@binding:lists.ml:752:13:__miz3_local_28280:0", {miz|parameter h be A;
parameter t be (A)list;
parameter n be num;
LENGTH t = LENGTH t + 0 /\
LENGTH ([] :(A)list) + n = n /\
LENGTH (CONS h t) + n = LENGTH t + SUC n by REWRITE_TAC [LENGTH; ADD_CLAUSES];
|miz})) in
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
  let pthc = Miz3_inline.prove
    (`EL 0 (CONS (h:A) t) = h /\
      (n = SUC m ==> EL n (CONS h t) = EL m t)`,
    ("@binding:lists.ml:781:13:__miz3_local_29450:0", {miz|parameter n m be num;
parameter h be A;
parameter t be (A)list;
EL 0 (CONS h t) = h /\ (n = SUC m ==> EL n (CONS h t) = EL m t) by SIMP_TAC [EL; HD; TL];
|miz})) in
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
  let pthc = Miz3_inline.prove
   (`l:A list = APPEND l [] /\
     APPEND (REVERSE []) l:A list = l /\
     APPEND (REVERSE (CONS h t)) l = APPEND (REVERSE t) (CONS h l)`,
    ("@binding:lists.ml:810:13:__miz3_local_30610:0", {miz|parameter t l be (A)list;
parameter h be A;
l = APPEND l [] /\
APPEND (REVERSE []) l = l /\
APPEND (REVERSE (CONS h t)) l = APPEND (REVERSE t) (CONS h l) by SIMP_TAC [APPEND; APPEND_NIL; REVERSE; GSYM APPEND_ASSOC];
|miz})) in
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
  let pthc = Miz3_inline.prove
   (`l:A list = APPEND l [] /\
     APPEND (list_of_seq f 0) l:A list = l /\
     (n = SUC m
      ==> APPEND (list_of_seq f n) l =
          APPEND (list_of_seq f m) (CONS (f m) l))`,
    ("@binding:lists.ml:837:13:__miz3_local_31707:0", {miz|parameter n m be num;
parameter f be num->A;
parameter l be (A)list;
l = APPEND l [] /\
APPEND (list_of_seq f 0) l = l /\
(n = SUC m
 ==> APPEND (list_of_seq f n) l =
     APPEND (list_of_seq f m) (CONS (f m) l)) by SIMP_TAC [APPEND; APPEND_NIL; list_of_seq; GSYM APPEND_ASSOC];
|miz})) in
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

(* ========================================================================= *)
(* Birkhoff's theorem and canonical version for congruence closure.          *)
(* ========================================================================= *)

let ALL2_SYM = Miz3_inline.prove
 (`!l1 l2. ALL2 P l1 l2 <=> ALL2 (\x y. P y x) l2 l1`,
  ("@binding:Logic/birkhoff.ml:5:4:ALL2_SYM:0", {miz|parameter P be ?244206->?244205->bool;
!l1 l2. ALL2 P l1 l2 = ALL2 (\x y. P y x) l2 l1 [1]
proof
  (ALL2 P [] [] = ALL2 (\x y. P y x) [] []) [2]
    by ASM_REWRITE_TAC [ALL2];
  (!h t.
      ALL2 P [] t = ALL2 (\x y. P y x) t []
      ==> ALL2 P [] (CONS h t) = ALL2 (\x y. P y x) (CONS h t) []) [3]
  proof
    let h be ?244205;
    let t be (?244205)list;
    assume (ALL2 P [] t = ALL2 (\x y. P y x) t []) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2]),4;
  (!l2. ALL2 P [] l2 = ALL2 (\x y. P y x) l2 []) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !h t.
      (!l2. ALL2 P t l2 = ALL2 (\x y. P y x) l2 t)
      ==> (!l2.
               ALL2 P (CONS h t) l2 = ALL2 (\x y. P y x) l2 (CONS h t)) [6]
  proof
    let h be ?244206;
    let t be (?244206)list;
    assume !l2. ALL2 P t l2 = ALL2 (\x y. P y x) l2 t [7];
    ALL2 P (CONS h t) [] = ALL2 (\x y. P y x) [] (CONS h t) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2]),7;
    !h' t'.
    ALL2 P (CONS h t) t' = ALL2 (\x y. P y x) t' (CONS h t)
    ==> ALL2 P (CONS h t) (CONS h' t') =
    ALL2 (\x y. P y x) (CONS h' t') (CONS h t) [9]
    proof
      let h' be ?244205;
      let t' be (?244205)list;
      assume ALL2 P (CONS h t) t' = ALL2 (\x y. P y x) t' (CONS h t) [10];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ALL2]),7,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let MAP_EQ_ALL2 = Miz3_inline.prove
 (`!f l1 l2. ALL2 (\x y. f x = f y) l1 l2 ==> (MAP f l1 = MAP f l2)`,
  ("@binding:Logic/birkhoff.ml:9:4:MAP_EQ_ALL2:0", {miz|(!(f :?244235->?244246).
 !l1 l2. ALL2 (\x y. f x = f y) l1 l2 ==> MAP f l1 = MAP f l2) [1]
proof
  let f be ?244235->?244246;
  (ALL2 (\x y. f x = f y) [] [] ==> MAP f [] = MAP f []) [2]
    by ASM_SIMP_TAC [ALL2; MAP; CONS_11];
  !h t.
      (ALL2 (\x y. f x = f y) [] t ==> MAP f [] = MAP f t)
      ==> ALL2 (\x y. f x = f y) [] (CONS h t)
      ==> MAP f [] = MAP f (CONS h t) [3]
  proof
    let h be ?244235;
    let t be (?244235)list;
    assume ALL2 (\x y. f x = f y) [] t ==> MAP f [] = MAP f t [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ALL2; MAP; CONS_11]),4;
  !l2. ALL2 (\x y. f x = f y) [] l2 ==> MAP f [] = MAP f l2 [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !h t.
      (!l2. ALL2 (\x y. f x = f y) t l2 ==> MAP f t = MAP f l2)
      ==> (!l2.
               ALL2 (\x y. f x = f y) (CONS h t) l2
               ==> MAP f (CONS h t) = MAP f l2) [6]
  proof
    let h be ?244235;
    let t be (?244235)list;
    assume !l2. ALL2 (\x y. f x = f y) t l2 ==> MAP f t = MAP f l2 [7];
    (ALL2 (\x y. f x = f y) (CONS h t) [] ==> MAP f (CONS h t) = MAP f []) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ALL2; MAP; CONS_11]),7;
    !h' t'.
    (ALL2 (\x y. f x = f y) (CONS h t) t' ==> MAP f (CONS h t) = MAP f t')
    ==> ALL2 (\x y. f x = f y) (CONS h t) (CONS h' t')
    ==> MAP f (CONS h t) = MAP f (CONS h' t') [9]
    proof
      let h' be ?244235;
      let t' be (?244235)list;
      assume ALL2 (\x y. f x = f y) (CONS h t) t'
             ==> MAP f (CONS h t) = MAP f t' [10];
      ALL2 (\x y. f x = f y) t t' ==> f h = f h' ==> MAP f t = MAP f t' [11]
      proof
        assume ALL2 (\x y. f x = f y) t t' [12];
        assume f h = f h' [13];
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,10,13,12,12;
      f h = f h' /\ ALL2 (\x y. f x = f y) t t' ==> MAP f t = MAP f t' [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),7,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ALL2; MAP; CONS_11]),7,10,14;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let FORMSUBST_EQ = Miz3_inline.prove
 (`!i s t. formsubst i (s === t) = (termsubst i s === termsubst i t)`,
  ("@binding:Logic/birkhoff.ml:15:4:FORMSUBST_EQ:0", {miz|forall i s t. formsubst i (s === t) = termsubst i s === termsubst i t by REWRITE_TAC [Equal_DEF; formsubst; MAP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Avoid tedious language details, for sake of simplicity.                   *)
(* ------------------------------------------------------------------------- *)

let TERMS_UNIV = Miz3_inline.prove
 (`terms UNIV = UNIV`,
  ("@binding:Logic/birkhoff.ml:23:4:TERMS_UNIV:0", {miz|terms (:num#num) = (:term)
proof
  forall s l. ALL (terms (:num#num)) l ==> terms (:num#num) (Fn s l) [sufficient5]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (terms (:num#num)) l [hyp];
    s,LENGTH l IN (:num#num) /\ ALL (terms (:num#num)) l [sufficient6] by ASM_REWRITE_TAC [IN_UNIV], hyp;
  qed by MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL terms_RULES)), sufficient6;
  forall s l.
      ALL (\x. terms (:num#num) x) l ==> terms (:num#num) (Fn s l) [sufficient4] by CONV_TAC (ONCE_DEPTH_CONV ETA_CONV), sufficient5;
  (forall v. terms (:num#num) (V v)) /\
  (forall s l.
       ALL (\x. terms (:num#num) x) l ==> terms (:num#num) (Fn s l)) [sufficient3] by REWRITE_TAC [terms_RULES], sufficient4;
  forall x. terms (:num#num) x [sufficient2] by MATCH_MP_TAC term_INDUCT, sufficient3;
  forall x. x IN terms (:num#num) [sufficient] by REWRITE_TAC [IN], sufficient2;
qed by REWRITE_TAC [IN_UNIV; EXTENSION], sufficient;
|miz}));;

let FUNCTIONS_UNIV = Miz3_inline.prove
 (`functions UNIV = UNIV`,
  ("@binding:Logic/birkhoff.ml:31:4:FUNCTIONS_UNIV:0", {miz|functions (:form) = (:num#num) [1]
proof
  !f n. ?t. (?f. t = functions_form f) /\ f,n IN t [2]
  proof
    let f n be num;
    !p x.
    (?f'.
    functions_form (Atom p [Fn f (REPLICATE n (V x))]) =
    functions_form f') /\
    f,n IN functions_form (Atom p [Fn f (REPLICATE n (V x))]) [3]
    proof
      let p x be num;
      !p.
          (f,n) INSERT
          LIST_UNION (MAP functions_term (REPLICATE n (V x))) =
          functions_form (Atom p [Fn f (REPLICATE n (V x))]) [4]
      proof
        let p be num;
        (f,n) INSERT
        LIST_UNION (MAP functions_term (REPLICATE n (V x))) =
        functions_term (Fn f (REPLICATE n (V x))) [5]
          by REWRITE_TAC [functions_term; IN_INSERT; LENGTH_REPLICATE];
      qed
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; MAP; LIST_UNION; UNION_EMPTY]),5;
      ?f'.
          (f,n) INSERT
          LIST_UNION (MAP functions_term (REPLICATE n (V x))) =
          functions_form f' [6]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Atom p [Fn f (REPLICATE n (V x))]")),4;
      (?f'.
           functions_term (Fn f (REPLICATE n (V x))) =
           functions_form f') /\
      f,n IN functions_term (Fn f (REPLICATE n (V x))) [7]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; IN_INSERT; LENGTH_REPLICATE]),6;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; MAP; LIST_UNION; UNION_EMPTY]),7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "functions_form(Atom p [Fn f (REPLICATE n (V x))])")),3;
  !p1 p2. ?t. (?f. t = functions_form f) /\ p1,p2 IN t [8]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "n:num"]),2;
  !x. ?t. (?f. t = functions_form f) /\ x IN t [9]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [FORALL_PAIR_THM]),8;
  !x. x IN functions (:form) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions; IN_UNIONS; IN_ELIM_THM; IN_UNIV]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIV; EXTENSION]),10;
|miz}));;

let PREDICATES_UNIV = Miz3_inline.prove
 (`predicates UNIV = UNIV`,
  ("@binding:Logic/birkhoff.ml:44:4:PREDICATES_UNIV:0", {miz|predicates (:form) = (:num#num) [1]
proof
  !p n. ?t. (?f. t = predicates_form f) /\ p,n IN t [2]
  proof
    let p n be num;
    !x.
    (?f. predicates_form (Atom p (REPLICATE n (V x))) = predicates_form f) /\
    p,n IN predicates_form (Atom p (REPLICATE n (V x))) [3]
    proof
      let x be num;
      !x. {(p,n)} = predicates_form (Atom p (REPLICATE n (V x))) [4]
      proof
        let x be num;
      qed by REWRITE_TAC [predicates_form; LENGTH_REPLICATE; IN_INSERT];
      ?f. {(p,n)} = predicates_form f [5]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "Atom p (REPLICATE n (V x))")),4;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [predicates_form; LENGTH_REPLICATE; IN_INSERT]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "predicates_form(Atom p (REPLICATE n (V x)))")),3;
  !p1 p2. ?t. (?f. t = predicates_form f) /\ p1,p2 IN t [6]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "n:num"]),2;
  !x. ?t. (?f. t = predicates_form f) /\ x IN t [7]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [FORALL_PAIR_THM]),6;
  !x. x IN predicates (:form) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [predicates; IN_UNIONS; IN_ELIM_THM; IN_UNIV]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIV; EXTENSION]),8;
|miz}));;

let LANGUAGE_UNIV = Miz3_inline.prove
 (`language UNIV = UNIV,UNIV`,
  ("@binding:Logic/birkhoff.ml:55:4:LANGUAGE_UNIV:0", {miz|language (:form) = (:num#num),(:num#num) by REWRITE_TAC [language; FUNCTIONS_UNIV; PREDICATES_UNIV];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial properties of object equality.                                    *)
(* ------------------------------------------------------------------------- *)

let EQUAL_INJ = Miz3_inline.prove
 (`!s t u v. ((s === t) = (u === v)) <=> (s = u) /\ (t = v)`,
  ("@binding:Logic/birkhoff.ml:63:4:EQUAL_INJ:0", {miz|forall s t u v. s === t = u === v <=> s = u /\ t = v by REWRITE_TAC [Equal_DEF; form_INJ; CONS_11];
|miz}));;

let EQUAL_INJ_ALT = Miz3_inline.prove
 (`!s t u v. ((s === t) = (u === v)) <=> (u = s) /\ (v = t)`,
  ("@binding:Logic/birkhoff.ml:67:4:EQUAL_INJ_ALT:0", {miz|forall s t u v. s === t = u === v <=> u = s /\ v = t by REWRITE_TAC [EQUAL_INJ; EQ_SYM_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Provability.                                                              *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|-",(11,"right"));;

let provable_RULES,provable_INDUCT,provable_CASES = new_inductive_definition
  `(!s t. s === t IN E ==> E |- s === t) /\
   (!t. E |- t === t) /\
   (!s t. E |- s === t ==> E |- t === s) /\
   (!s t u. E |- s === t /\ E |- t === u ==> E |- s === u) /\
   (!f a b. ALL2 (\l r. E |- l === r) a b ==> E |- Fn f a === Fn f b) /\
   (!s t i. E |- s === t ==> E |- formsubst i (s === t))`;;

(* ------------------------------------------------------------------------- *)
(* Weakly canonical provability: instantiation and symmetry at leaves.       *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|--",(11,"right"));;

let wcprovable_RULES,wcprovable_INDUCT,wcprovable_CASES =
  new_inductive_definition
   `(!s t i. s === t IN E ==> E |-- formsubst i (s === t)) /\
    (!s t i. s === t IN E ==> E |-- formsubst i (t === s)) /\
    (!t. E |-- t === t) /\
    (!s t u. E |-- s === t /\ E |-- t === u ==> E |-- s === u) /\
    (!f a b. ALL2 (\l r. E |-- l === r) a b ==> E |-- Fn f a === Fn f b)`;;

(* ------------------------------------------------------------------------- *)
(* Equivalence (fairly easy).                                                *)
(* ------------------------------------------------------------------------- *)

let WCPROVABLE_SYM = Miz3_inline.prove
 (`!E a. E |-- a ==> !s t. (a = (s === t)) ==> E |-- t === s`,
  ("@binding:Logic/birkhoff.ml:103:4:WCPROVABLE_SYM:0", {miz|forall E a. E |-- a ==> (forall s t. a = s === t ==> E |-- t === s)
proof
  let E be form->bool;
  forall s t i.
      s === t IN E
      ==> (forall s' t'.
               formsubst i (s === t) = s' === t' ==> E |-- t' === s') [branch]
  proof
    forall s t i. s === t IN E ==> E |-- termsubst i t === termsubst i s [sufficient5] by REWRITE_TAC [GSYM FORMSUBST_EQ; wcprovable_RULES];
    forall s t i.
        s === t IN E
        ==> (forall s' t'.
                 termsubst i s === termsubst i t = s' === t'
                 ==> E |-- t' === s') [sufficient4] by SIMP_TAC
      [EQUAL_INJ_ALT;
      LEFT_FORALL_IMP_THM;
      RIGHT_EXISTS_AND_THM;
      LEFT_EXISTS_AND_THM;
      EXISTS_REFL], sufficient5;
  qed by REWRITE_TAC [FORMSUBST_EQ], sufficient4;
  forall s t i.
      s === t IN E
      ==> (forall s' t'.
               formsubst i (t === s) = s' === t' ==> E |-- t' === s') [branch2]
  proof
    forall s t i. s === t IN E ==> E |-- termsubst i s === termsubst i t [sufficient7] by REWRITE_TAC [GSYM FORMSUBST_EQ; wcprovable_RULES];
    forall s t i.
        s === t IN E
        ==> (forall s' t'.
                 termsubst i t === termsubst i s = s' === t'
                 ==> E |-- t' === s') [sufficient6] by SIMP_TAC
      [EQUAL_INJ_ALT;
      LEFT_FORALL_IMP_THM;
      RIGHT_EXISTS_AND_THM;
      LEFT_EXISTS_AND_THM;
      EXISTS_REFL], sufficient7;
  qed by REWRITE_TAC [FORMSUBST_EQ], sufficient6;
  forall s t u. E |-- t === s /\ E |-- u === t ==> E |-- u === s [branch3] by MESON_TAC [wcprovable_RULES];
  forall f a b.
      ALL2 (\l r. E |-- r === l) a b ==> E |-- Fn f b === Fn f a [branch4] by (ONCE_REWRITE_TAC [GSYM ALL2_SYM] THEN REWRITE_TAC [wcprovable_RULES]);
  (forall s t i.
       s === t IN E
       ==> (forall s' t'.
                formsubst i (s === t) = s' === t' ==> E |-- t' === s')) /\
  (forall s t i.
       s === t IN E
       ==> (forall s' t'.
                formsubst i (t === s) = s' === t' ==> E |-- t' === s')) /\
  (forall s t u. E |-- t === s /\ E |-- u === t ==> E |-- u === s) /\
  (forall f a b.
       ALL2 (\l r. E |-- r === l) a b ==> E |-- Fn f b === Fn f a) [sufficient3] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
  (forall s t i.
       s === t IN E
       ==> (forall s' t'.
                formsubst i (s === t) = s' === t' ==> E |-- t' === s')) /\
  (forall s t i.
       s === t IN E
       ==> (forall s' t'.
                formsubst i (t === s) = s' === t' ==> E |-- t' === s')) /\
  (forall t. E |-- t === t) /\
  (forall s t u. E |-- t === s /\ E |-- u === t ==> E |-- u === s) /\
  (forall f a b.
       ALL2 (\l r. E |-- r === l) a b ==> E |-- Fn f b === Fn f a) [sufficient2] by REWRITE_TAC [wcprovable_RULES], sufficient3;
  (forall s t i.
       s === t IN E
       ==> (forall s' t'.
                formsubst i (s === t) = s' === t' ==> E |-- t' === s')) /\
  (forall s t i.
       s === t IN E
       ==> (forall s' t'.
                formsubst i (t === s) = s' === t' ==> E |-- t' === s')) /\
  (forall t s t'. t === t = s === t' ==> E |-- t' === s) /\
  (forall s t u.
       (forall s' t'. s === t = s' === t' ==> E |-- t' === s') /\
       (forall s t'. t === u = s === t' ==> E |-- t' === s)
       ==> (forall s' t. s === u = s' === t ==> E |-- t === s')) /\
  (forall f a b.
       ALL2 (\l r. forall s t. l === r = s === t ==> E |-- t === s) a b
       ==> (forall s t. Fn f a === Fn f b = s === t ==> E |-- t === s)) [sufficient] by SIMP_TAC
    [EQUAL_INJ_ALT;
    LEFT_FORALL_IMP_THM;
    RIGHT_EXISTS_AND_THM;
    LEFT_EXISTS_AND_THM;
    EXISTS_REFL], sufficient2;
qed by MATCH_MP_TAC wcprovable_INDUCT, sufficient;
|miz}));;

let WCPROVABLE_INST = Miz3_inline.prove
 (`!E a. E |-- a
         ==> !i s t. (a = (s === t)) ==> (E |-- formsubst i (s === t))`,
  ("@binding:Logic/birkhoff.ml:118:4:WCPROVABLE_INST:0", {miz|forall E a.
    E |-- a
    ==> (forall i s t. a = s === t ==> E |-- formsubst i (s === t))
proof
  let E be form->bool;
  forall s t i.
      s === t IN E
      ==> (forall i'.
               E |--
               termsubst (termsubst i' o i) s ===
               termsubst (termsubst i' o i) t) [branch] by SIMP_TAC [GSYM FORMSUBST_EQ; wcprovable_RULES];
  forall s t i.
      s === t IN E
      ==> (forall i'.
               E |--
               termsubst (termsubst i' o i) t ===
               termsubst (termsubst i' o i) s) [branch2] by SIMP_TAC [GSYM FORMSUBST_EQ; wcprovable_RULES];
  forall t i. E |-- termsubst i t === termsubst i t [branch3] by REWRITE_TAC [wcprovable_RULES];
  forall s t u.
      (forall i. E |-- termsubst i s === termsubst i t) /\
      (forall i. E |-- termsubst i t === termsubst i u)
      ==> (forall i. E |-- termsubst i s === termsubst i u) [branch4] by MESON_TAC [wcprovable_RULES];
  forall f a b.
      ALL2 (\l r. forall i. E |-- termsubst i l === termsubst i r) a b
      ==> (forall i. E |-- termsubst i (Fn f a) === termsubst i (Fn f b)) [branch5]
  proof
    let f be num;
    let a b be (term)list;
    assume ALL2 (\l r. forall i. E |-- termsubst i l === termsubst i r) a b [hyp];
    let i be num->term;
    forall x y.
        (\l r. forall i. E |-- termsubst i l === termsubst i r) x y
        ==> (\x y. E |-- termsubst i x === termsubst i y) x y [sufficient8] by SIMP_TAC [];
    ALL2 (\l r. forall i. E |-- termsubst i l === termsubst i r) a b
    ==> ALL2 (\x y. E |-- termsubst i x === termsubst i y) a b [sufficient7] by MATCH_MP_TAC MONO_ALL2, sufficient8;
    ALL2 (\x y. E |-- termsubst i x === termsubst i y) a b [sufficient6] by MATCH_MP_TAC, sufficient7, hyp;
    ALL2 (\l r. E |-- l === r) (MAP (termsubst i) a) (MAP (termsubst i) b) [sufficient5] by REWRITE_TAC [ALL2_MAP2], sufficient6;
    E |-- Fn f (MAP (termsubst i) a) === Fn f (MAP (termsubst i) b) [sufficient4] by MATCH_MP_TAC (last (CONJUNCTS (SPEC_ALL wcprovable_RULES))), sufficient5;
  qed by REWRITE_TAC [termsubst], sufficient4;
  (forall s t i.
       s === t IN E
       ==> (forall i'.
                E |--
                termsubst (termsubst i' o i) s ===
                termsubst (termsubst i' o i) t)) /\
  (forall s t i.
       s === t IN E
       ==> (forall i'.
                E |--
                termsubst (termsubst i' o i) t ===
                termsubst (termsubst i' o i) s)) /\
  (forall t i. E |-- termsubst i t === termsubst i t) /\
  (forall s t u.
       (forall i. E |-- termsubst i s === termsubst i t) /\
       (forall i. E |-- termsubst i t === termsubst i u)
       ==> (forall i. E |-- termsubst i s === termsubst i u)) /\
  (forall f a b.
       ALL2 (\l r. forall i. E |-- termsubst i l === termsubst i r) a b
       ==> (forall i.
                E |-- termsubst i (Fn f a) === termsubst i (Fn f b))) [sufficient3] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4, branch5;
  (forall s t i.
       s === t IN E
       ==> (forall i'.
                E |--
                termsubst i' (termsubst i s) ===
                termsubst i' (termsubst i t))) /\
  (forall s t i.
       s === t IN E
       ==> (forall i'.
                E |--
                termsubst i' (termsubst i t) ===
                termsubst i' (termsubst i s))) /\
  (forall t i. E |-- termsubst i t === termsubst i t) /\
  (forall s t u.
       (forall i. E |-- termsubst i s === termsubst i t) /\
       (forall i. E |-- termsubst i t === termsubst i u)
       ==> (forall i. E |-- termsubst i s === termsubst i u)) /\
  (forall f a b.
       ALL2 (\l r. forall i. E |-- termsubst i l === termsubst i r) a b
       ==> (forall i.
                E |-- termsubst i (Fn f a) === termsubst i (Fn f b))) [sufficient2] by REWRITE_TAC [TERMSUBST_TERMSUBST], sufficient3;
  (forall s t i.
       s === t IN E
       ==> (forall i' s' t'.
                formsubst i (s === t) = s' === t'
                ==> E |-- formsubst i' (s' === t'))) /\
  (forall s t i.
       s === t IN E
       ==> (forall i' s' t'.
                formsubst i (t === s) = s' === t'
                ==> E |-- formsubst i' (s' === t'))) /\
  (forall t i s t'. t === t = s === t' ==> E |-- formsubst i (s === t')) /\
  (forall s t u.
       (forall i s' t'.
            s === t = s' === t' ==> E |-- formsubst i (s' === t')) /\
       (forall i s t'.
            t === u = s === t' ==> E |-- formsubst i (s === t'))
       ==> (forall i s' t.
                s === u = s' === t ==> E |-- formsubst i (s' === t))) /\
  (forall f a b.
       ALL2
       (\l r.
            forall i s t.
                l === r = s === t ==> E |-- formsubst i (s === t))
       a
       b
       ==> (forall i s t.
                Fn f a === Fn f b = s === t
                ==> E |-- formsubst i (s === t))) [sufficient] by SIMP_TAC
    [EQUAL_INJ_ALT;
    LEFT_FORALL_IMP_THM;
    FORMSUBST_EQ;
    RIGHT_EXISTS_AND_THM;
    LEFT_EXISTS_AND_THM;
    EXISTS_REFL], sufficient2;
qed by MATCH_MP_TAC wcprovable_INDUCT, sufficient;
|miz}));;

let WCPROVABLE_PROVABLE = Miz3_inline.prove
 (`!E s t. (E |-- s === t) <=> (E |- s === t)`,
  ("@binding:Logic/birkhoff.ml:135:4:WCPROVABLE_PROVABLE:0", {miz|forall E s t. E |-- s === t <=> E |- s === t
proof
  let E be form->bool;
  (forall a. E |- a ==> (forall s t. a = s === t ==> E |-- s === t)) /\
  (forall a. E |-- a ==> (forall s t. a = s === t ==> E |- s === t)) [sufficient]
  proof
    thus forall a. E |- a ==> (forall s t. a = s === t ==> E |-- s === t)
    proof
      (forall s t. s === t IN E ==> E |-- s === t) /\
      (forall s t. E |-- s === t ==> E |-- t === s) /\
      (forall s t i.
           E |-- s === t
           ==> (forall s' t'.
                    formsubst i (s === t) = s' === t' ==> E |-- s' === t')) [sufficient6] by MESON_TAC
        [FORMSUBST_TRIV;
        wcprovable_RULES;
        Equal_DEF;
        WCPROVABLE_SYM;
        WCPROVABLE_INST];
      (forall s t. s === t IN E ==> E |-- s === t) /\
      (forall t. E |-- t === t) /\
      (forall s t. E |-- s === t ==> E |-- t === s) /\
      (forall s t u. E |-- s === t /\ E |-- t === u ==> E |-- s === u) /\
      (forall f a b.
           ALL2 (\l r. E |-- l === r) a b ==> E |-- Fn f a === Fn f b) /\
      (forall s t i.
           E |-- s === t
           ==> (forall s' t'.
                    formsubst i (s === t) = s' === t' ==> E |-- s' === t')) [sufficient5] by REWRITE_TAC [provable_RULES; wcprovable_RULES], sufficient6;
      (forall s t.
           s === t IN E
           ==> (forall s' t'. s === t = s' === t' ==> E |-- s' === t')) /\
      (forall t s t'. t === t = s === t' ==> E |-- s === t') /\
      (forall s t.
           (forall s' t'. s === t = s' === t' ==> E |-- s' === t')
           ==> (forall s' t'. t === s = s' === t' ==> E |-- s' === t')) /\
      (forall s t u.
           (forall s' t'. s === t = s' === t' ==> E |-- s' === t') /\
           (forall s t'. t === u = s === t' ==> E |-- s === t')
           ==> (forall s' t. s === u = s' === t ==> E |-- s' === t)) /\
      (forall f a b.
           ALL2 (\l r. forall s t. l === r = s === t ==> E |-- s === t) a b
           ==> (forall s t. Fn f a === Fn f b = s === t ==> E |-- s === t)) /\
      (forall s t i.
           (forall s' t'. s === t = s' === t' ==> E |-- s' === t')
           ==> (forall s' t'.
                    formsubst i (s === t) = s' === t' ==> E |-- s' === t')) [sufficient4] by SIMP_TAC
        [EQUAL_INJ_ALT;
        LEFT_FORALL_IMP_THM;
        RIGHT_EXISTS_AND_THM;
        LEFT_EXISTS_AND_THM;
        EXISTS_REFL], sufficient5;
    qed by MATCH_MP_TAC provable_INDUCT, sufficient4;
    thus forall a. E |-- a ==> (forall s t. a = s === t ==> E |- s === t)
    proof
      (forall s t i.
           s === t IN E
           ==> (forall s' t'.
                    formsubst i (s === t) = s' === t' ==> E |- s' === t')) /\
      (forall s t i.
           s === t IN E
           ==> (forall s' t'.
                    formsubst i (t === s) = s' === t' ==> E |- s' === t')) /\
      (forall t. E |- t === t) /\
      (forall s t u. E |- s === t /\ E |- t === u ==> E |- s === u) /\
      (forall f a b.
           ALL2 (\l r. E |- l === r) a b ==> E |- Fn f a === Fn f b) [sufficient3] by (REWRITE_TAC [provable_RULES; wcprovable_RULES] THEN MESON_TAC [FORMSUBST_TRIV; provable_RULES; Equal_DEF]);
      (forall s t i.
           s === t IN E
           ==> (forall s' t'.
                    formsubst i (s === t) = s' === t' ==> E |- s' === t')) /\
      (forall s t i.
           s === t IN E
           ==> (forall s' t'.
                    formsubst i (t === s) = s' === t' ==> E |- s' === t')) /\
      (forall t s t'. t === t = s === t' ==> E |- s === t') /\
      (forall s t u.
           (forall s' t'. s === t = s' === t' ==> E |- s' === t') /\
           (forall s t'. t === u = s === t' ==> E |- s === t')
           ==> (forall s' t. s === u = s' === t ==> E |- s' === t)) /\
      (forall f a b.
           ALL2 (\l r. forall s t. l === r = s === t ==> E |- s === t) a b
           ==> (forall s t. Fn f a === Fn f b = s === t ==> E |- s === t)) [sufficient2] by SIMP_TAC
        [EQUAL_INJ_ALT;
        LEFT_FORALL_IMP_THM;
        RIGHT_EXISTS_AND_THM;
        LEFT_EXISTS_AND_THM;
        EXISTS_REFL], sufficient3;
    qed by MATCH_MP_TAC wcprovable_INDUCT, sufficient2;
  end;
qed by SUBGOAL_THEN
  `(!a. E |- a ==> !s t. (a = (s === t)) ==> E |-- s === t) /\
    (!a. E |-- a ==> !s t. (a = (s === t)) ==> E |- s === t)`
  (fun th -> MESON_TAC [th]), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* R-assoc transitivity chains and congruences maximally pushed down.        *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|---",(11,"right"));;
parse_as_infix("|--_axiom",(11,"right"));;
parse_as_infix("|--_cong",(11,"right"));;
parse_as_infix("|--_achain",(11,"right"));;
parse_as_infix("|--_cchain",(11,"right"));;

let aprovable_RULES,aprovable_INDUCT,aprovable_CASES =
  new_inductive_definition
   `(!s t i. s === t IN E ==> E |--_axiom formsubst i (s === t)) /\
    (!s t i. s === t IN E ==> E |--_axiom formsubst i (t === s))`;;

let cprovable_RULES,cprovable_INDUCT,cprovable_CASES =
  new_inductive_definition
   `(!s t. E |--_axiom s === t ==> E |--_achain s === t) /\
    (!s t. E |--_cong s === t ==> E |--_cchain s === t) /\
    (!s t u. E |--_axiom s === t /\ E |--- t === u ==> E |--_achain s === u) /\
    (!s t u. E |--_cong s === t /\ E |--_achain t === u
             ==> E |--_cchain s === u) /\
    (!f a b. ALL2 (\l r. E |--- l === r) a b
             ==> E |--_cong Fn f a === Fn f b) /\
    (!s t. (s = t) \/ E |--_achain s === t \/ E |--_cchain s === t
           ==> E |--- s === t)`;;

let CPROVABLE_PROVABLE_LEMMA = Miz3_inline.prove
 (`!E a. E |-- a
         ==> E |-- a /\
             E |--- a /\
             !u s t. (a = (s === t))
                     ==> E |--- t === u ==> E |--- s === u`,
  ("@binding:Logic/birkhoff.ml:179:4:CPROVABLE_PROVABLE_LEMMA:0", {miz|!E a.
    E |-- a
    ==> E |-- a /\
        E |--- a /\
        (!u s t. a = s === t ==> E |--- t === u ==> E |--- s === u) [1]
proof
  let E be form->bool;
  !b a f.
      ALL2 (\l r. E |-- l === r) a b /\
      ALL2 (\l r. E |--- l === r) a b /\
      ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u) a b
      ==> E |--- Fn f a === Fn f b /\
          (!u. E |--- Fn f b === u ==> E |--- Fn f a === u) [2]
  proof
    let b a be (term)list;
    let f be num;
    ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u) a b
    ==> ALL2 (\l r. E |--- l === r) a b
    ==> ALL2 (\l r. E |-- l === r) a b
    ==> E |--- Fn f a === Fn f b /\
    (!u. E |--- Fn f b === u ==> E |--- Fn f a === u) [3]
    proof
      assume ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u) a b [4];
      assume ALL2 (\l r. E |--- l === r) a b [5];
      assume ALL2 (\l r. E |-- l === r) a b [6];
      !u. E |--- Fn f b === u ==> E |--- Fn f a === u [7]
      proof
        let u be term;
        E |--_cong Fn f a === Fn f b [8]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (el 4 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,5;
        E |--_cchain Fn f a === Fn f b [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (el 1 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,8;
        E |--_achain Fn f a === Fn f b \/
        E |--_cchain Fn f a === Fn f b [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),6,5,4,9;
        Fn f a = Fn f b \/
        E |--_achain Fn f a === Fn f b \/
        E |--_cchain Fn f a === Fn f b [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),6,5,4,10;
        E |--- Fn f a === Fn f b [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (el 5 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,11;
        Fn f b = u ==> E |--- Fn f a === u [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),6,5,4,12;
        E |--_achain Fn f b === u ==> E |--- Fn f a === u [14]
        proof
          assume E |--_achain Fn f b === u [15];
          E |--_cong Fn f a === Fn f b /\ E |--_achain Fn f b === u [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [cprovable_RULES]),6,5,4,15;
          ?t. E |--_cong Fn f a === t /\ E |--_achain t === u [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Fn f b")),6,5,4,15,16;
          E |--_cchain Fn f a === u [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,15,17;
          E |--_achain Fn f a === u \/ E |--_cchain Fn f a === u [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),6,5,4,15,18;
          Fn f a = u \/
          E |--_achain Fn f a === u \/
          E |--_cchain Fn f a === u [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),6,5,4,15,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (el 5 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,15,20;
        E |--_cchain Fn f b === u ==> E |--- Fn f a === u [21]
        proof
          assume E |--_cchain Fn f b === u [22];
          !f' a' b'.
              ((f' = f /\ a' = b) /\ Fn f' b' = u) /\
              ALL2 (\l r. E |--- l === r) a' b'
              ==> E |--- Fn f a === u [23]
          proof
            let f' be num;
            !a' b'.
                ((f' = f /\ a' = b) /\ Fn f' b' = u) /\
                ALL2 (\l r. E |--- l === r) a' b'
                ==> E |--- Fn f a === u [24]
            proof
              let a' be (term)list;
              !c.
                  ((f' = f /\ a' = b) /\ Fn f' c = u) /\
                  ALL2 (\l r. E |--- l === r) a' c
                  ==> E |--- Fn f a === u [25]
              proof
                let c be (term)list;
                ALL2 (\l r. E |--- l === r) b c
                ==> E |--- Fn f a === Fn f c [26]
                proof
                  assume ALL2 (\l r. E |--- l === r) b c [27];
                  (ALL2 (\l r. E |--- l === r) [] [] /\
                  ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u) []
                  []
                  ==> ALL2 (\l r. E |--- l === r) [] []) [28]
                    by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ALL2]),6,5;
                  !h t.
                      (ALL2 (\l r. E |--- l === r) [] t /\
                       ALL2
                       (\l r. !u. E |--- r === u ==> E |--- l === u)
                       []
                       []
                       ==> ALL2 (\l r. E |--- l === r) [] t)
                      ==> ALL2 (\l r. E |--- l === r) [] (CONS h t) /\
                          ALL2
                          (\l r. !u. E |--- r === u ==> E |--- l === u)
                          []
                          []
                      ==> ALL2 (\l r. E |--- l === r) [] (CONS h t) [29]
                  proof
                    let h be term;
                    let t be (term)list;
                    assume ALL2 (\l r. E |--- l === r) [] t /\
                           ALL2
                           (\l r.
                                !u. E |--- r === u ==> E |--- l === u)
                           []
                           []
                           ==> ALL2 (\l r. E |--- l === r) [] t [30];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ALL2]),6,5,30;
                  !c.
                      ALL2 (\l r. E |--- l === r) [] c /\
                      ALL2
                      (\l r. !u. E |--- r === u ==> E |--- l === u)
                      []
                      []
                      ==> ALL2 (\l r. E |--- l === r) [] c [31]
                    by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),6,5,28,29;
                  !h t.
                      (!c.
                           ALL2 (\l r. E |--- l === r) t c /\
                           ALL2
                           (\l r.
                                !u. E |--- r === u ==> E |--- l === u)
                           []
                           t
                           ==> ALL2 (\l r. E |--- l === r) [] c)
                      ==> (!c.
                               ALL2 (\l r. E |--- l === r) (CONS h t) c /\
                               ALL2
                               (\l r.
                                    !u.
                                        E |--- r === u
                                        ==> E |--- l === u)
                               []
                               (CONS h t)
                               ==> ALL2 (\l r. E |--- l === r) [] c) [32]
                  proof
                    let h be term;
                    let t be (term)list;
                    assume !c.
                               ALL2 (\l r. E |--- l === r) t c /\
                               ALL2
                               (\l r.
                                    !u.
                                        E |--- r === u
                                        ==> E |--- l === u)
                               []
                               t
                               ==> ALL2 (\l r. E |--- l === r) [] c [33];
                    (ALL2 (\l r. E |--- l === r) (CONS h t) [] /\
                    ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u)
                    []
                    (CONS h t)
                    ==> ALL2 (\l r. E |--- l === r) [] []) [34]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ALL2]),6,5,33;
                    !h' t'.
                        (ALL2 (\l r. E |--- l === r) (CONS h t) t' /\
                         ALL2
                         (\l r. !u. E |--- r === u ==> E |--- l === u)
                         []
                         (CONS h t)
                         ==> ALL2 (\l r. E |--- l === r) [] t')
                        ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                            (CONS h' t') /\
                            ALL2
                            (\l r.
                                 !u. E |--- r === u ==> E |--- l === u)
                            []
                            (CONS h t)
                        ==> ALL2 (\l r. E |--- l === r) [] (CONS h' t') [35]
                    proof
                      let h' be term;
                      let t' be (term)list;
                      assume ALL2 (\l r. E |--- l === r) (CONS h t) t' /\
                             ALL2
                             (\l r.
                                  !u. E |--- r === u ==> E |--- l === u)
                             []
                             (CONS h t)
                             ==> ALL2 (\l r. E |--- l === r) [] t' [36];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,33,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,33,34,35;
                  !b c.
                      ALL2 (\l r. E |--- l === r) b c /\
                      ALL2
                      (\l r. !u. E |--- r === u ==> E |--- l === u)
                      []
                      b
                      ==> ALL2 (\l r. E |--- l === r) [] c [37]
                    by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),6,5,31,32;
                  !h t.
                      (!b c.
                           ALL2 (\l r. E |--- l === r) b c /\
                           ALL2
                           (\l r.
                                !u. E |--- r === u ==> E |--- l === u)
                           t
                           b
                           ==> ALL2 (\l r. E |--- l === r) t c)
                      ==> (!b c.
                               ALL2 (\l r. E |--- l === r) b c /\
                               ALL2
                               (\l r.
                                    !u.
                                        E |--- r === u
                                        ==> E |--- l === u)
                               (CONS h t)
                               b
                               ==> ALL2 (\l r. E |--- l === r)
                                   (CONS h t)
                                   c) [38]
                  proof
                    let h be term;
                    let t be (term)list;
                    assume !b c.
                               ALL2 (\l r. E |--- l === r) b c /\
                               ALL2
                               (\l r.
                                    !u.
                                        E |--- r === u
                                        ==> E |--- l === u)
                               t
                               b
                               ==> ALL2 (\l r. E |--- l === r) t c [39];
                    (ALL2 (\l r. E |--- l === r) [] [] /\
                    ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u)
                    (CONS h t)
                    []
                    ==> ALL2 (\l r. E |--- l === r) (CONS h t) []) [40]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ALL2]),6,5,39;
                    !h' t'.
                        (ALL2 (\l r. E |--- l === r) [] t' /\
                         ALL2
                         (\l r. !u. E |--- r === u ==> E |--- l === u)
                         (CONS h t)
                         []
                         ==> ALL2 (\l r. E |--- l === r) (CONS h t) t')
                        ==> ALL2 (\l r. E |--- l === r) [] (CONS h' t') /\
                            ALL2
                            (\l r.
                                 !u. E |--- r === u ==> E |--- l === u)
                            (CONS h t)
                            []
                        ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                            (CONS h' t') [41]
                    proof
                      let h' be term;
                      let t' be (term)list;
                      assume ALL2 (\l r. E |--- l === r) [] t' /\
                             ALL2
                             (\l r.
                                  !u. E |--- r === u ==> E |--- l === u)
                             (CONS h t)
                             []
                             ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                                 t' [42];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,39,42;
                    !c.
                        ALL2 (\l r. E |--- l === r) [] c /\
                        ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        (CONS h t)
                        []
                        ==> ALL2 (\l r. E |--- l === r) (CONS h t) c [43]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,39,40,41;
                    !h' t'.
                        (!c.
                             ALL2 (\l r. E |--- l === r) t' c /\
                             ALL2
                             (\l r.
                                  !u. E |--- r === u ==> E |--- l === u)
                             (CONS h t)
                             t'
                             ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                                 c)
                        ==> (!c.
                                 ALL2 (\l r. E |--- l === r)
                                 (CONS h' t')
                                 c /\
                                 ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 (CONS h t)
                                 (CONS h' t')
                                 ==> ALL2 (\l r. E |--- l === r)
                                     (CONS h t)
                                     c) [44]
                    proof
                      let h' be term;
                      let t' be (term)list;
                      assume !c.
                                 ALL2 (\l r. E |--- l === r) t' c /\
                                 ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 (CONS h t)
                                 t'
                                 ==> ALL2 (\l r. E |--- l === r)
                                     (CONS h t)
                                     c [45];
                      (ALL2 (\l r. E |--- l === r) (CONS h' t') [] /\
                      ALL2
                      (\l r. !u. E |--- r === u ==> E |--- l === u)
                      (CONS h t)
                      (CONS h' t')
                      ==> ALL2 (\l r. E |--- l === r) (CONS h t) []) [46]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,39,45;
                      !h'' t''.
                          (ALL2 (\l r. E |--- l === r) (CONS h' t') t'' /\
                           ALL2
                           (\l r.
                                !u. E |--- r === u ==> E |--- l === u)
                           (CONS h t)
                           (CONS h' t')
                           ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                               t'')
                          ==> ALL2 (\l r. E |--- l === r) (CONS h' t')
                              (CONS h'' t'') /\
                              ALL2
                              (\l r.
                                   !u.
                                       E |--- r === u
                                       ==> E |--- l === u)
                              (CONS h t)
                              (CONS h' t')
                          ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                              (CONS h'' t'') [47]
                      proof
                        let h'' be term;
                        let t'' be (term)list;
                        assume ALL2 (\l r. E |--- l === r) (CONS h' t')
                               t'' /\
                               ALL2
                               (\l r.
                                    !u.
                                        E |--- r === u
                                        ==> E |--- l === u)
                               (CONS h t)
                               (CONS h' t')
                               ==> ALL2 (\l r. E |--- l === r)
                                   (CONS h t)
                                   t'' [48];
                        ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        t
                        t'
                        ==> (!u. E |--- h' === u ==> E |--- h === u)
                        ==> ALL2 (\l r. E |--- l === r) t' t''
                        ==> E |--- h' === h''
                        ==> E |--- h === h'' [49]
                        proof
                          assume ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 t
                                 t' [50];
                          assume !u. E |--- h' === u ==> E |--- h === u [51];
                          assume ALL2 (\l r. E |--- l === r) t' t'' [52];
                          assume E |--- h' === h'' [53];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),6,5,39,45,48,53,52,51,50;
                        ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        t
                        t'
                        ==> (!u. E |--- h' === u ==> E |--- h === u)
                        ==> ALL2 (\l r. E |--- l === r) t' t''
                        ==> E |--- h' === h''
                        ==> ALL2 (\l r. E |--- l === r) t t'' [54]
                        proof
                          assume ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 t
                                 t' [55];
                          assume !u. E |--- h' === u ==> E |--- h === u [56];
                          assume ALL2 (\l r. E |--- l === r) t' t'' [57];
                          assume E |--- h' === h'' [58];
                          ?b.
                              ALL2 (\l r. E |--- l === r) b t'' /\
                              ALL2
                              (\l r.
                                   !u.
                                       E |--- r === u
                                       ==> E |--- l === u)
                              t
                              b [59]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM
  (fun th ->
     then_ (then_ (EXISTS_TAC (rand (concl th))) (ASM_REWRITE_TAC [])) NO_TAC)),6,5,39,45,48,58,57,56,55;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),6,5,39,45,48,58,57,56,55,59;
                        (E |--- h' === h'' /\
                         ALL2 (\l r. E |--- l === r) t' t'') /\
                        (!u. E |--- h' === u ==> E |--- h === u) /\
                        ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        t
                        t'
                        ==> E |--- h === h'' /\
                            ALL2 (\l r. E |--- l === r) t t'' [60]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,39,45,48,49,54;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL2]),6,5,39,45,48,60;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,39,45,46,47;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,39,43,44;
                  !a b c.
                      ALL2 (\l r. E |--- l === r) b c /\
                      ALL2
                      (\l r. !u. E |--- r === u ==> E |--- l === u)
                      a
                      b
                      ==> ALL2 (\l r. E |--- l === r) a c [61]
                    by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),6,5,37,38;
                  ALL2 (\l r. E |--- l === r) b c /\
                  ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u) a
                  b
                  ==> ALL2 (\l r. E |--- l === r) a c [62] by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "c:term list";
  parse_term "b:term list";
  parse_term "a:term list"]),6,5,61;
                  ALL2 (\l r. E |--- l === r) b c
                  ==> ALL2
                      (\l r. !u. E |--- r === u ==> E |--- l === u)
                      a
                      b
                  ==> ALL2 (\l r. E |--- l === r) a c [63]
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IMP_IMP]),6,5,62;
                  ALL2 (\l r. E |--- l === r) a c [64] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "ALL2 (\\l r. !u. E |--- r === u ==> E |--- l === u) a b";
  parse_term "ALL2 (\\l r. E |--- l === r) b c"]),6,5,4,27,63;
                  E |--_cong Fn f a === Fn f c [65]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (el 4 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,27,64;
                  E |--_cchain Fn f a === Fn f c [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (el 1 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,27,65;
                  E |--_achain Fn f a === Fn f c \/
                  E |--_cchain Fn f a === Fn f c [67]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),6,5,4,27,66;
                  Fn f a = Fn f c \/
                  E |--_achain Fn f a === Fn f c \/
                  E |--_cchain Fn f a === Fn f c [68]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),6,5,4,27,67;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (el 5 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,27,68;
                Fn f c = u /\ ALL2 (\l r. E |--- l === r) b c
                ==> E |--- Fn f a === u [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST1_TAC SYM) ASSUME_TAC)),6,5,4,26;
                a' = b
                ==> Fn f c = u /\ ALL2 (\l r. E |--- l === r) b c
                ==> E |--- Fn f a === u [70]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,69;
                f' = f
                ==> a' = b
                ==> Fn f c = u /\ ALL2 (\l r. E |--- l === r) b c
                ==> E |--- Fn f a === u [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,70;
                f' = f /\
                a' = b /\
                Fn f' c = u /\
                ALL2 (\l r. E |--- l === r) a' c
                ==> E |--- Fn f a === u [72]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "a /\\ b /\\ c ==> d <=> a ==> b ==> c ==> d")]),6,5,4,71;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),6,5,4,72;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "c:term list")),6,5,4,25;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),6,5,4,24;
          (?f' a b'.
               Fn f b === u = Fn f' a === Fn f' b' /\
               ALL2 (\l r. E |--- l === r) a b')
          ==> E |--- Fn f a === u [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EQUAL_INJ_ALT; term_INJ; LEFT_IMP_EXISTS_THM]),6,5,4,23;
          E |--_cong Fn f b === u ==> E |--- Fn f a === u [74]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [cprovable_CASES]),6,5,4,73;
          !s.
              E |--_achain s === u
              ==> E |--_cong Fn f b === s
              ==> E |--- Fn f a === u [75]
          proof
            let s be term;
            assume E |--_achain s === u [76];
            !f' a' b'.
                ((f' = f /\ a' = b) /\ Fn f' b' = s) /\
                ALL2 (\l r. E |--- l === r) a' b'
                ==> E |--- Fn f a === u [77]
            proof
              let f' be num;
              !a' b'.
                  ((f' = f /\ a' = b) /\ Fn f' b' = s) /\
                  ALL2 (\l r. E |--- l === r) a' b'
                  ==> E |--- Fn f a === u [78]
              proof
                let a' be (term)list;
                !c.
                    ((f' = f /\ a' = b) /\ Fn f' c = s) /\
                    ALL2 (\l r. E |--- l === r) a' c
                    ==> E |--- Fn f a === u [79]
                proof
                  let c be (term)list;
                  ALL2 (\l r. E |--- l === r) b c
                  ==> E |--_achain Fn f c === u
                  ==> E |--- Fn f a === u [80]
                  proof
                    assume ALL2 (\l r. E |--- l === r) b c [81];
                    assume E |--_achain Fn f c === u [82];
                    (ALL2 (\l r. E |--- l === r) [] [] /\
                    ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u)
                    []
                    []
                    ==> ALL2 (\l r. E |--- l === r) [] []) [83]
                      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ALL2]),6,5,82;
                    !h t.
                        (ALL2 (\l r. E |--- l === r) [] t /\
                         ALL2
                         (\l r. !u. E |--- r === u ==> E |--- l === u)
                         []
                         []
                         ==> ALL2 (\l r. E |--- l === r) [] t)
                        ==> ALL2 (\l r. E |--- l === r) [] (CONS h t) /\
                            ALL2
                            (\l r.
                                 !u. E |--- r === u ==> E |--- l === u)
                            []
                            []
                        ==> ALL2 (\l r. E |--- l === r) [] (CONS h t) [84]
                    proof
                      let h be term;
                      let t be (term)list;
                      assume ALL2 (\l r. E |--- l === r) [] t /\
                             ALL2
                             (\l r.
                                  !u. E |--- r === u ==> E |--- l === u)
                             []
                             []
                             ==> ALL2 (\l r. E |--- l === r) [] t [85];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,82,85;
                    !c.
                        ALL2 (\l r. E |--- l === r) [] c /\
                        ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        []
                        []
                        ==> ALL2 (\l r. E |--- l === r) [] c [86]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,82,83,84;
                    !h t.
                        (!c.
                             ALL2 (\l r. E |--- l === r) t c /\
                             ALL2
                             (\l r.
                                  !u. E |--- r === u ==> E |--- l === u)
                             []
                             t
                             ==> ALL2 (\l r. E |--- l === r) [] c)
                        ==> (!c.
                                 ALL2 (\l r. E |--- l === r) (CONS h t)
                                 c /\
                                 ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 []
                                 (CONS h t)
                                 ==> ALL2 (\l r. E |--- l === r) [] c) [87]
                    proof
                      let h be term;
                      let t be (term)list;
                      assume !c.
                                 ALL2 (\l r. E |--- l === r) t c /\
                                 ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 []
                                 t
                                 ==> ALL2 (\l r. E |--- l === r) [] c [88];
                      (ALL2 (\l r. E |--- l === r) (CONS h t) [] /\
                      ALL2
                      (\l r. !u. E |--- r === u ==> E |--- l === u)
                      []
                      (CONS h t)
                      ==> ALL2 (\l r. E |--- l === r) [] []) [89]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,82,88;
                      !h' t'.
                          (ALL2 (\l r. E |--- l === r) (CONS h t) t' /\
                           ALL2
                           (\l r.
                                !u. E |--- r === u ==> E |--- l === u)
                           []
                           (CONS h t)
                           ==> ALL2 (\l r. E |--- l === r) [] t')
                          ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                              (CONS h' t') /\
                              ALL2
                              (\l r.
                                   !u.
                                       E |--- r === u
                                       ==> E |--- l === u)
                              []
                              (CONS h t)
                          ==> ALL2 (\l r. E |--- l === r) []
                              (CONS h' t') [90]
                      proof
                        let h' be term;
                        let t' be (term)list;
                        assume ALL2 (\l r. E |--- l === r) (CONS h t)
                               t' /\
                               ALL2
                               (\l r.
                                    !u.
                                        E |--- r === u
                                        ==> E |--- l === u)
                               []
                               (CONS h t)
                               ==> ALL2 (\l r. E |--- l === r) [] t' [91];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,82,88,91;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,82,88,89,90;
                    !b c.
                        ALL2 (\l r. E |--- l === r) b c /\
                        ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        []
                        b
                        ==> ALL2 (\l r. E |--- l === r) [] c [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,82,86,87;
                    !h t.
                        (!b c.
                             ALL2 (\l r. E |--- l === r) b c /\
                             ALL2
                             (\l r.
                                  !u. E |--- r === u ==> E |--- l === u)
                             t
                             b
                             ==> ALL2 (\l r. E |--- l === r) t c)
                        ==> (!b c.
                                 ALL2 (\l r. E |--- l === r) b c /\
                                 ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 (CONS h t)
                                 b
                                 ==> ALL2 (\l r. E |--- l === r)
                                     (CONS h t)
                                     c) [93]
                    proof
                      let h be term;
                      let t be (term)list;
                      assume !b c.
                                 ALL2 (\l r. E |--- l === r) b c /\
                                 ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 t
                                 b
                                 ==> ALL2 (\l r. E |--- l === r) t c [94];
                      (ALL2 (\l r. E |--- l === r) [] [] /\
                      ALL2
                      (\l r. !u. E |--- r === u ==> E |--- l === u)
                      (CONS h t)
                      []
                      ==> ALL2 (\l r. E |--- l === r) (CONS h t) []) [95]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,82,94;
                      !h' t'.
                          (ALL2 (\l r. E |--- l === r) [] t' /\
                           ALL2
                           (\l r.
                                !u. E |--- r === u ==> E |--- l === u)
                           (CONS h t)
                           []
                           ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                               t')
                          ==> ALL2 (\l r. E |--- l === r) []
                              (CONS h' t') /\
                              ALL2
                              (\l r.
                                   !u.
                                       E |--- r === u
                                       ==> E |--- l === u)
                              (CONS h t)
                              []
                          ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                              (CONS h' t') [96]
                      proof
                        let h' be term;
                        let t' be (term)list;
                        assume ALL2 (\l r. E |--- l === r) [] t' /\
                               ALL2
                               (\l r.
                                    !u.
                                        E |--- r === u
                                        ==> E |--- l === u)
                               (CONS h t)
                               []
                               ==> ALL2 (\l r. E |--- l === r)
                                   (CONS h t)
                                   t' [97];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,82,94,97;
                      !c.
                          ALL2 (\l r. E |--- l === r) [] c /\
                          ALL2
                          (\l r. !u. E |--- r === u ==> E |--- l === u)
                          (CONS h t)
                          []
                          ==> ALL2 (\l r. E |--- l === r) (CONS h t) c [98]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,82,94,95,96;
                      !h' t'.
                          (!c.
                               ALL2 (\l r. E |--- l === r) t' c /\
                               ALL2
                               (\l r.
                                    !u.
                                        E |--- r === u
                                        ==> E |--- l === u)
                               (CONS h t)
                               t'
                               ==> ALL2 (\l r. E |--- l === r)
                                   (CONS h t)
                                   c)
                          ==> (!c.
                                   ALL2 (\l r. E |--- l === r)
                                   (CONS h' t')
                                   c /\
                                   ALL2
                                   (\l r.
                                        !u.
                                            E |--- r === u
                                            ==> E |--- l === u)
                                   (CONS h t)
                                   (CONS h' t')
                                   ==> ALL2 (\l r. E |--- l === r)
                                       (CONS h t)
                                       c) [99]
                      proof
                        let h' be term;
                        let t' be (term)list;
                        assume !c.
                                   ALL2 (\l r. E |--- l === r) t' c /\
                                   ALL2
                                   (\l r.
                                        !u.
                                            E |--- r === u
                                            ==> E |--- l === u)
                                   (CONS h t)
                                   t'
                                   ==> ALL2 (\l r. E |--- l === r)
                                       (CONS h t)
                                       c [100];
                        (ALL2 (\l r. E |--- l === r) (CONS h' t') [] /\
                        ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        (CONS h t)
                        (CONS h' t')
                        ==> ALL2 (\l r. E |--- l === r) (CONS h t) []) [101]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ALL2]),6,5,82,94,100;
                        !h'' t''.
                            (ALL2 (\l r. E |--- l === r) (CONS h' t')
                             t'' /\
                             ALL2
                             (\l r.
                                  !u. E |--- r === u ==> E |--- l === u)
                             (CONS h t)
                             (CONS h' t')
                             ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                                 t'')
                            ==> ALL2 (\l r. E |--- l === r)
                                (CONS h' t')
                                (CONS h'' t'') /\
                                ALL2
                                (\l r.
                                     !u.
                                         E |--- r === u
                                         ==> E |--- l === u)
                                (CONS h t)
                                (CONS h' t')
                            ==> ALL2 (\l r. E |--- l === r) (CONS h t)
                                (CONS h'' t'') [102]
                        proof
                          let h'' be term;
                          let t'' be (term)list;
                          assume ALL2 (\l r. E |--- l === r)
                                 (CONS h' t')
                                 t'' /\
                                 ALL2
                                 (\l r.
                                      !u.
                                          E |--- r === u
                                          ==> E |--- l === u)
                                 (CONS h t)
                                 (CONS h' t')
                                 ==> ALL2 (\l r. E |--- l === r)
                                     (CONS h t)
                                     t'' [103];
                          ALL2
                          (\l r. !u. E |--- r === u ==> E |--- l === u)
                          t
                          t'
                          ==> (!u. E |--- h' === u ==> E |--- h === u)
                          ==> ALL2 (\l r. E |--- l === r) t' t''
                          ==> E |--- h' === h''
                          ==> E |--- h === h'' [104]
                          proof
                            assume ALL2
                                   (\l r.
                                        !u.
                                            E |--- r === u
                                            ==> E |--- l === u)
                                   t
                                   t' [105];
                            assume !u.
                                       E |--- h' === u
                                       ==> E |--- h === u [106];
                            assume ALL2 (\l r. E |--- l === r) t' t'' [107];
                            assume E |--- h' === h'' [108];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),6,5,82,94,100,103,108,107,106,105;
                          ALL2
                          (\l r. !u. E |--- r === u ==> E |--- l === u)
                          t
                          t'
                          ==> (!u. E |--- h' === u ==> E |--- h === u)
                          ==> ALL2 (\l r. E |--- l === r) t' t''
                          ==> E |--- h' === h''
                          ==> ALL2 (\l r. E |--- l === r) t t'' [109]
                          proof
                            assume ALL2
                                   (\l r.
                                        !u.
                                            E |--- r === u
                                            ==> E |--- l === u)
                                   t
                                   t' [110];
                            assume !u.
                                       E |--- h' === u
                                       ==> E |--- h === u [111];
                            assume ALL2 (\l r. E |--- l === r) t' t'' [112];
                            assume E |--- h' === h'' [113];
                            ?b.
                                ALL2 (\l r. E |--- l === r) b t'' /\
                                ALL2
                                (\l r.
                                     !u.
                                         E |--- r === u
                                         ==> E |--- l === u)
                                t
                                b [114]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM
  (fun th ->
     then_ (then_ (EXISTS_TAC (rand (concl th))) (ASM_REWRITE_TAC [])) NO_TAC)),6,5,82,94,100,103,113,112,111,110;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),6,5,82,94,100,103,113,112,111,110,114;
                          (E |--- h' === h'' /\
                           ALL2 (\l r. E |--- l === r) t' t'') /\
                          (!u. E |--- h' === u ==> E |--- h === u) /\
                          ALL2
                          (\l r. !u. E |--- r === u ==> E |--- l === u)
                          t
                          t'
                          ==> E |--- h === h'' /\
                              ALL2 (\l r. E |--- l === r) t t'' [115]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,82,94,100,103,104,109;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL2]),6,5,82,94,100,103,115;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,82,94,100,101,102;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,82,94,98,99;
                    !a b c.
                        ALL2 (\l r. E |--- l === r) b c /\
                        ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        a
                        b
                        ==> ALL2 (\l r. E |--- l === r) a c [116]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),6,5,82,92,93;
                    ALL2 (\l r. E |--- l === r) b c /\
                    ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u)
                    a
                    b
                    ==> ALL2 (\l r. E |--- l === r) a c [117] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "c:term list";
  parse_term "b:term list";
  parse_term "a:term list"]),6,5,82,116;
                    ALL2 (\l r. E |--- l === r) b c
                    ==> ALL2
                        (\l r. !u. E |--- r === u ==> E |--- l === u)
                        a
                        b
                    ==> ALL2 (\l r. E |--- l === r) a c [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),6,5,82,117;
                    ALL2 (\l r. E |--- l === r) a c [119] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "ALL2 (\\l r. !u. E |--- r === u ==> E |--- l === u) a b";
  parse_term "ALL2 (\\l r. E |--- l === r) b c"]),6,5,4,82,81,118;
                    E |--_cong Fn f a === Fn f c [120]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 4 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,82,81,119;
                    E |--_cong Fn f a === Fn f c /\
                    E |--_achain Fn f c === u [121]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,82,81,120;
                    ?t. E |--_cong Fn f a === t /\ E |--_achain t === u [122]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Fn f c")),6,5,4,82,81,121;
                    E |--_cchain Fn f a === u [123]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,82,81,122;
                    E |--_achain Fn f a === u \/
                    E |--_cchain Fn f a === u [124]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ2_TAC),6,5,4,82,81,123;
                    Fn f a = u \/
                    E |--_achain Fn f a === u \/
                    E |--_cchain Fn f a === u [125]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ2_TAC),6,5,4,82,81,124;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 5 (CONJUNCTS (SPEC_ALL cprovable_RULES)))),6,5,4,82,81,125;
                  Fn f c = s /\ ALL2 (\l r. E |--- l === r) b c
                  ==> E |--- Fn f a === u [126]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST_ALL_TAC SYM) ASSUME_TAC)),6,5,4,76,80;
                  a' = b
                  ==> Fn f c = s /\ ALL2 (\l r. E |--- l === r) b c
                  ==> E |--- Fn f a === u [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,76,126;
                  f' = f
                  ==> a' = b
                  ==> Fn f c = s /\ ALL2 (\l r. E |--- l === r) b c
                  ==> E |--- Fn f a === u [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,76,127;
                  f' = f /\
                  a' = b /\
                  Fn f' c = s /\
                  ALL2 (\l r. E |--- l === r) a' c
                  ==> E |--- Fn f a === u [129]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [TAUT (parse_term "a /\\ b /\\ c ==> d <=> a ==> b ==> c ==> d")]),6,5,4,76,128;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),6,5,4,76,129;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "c:term list")),6,5,4,76,79;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),6,5,4,76,78;
            (?f' a b'.
                 Fn f b === s = Fn f' a === Fn f' b' /\
                 ALL2 (\l r. E |--- l === r) a b')
            ==> E |--- Fn f a === u [130]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EQUAL_INJ_ALT; term_INJ; LEFT_IMP_EXISTS_THM]),6,5,4,76,77;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [cprovable_CASES]),6,5,4,76,130;
          (?t. E |--_cong Fn f b === t /\ E |--_achain t === u)
          ==> E |--- Fn f a === u [131]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "s:term") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),6,5,4,75;
          E |--_cong Fn f b === u \/
          (?t. E |--_cong Fn f b === t /\ E |--_achain t === u)
          ==> E |--- Fn f a === u [132]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),6,5,4,74,131;
          (?s t. s = Fn f b /\ t = u) /\ E |--_cong Fn f b === u \/
          (?s t.
               (?u'. s = Fn f b /\ u' = u) /\
               E |--_cong Fn f b === t /\
               E |--_achain t === u)
          ==> E |--- Fn f a === u [133]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; EXISTS_REFL]),6,5,4,132;
          (?s t. ~(s = Fn f b /\ t = u ==> ~(E |--_cong Fn f b === u))) \/
          (?s t u'.
               ~(s = Fn f b /\ u' = u
                 ==> ~(E |--_cong Fn f b === t /\ E |--_achain t === u)))
          ==> E |--- Fn f a === u [134]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; LEFT_EXISTS_AND_THM]),6,5,4,133;
          (?s t. ~(s = Fn f b /\ t = u ==> ~(E |--_cong s === t))) \/
          (?s t u'.
               ~(s = Fn f b /\ u' = u
                 ==> ~(E |--_cong s === t /\ E |--_achain t === u')))
          ==> E |--- Fn f a === u [135]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC []),6,5,4,134;
          (?s t. (s = Fn f b /\ t = u) /\ E |--_cong s === t) \/
          (?s t u'.
               (s = Fn f b /\ u' = u) /\
               E |--_cong s === t /\
               E |--_achain t === u')
          ==> E |--- Fn f a === u [136]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b <=> ~(a ==> ~b)")]),6,5,4,135;
          (?s t. Fn f b === u = s === t /\ E |--_cong s === t) \/
          (?s t u'.
               Fn f b === u = s === u' /\
               E |--_cong s === t /\
               E |--_achain t === u')
          ==> E |--- Fn f a === u [137]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EQUAL_INJ_ALT]),6,5,4,136;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cprovable_CASES]))),6,5,4,22,137;
        E |--_achain Fn f b === u \/ E |--_cchain Fn f b === u
        ==> E |--- Fn f a === u [138]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),6,5,4,14,21;
        Fn f b = u \/
        E |--_achain Fn f b === u \/
        E |--_cchain Fn f b === u
        ==> E |--- Fn f a === u [139]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),6,5,4,13,138;
        (?s t. s = Fn f b /\ t = u) /\
        (Fn f b = u \/
         E |--_achain Fn f b === u \/
         E |--_cchain Fn f b === u)
        ==> E |--- Fn f a === u [140]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; EXISTS_REFL]),6,5,4,139;
        (?s t.
             ~(s = Fn f b /\ t = u
               ==> ~(Fn f b = u \/
                     E |--_achain Fn f b === u \/
                     E |--_cchain Fn f b === u)))
        ==> E |--- Fn f a === u [141]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; LEFT_EXISTS_AND_THM]),6,5,4,140;
        (?s t.
             ~(s = Fn f b /\ t = u
               ==> ~(s = t \/
                     E |--_achain s === t \/
                     E |--_cchain s === t)))
        ==> E |--- Fn f a === u [142]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC []),6,5,4,141;
        (?s t.
             (s = Fn f b /\ t = u) /\
             (s = t \/ E |--_achain s === t \/ E |--_cchain s === t))
        ==> E |--- Fn f a === u [143]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b <=> ~(a ==> ~b)")]),6,5,4,142;
        (?s t.
             Fn f b === u = s === t /\
             (s = t \/ E |--_achain s === t \/ E |--_cchain s === t))
        ==> E |--- Fn f a === u [144]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EQUAL_INJ_ALT]),6,5,4,143;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [cprovable_CASES]),6,5,4,144;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [cprovable_RULES]),6,5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !f a b.
      ALL2 (\l r. E |-- l === r) a b /\
      ALL2 (\l r. E |--- l === r) a b /\
      ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u) a b
      ==> E |--- Fn f a === Fn f b /\
          (!u. E |--- Fn f b === u ==> E |--- Fn f a === u) [145]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !f a b.
      ALL2 (\l r. E |-- l === r) a b /\
      ALL2 (\l r. E |--- l === r) a b /\
      ALL2 (\l r. !u. E |--- r === u ==> E |--- l === u) a b
      ==> E |-- Fn f a === Fn f b /\
          E |--- Fn f a === Fn f b /\
          (!u. E |--- Fn f b === u ==> E |--- Fn f a === u) [146]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [wcprovable_RULES]),145;
  !f a b.
      ALL2
      (\l r.
           E |-- l === r /\
           E |--- l === r /\
           (!u. E |--- r === u ==> E |--- l === u))
      a
      b
      ==> E |-- Fn f a === Fn f b /\
          E |--- Fn f a === Fn f b /\
          (!u. E |--- Fn f b === u ==> E |--- Fn f a === u) [147]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM AND_ALL2]),146;
  (!s t i.
       s === t IN E
       ==> E |-- formsubst i (s === t) /\
           E |--- formsubst i (s === t) /\
           (!u s' t'.
                formsubst i (s === t) = s' === t'
                ==> E |--- t' === u
                ==> E |--- s' === u)) /\
  (!s t i.
       s === t IN E
       ==> E |-- formsubst i (t === s) /\
           E |--- formsubst i (t === s) /\
           (!u s' t'.
                formsubst i (t === s) = s' === t'
                ==> E |--- t' === u
                ==> E |--- s' === u)) /\
  (!t. E |--- t === t) /\
  (!s t u.
       (E |-- s === t /\
        E |--- s === t /\
        (!u. E |--- t === u ==> E |--- s === u)) /\
       E |-- t === u /\
       E |--- t === u /\
       (!u'. E |--- u === u' ==> E |--- t === u')
       ==> E |-- s === u) /\
  (!f a b.
       ALL2
       (\l r.
            E |-- l === r /\
            E |--- l === r /\
            (!u. E |--- r === u ==> E |--- l === u))
       a
       b
       ==> E |-- Fn f a === Fn f b /\
           E |--- Fn f a === Fn f b /\
           (!u. E |--- Fn f b === u ==> E |--- Fn f a === u)) [148] by MIZ3_HOL_BRANCHES [] 1 (REPEAT
  (thenl_ CONJ_TAC
     [MESON_TAC
        [FORMSUBST_EQ; wcprovable_RULES; cprovable_RULES; aprovable_RULES];
     ALL_TAC])),147;
  (!s t i.
       s === t IN E
       ==> E |-- formsubst i (s === t) /\
           E |--- formsubst i (s === t) /\
           (!u s' t'.
                formsubst i (s === t) = s' === t'
                ==> E |--- t' === u
                ==> E |--- s' === u)) /\
  (!s t i.
       s === t IN E
       ==> E |-- formsubst i (t === s) /\
           E |--- formsubst i (t === s) /\
           (!u s' t'.
                formsubst i (t === s) = s' === t'
                ==> E |--- t' === u
                ==> E |--- s' === u)) /\
  (!t. E |-- t === t /\ E |--- t === t) /\
  (!s t u.
       (E |-- s === t /\
        E |--- s === t /\
        (!u. E |--- t === u ==> E |--- s === u)) /\
       E |-- t === u /\
       E |--- t === u /\
       (!u'. E |--- u === u' ==> E |--- t === u')
       ==> E |-- s === u) /\
  (!f a b.
       ALL2
       (\l r.
            E |-- l === r /\
            E |--- l === r /\
            (!u. E |--- r === u ==> E |--- l === u))
       a
       b
       ==> E |-- Fn f a === Fn f b /\
           E |--- Fn f a === Fn f b /\
           (!u. E |--- Fn f b === u ==> E |--- Fn f a === u)) [149]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [wcprovable_RULES]),148;
  (!s t i.
       s === t IN E
       ==> E |-- formsubst i (s === t) /\
           E |--- formsubst i (s === t) /\
           (!u s' t'.
                formsubst i (s === t) = s' === t'
                ==> E |--- t' === u
                ==> E |--- s' === u)) /\
  (!s t i.
       s === t IN E
       ==> E |-- formsubst i (t === s) /\
           E |--- formsubst i (t === s) /\
           (!u s' t'.
                formsubst i (t === s) = s' === t'
                ==> E |--- t' === u
                ==> E |--- s' === u)) /\
  (!t.
       E |-- t === t /\
       E |--- t === t /\
       (!u s t'.
            t === t = s === t' ==> E |--- t' === u ==> E |--- s === u)) /\
  (!s t u.
       (E |-- s === t /\
        E |--- s === t /\
        (!u s' t'.
             s === t = s' === t'
             ==> E |--- t' === u
             ==> E |--- s' === u)) /\
       E |-- t === u /\
       E |--- t === u /\
       (!u' s t'.
            t === u = s === t' ==> E |--- t' === u' ==> E |--- s === u')
       ==> E |-- s === u /\
           E |--- s === u /\
           (!u' s' t.
                s === u = s' === t
                ==> E |--- t === u'
                ==> E |--- s' === u')) /\
  (!f a b.
       ALL2
       (\l r.
            E |-- l === r /\
            E |--- l === r /\
            (!u s t.
                 l === r = s === t
                 ==> E |--- t === u
                 ==> E |--- s === u))
       a
       b
       ==> E |-- Fn f a === Fn f b /\
           E |--- Fn f a === Fn f b /\
           (!u s t.
                Fn f a === Fn f b = s === t
                ==> E |--- t === u
                ==> E |--- s === u)) [150] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [EQUAL_INJ_ALT;
  LEFT_FORALL_IMP_THM;
  RIGHT_EXISTS_AND_THM;
  LEFT_EXISTS_AND_THM;
  EXISTS_REFL]),149;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC wcprovable_INDUCT),150;
|miz}));;

let CPROVABLE_PROVABLE = Miz3_inline.prove
 (`!E s t. (E |--- s === t) <=> (E |- s === t)`,
  ("@binding:Logic/birkhoff.ml:265:4:CPROVABLE_PROVABLE:0", {miz|forall E s t. E |--- s === t <=> E |- s === t
proof
  let E be form->bool;
  let s t be term;
  E |--- s === t ==> E |- s === t [forward]
  proof
    (forall s t i.
         s === t IN E
         ==> (forall s' t'.
                  s' = termsubst i s /\ t' = termsubst i t
                  ==> E |- s' === t')) /\
    (forall s t i.
         s === t IN E
         ==> (forall s' t'.
                  s' = termsubst i t /\ t' = termsubst i s
                  ==> E |- s' === t')) [sufficient7] by (SIMP_TAC [] THEN MESON_TAC [provable_RULES; FORMSUBST_EQ]);
    (forall s t i.
         s === t IN E
         ==> (forall s' t'.
                  formsubst i (s === t) = s' === t' ==> E |- s' === t')) /\
    (forall s t i.
         s === t IN E
         ==> (forall s' t'.
                  formsubst i (t === s) = s' === t' ==> E |- s' === t')) [sufficient6] by REWRITE_TAC [FORMSUBST_EQ; EQUAL_INJ_ALT], sufficient7;
    forall a. E |--_axiom a ==> (forall s t. a = s === t ==> E |- s === t) [sufficient5] by MATCH_MP_TAC aprovable_INDUCT, sufficient6;
    (forall s t. E |--_axiom s === t ==> E |- s === t) /\
    (forall s t u. E |--_axiom s === t /\ E |- t === u ==> E |- s === u) /\
    (forall s t. s = t \/ E |- s === t ==> E |- s === t) [sufficient4] by SUBGOAL_THEN
      `!a. E |--_axiom a ==> !s t. (a = (s === t)) ==> E |- s === t`
      (fun th -> MESON_TAC [th; provable_RULES]), sufficient5;
    (forall s t. E |--_axiom s === t ==> E |- s === t) /\
    (forall s t u. E |--_axiom s === t /\ E |- t === u ==> E |- s === u) /\
    (forall s t u. E |- s === t /\ E |- t === u ==> E |- s === u) /\
    (forall f a b.
         ALL2 (\l r. E |- l === r) a b ==> E |- Fn f a === Fn f b) /\
    (forall s t. s = t \/ E |- s === t ==> E |- s === t) [sufficient3] by REWRITE_TAC [provable_RULES], sufficient4;
    (forall s t.
         E |--_axiom s === t
         ==> (forall s' t'. s === t = s' === t' ==> E |- s' === t')) /\
    (forall s t.
         (forall s' t'. s === t = s' === t' ==> E |- s' === t')
         ==> (forall s' t'. s === t = s' === t' ==> E |- s' === t')) /\
    (forall s t u.
         E |--_axiom s === t /\
         (forall s t'. t === u = s === t' ==> E |- s === t')
         ==> (forall s' t. s === u = s' === t ==> E |- s' === t)) /\
    (forall s t u.
         (forall s' t'. s === t = s' === t' ==> E |- s' === t') /\
         (forall s t'. t === u = s === t' ==> E |- s === t')
         ==> (forall s' t. s === u = s' === t ==> E |- s' === t)) /\
    (forall f a b.
         ALL2 (\l r. forall s t. l === r = s === t ==> E |- s === t) a b
         ==> (forall s t. Fn f a === Fn f b = s === t ==> E |- s === t)) /\
    (forall s t.
         s = t \/
         (forall s' t'. s === t = s' === t' ==> E |- s' === t') \/
         (forall s' t'. s === t = s' === t' ==> E |- s' === t')
         ==> (forall s' t'. s === t = s' === t' ==> E |- s' === t')) [sufficient2] by SIMP_TAC
      [EQUAL_INJ_ALT;
      LEFT_FORALL_IMP_THM;
      RIGHT_EXISTS_AND_THM;
      LEFT_EXISTS_AND_THM;
      EXISTS_REFL], sufficient3;
    (forall a.
         E |--_achain a ==> (forall s t. a = s === t ==> E |- s === t)) /\
    (forall a.
         E |--_cchain a ==> (forall s t. a = s === t ==> E |- s === t)) /\
    (forall a. E |--_cong a ==> (forall s t. a = s === t ==> E |- s === t)) /\
    (forall a. E |--- a ==> (forall s t. a = s === t ==> E |- s === t)) [sufficient] by MATCH_MP_TAC cprovable_INDUCT, sufficient2;
  qed by SUBGOAL_THEN
    `(!a. E |--_achain a ==> !s t. (a = (s === t)) ==> E |- s === t) /\
      (!a. E |--_cchain a ==> !s t. (a = (s === t)) ==> E |- s === t) /\
      (!a. E |--_cong a ==> !s t. (a = (s === t)) ==> E |- s === t) /\
      (!a. E |--- a ==> !s t. (a = (s === t)) ==> E |- s === t)`
    (fun th -> MESON_TAC [th]), sufficient;
  E |- s === t ==> E |--- s === t [backward] by MESON_TAC [CPROVABLE_PROVABLE_LEMMA; WCPROVABLE_PROVABLE];
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Auxiliary notion of set of subterms in equations.                         *)
(* ------------------------------------------------------------------------- *)

let subterms = new_recursive_definition term_RECURSION
  `(subterms (V x) = {(V x)}) /\
   (subterms (Fn f args) =
        (Fn f args) INSERT (LIST_UNION (MAP subterms args)))`;;

let subtermsa = new_recursive_definition form_RECURSION
  `subtermsa (Atom P args) = LIST_UNION (MAP subterms args)`;;

let subtermss = new_definition
  `subtermss E = UNIONS {subtermsa p | p IN E}`;;

let SUBTERMS_REFL = Miz3_inline.prove
 (`!t. t IN subterms t`,
  ("@binding:Logic/birkhoff.ml:300:4:SUBTERMS_REFL:0", {miz|forall t. t IN subterms t
proof
  (forall v. V v IN subterms (V v)) /\
  (forall s l.
       ALL (\t. t IN subterms t) l ==> Fn s l IN subterms (Fn s l)) [sufficient] by REWRITE_TAC [subterms; IN_INSERT];
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that this maintains the subterm property for congruence closure.     *)
(* ------------------------------------------------------------------------- *)

let esubterms = new_definition
  `esubterms E s t =
        subtermss ((s === t) INSERT {formsubst i p |i,p| p IN E})`;;

parse_as_infix("|----",(11,"right"));;
parse_as_infix("|--_scong",(11,"right"));;
parse_as_infix("|--_sachain",(11,"right"));;
parse_as_infix("|--_scchain",(11,"right"));;

let scprovable_RULES,scprovable_INDUCT,scprovable_CASES =
  new_inductive_definition
   `(!s t. E |--_axiom s === t ==> E |--_sachain s === t) /\
    (!s t. E |--_scong s === t ==> E |--_scchain s === t) /\
    (!s t u. E |--_axiom s === t /\ E |---- t === u /\ t IN esubterms E s u
             ==> E |--_sachain s === u) /\
    (!s t u. E |--_scong s === t /\ E |--_sachain t === u /\ t IN esubterms E s u
             ==> E |--_scchain s === u) /\
    (!f a b. ALL2 (\l r. E |---- l === r) a b
             ==> E |--_scong Fn f a === Fn f b) /\
    (!s t. (s = t) \/ E |--_sachain s === t \/ E |--_scchain s === t
           ==> E |---- s === t)`;;

let ESUBTERMS_TRIVIAL_L = Miz3_inline.prove
 (`!u. u IN subterms s ==> u IN esubterms E s t`,
  ("@binding:Logic/birkhoff.ml:330:4:ESUBTERMS_TRIVIAL_L:0", {miz|parameter E be form->bool;
parameter s t be term;
forall u. u IN subterms s ==> u IN esubterms E s t
proof
  forall u.
      u IN subterms s
      ==> (exists t'.
               (exists p.
                    (p = s === t \/
                     (exists i p'. p' IN E /\ p = formsubst i p')) /\
                    t' = subtermsa p) /\
               u IN t') [sufficient]
  proof
    let u be term;
    assume u IN subterms s [hyp];
    take subterms s UNION subterms t;
    exists p.
        (p = s === t \/ (exists i p'. p' IN E /\ p = formsubst i p')) /\
        subterms s UNION subterms t = subtermsa p [sufficient2]
    proof
      take s === t;
      subterms s UNION subterms t = subterms s UNION subterms t UNION {} [sufficient3] by REWRITE_TAC [UNION_EMPTY];
    qed by REWRITE_TAC [subtermsa; Equal_DEF; MAP; LIST_UNION], sufficient3;
  qed by ASM_REWRITE_TAC [IN_UNION], hyp, sufficient2;
qed by REWRITE_TAC [esubterms; subtermss; IN_UNIONS; IN_INSERT; IN_ELIM_THM], sufficient;
|miz}));;

let ESUBTERMS_TRIVIAL_R = Miz3_inline.prove
 (`!u. u IN subterms t ==> u IN esubterms E s t`,
  ("@binding:Logic/birkhoff.ml:338:4:ESUBTERMS_TRIVIAL_R:0", {miz|parameter E be form->bool;
parameter s t be term;
forall u. u IN subterms t ==> u IN esubterms E s t
proof
  forall u.
      u IN subterms t
      ==> (exists t'.
               (exists p.
                    (p = s === t \/
                     (exists i p'. p' IN E /\ p = formsubst i p')) /\
                    t' = subtermsa p) /\
               u IN t') [sufficient]
  proof
    let u be term;
    assume u IN subterms t [hyp];
    take subterms s UNION subterms t;
    exists p.
        (p = s === t \/ (exists i p'. p' IN E /\ p = formsubst i p')) /\
        subterms s UNION subterms t = subtermsa p [sufficient2]
    proof
      take s === t;
      subterms s UNION subterms t = subterms s UNION subterms t UNION {} [sufficient3] by REWRITE_TAC [UNION_EMPTY];
    qed by REWRITE_TAC [subtermsa; Equal_DEF; MAP; LIST_UNION], sufficient3;
  qed by ASM_REWRITE_TAC [IN_UNION], hyp, sufficient2;
qed by REWRITE_TAC [esubterms; subtermss; IN_UNIONS; IN_INSERT; IN_ELIM_THM], sufficient;
|miz}));;

let SCPROVABLE_SUBTERMS = Miz3_inline.prove
 (`!a. E |--_sachain a
       ==> !s t. (a = (s === t))
                 ==> !u v. s IN esubterms E u v`,
  ("@binding:Logic/birkhoff.ml:346:4:SCPROVABLE_SUBTERMS:0", {miz|parameter E be form->bool;
!a. (E |--_sachain a
==> (forall s t. a = s === t ==> (forall u v. s IN esubterms E u v)))
proof
  let a be form;
  forall a.
      E |--_axiom a
      ==> (forall s t.
               a = s === t ==> (forall u v. s IN esubterms E u v)) [sufficient2]
  proof
    let a be form;
    now [first]
      let i be num->term;
      let s t be term;
      assume a = formsubst i (s === t) [hyp];
      assume s === t IN E [hyp2];
      thus forall s t. a = s === t ==> (forall u v. s IN esubterms E u v)
      proof
        forall s' t'.
            s' = termsubst i s /\ t' = termsubst i t
            ==> (forall u v. s' IN esubterms E u v) [sufficient4]
        proof
          let s' t' be term;
          assume s' = termsubst i s /\ t' = termsubst i t [hyp3];
          let u v be term;
          termsubst i s IN esubterms E u v [sufficient5] by then_
            (then_
               (then_
                  (thenl_
                     (then_
                        (then_
                           (REWRITE_TAC
                              [esubterms; subtermss; IN_UNIONS; IN_ELIM_THM; IN_INSERT])
                           (EXISTS_TAC `subtermsa (formsubst i (s === t))`))
                        CONJ_TAC) [ASM_MESON_TAC []; ALL_TAC])
                  (REWRITE_TAC [subtermsa; FORMSUBST_EQ]))
               (REWRITE_TAC [subtermsa; Equal_DEF; MAP; LIST_UNION; UNION_EMPTY]))
            (MESON_TAC [IN_UNION; SUBTERMS_REFL]), hyp, hyp2, hyp3;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient5;
      qed by ASM_REWRITE_TAC [FORMSUBST_EQ; EQUAL_INJ_ALT], hyp, hyp2, sufficient4;
    end;
    now [second]
      let i be num->term;
      let t s be term;
      assume a = formsubst i (t === s) [hyp4];
      assume s === t IN E [hyp5];
      thus forall s t. a = s === t ==> (forall u v. s IN esubterms E u v)
      proof
        forall s' t'.
            s' = termsubst i t /\ t' = termsubst i s
            ==> (forall u v. s' IN esubterms E u v) [sufficient6]
        proof
          let s' t' be term;
          assume s' = termsubst i t /\ t' = termsubst i s [hyp6];
          let u v be term;
          termsubst i t IN esubterms E u v [sufficient7] by then_
            (then_
               (then_
                  (thenl_
                     (then_
                        (then_
                           (REWRITE_TAC
                              [esubterms; subtermss; IN_UNIONS; IN_ELIM_THM; IN_INSERT])
                           (EXISTS_TAC `subtermsa (formsubst i (s === t))`))
                        CONJ_TAC) [ASM_MESON_TAC []; ALL_TAC])
                  (REWRITE_TAC [subtermsa; FORMSUBST_EQ]))
               (REWRITE_TAC [subtermsa; Equal_DEF; MAP; LIST_UNION; UNION_EMPTY]))
            (MESON_TAC [IN_UNION; SUBTERMS_REFL]), hyp4, hyp5, hyp6;
        qed by ASM_REWRITE_TAC [], hyp4, hyp5, hyp6, sufficient7;
      qed by ASM_REWRITE_TAC [FORMSUBST_EQ; EQUAL_INJ_ALT], hyp4, hyp5, sufficient6;
    end;
    (exists s t i. a = formsubst i (s === t) /\ s === t IN E) \/
    (exists s t i. a = formsubst i (t === s) /\ s === t IN E)
    ==> (forall s t. a = s === t ==> (forall u v. s IN esubterms E u v)) [sufficient3] by STRIP_TAC, first, second;
  qed by ONCE_REWRITE_TAC [aprovable_CASES], sufficient3;
  (exists s t. a = s === t /\ E |--_axiom s === t) \/
  (exists s t u.
       a = s === u /\
       E |--_axiom s === t /\
       E |---- t === u /\
       t IN esubterms E s u)
  ==> (forall s t. a = s === t ==> (forall u v. s IN esubterms E u v)) [sufficient] by SUBGOAL_THEN
    `!a. E |--_axiom a
         ==> !s t. (a = (s === t))
                   ==> !u v. s IN esubterms E u v`
    (fun th ->
       then_ (then_ STRIP_TAC (ASM_REWRITE_TAC [EQUAL_INJ_ALT]))
         (ASM_MESON_TAC [th])), sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [scprovable_CASES], sufficient;
|miz}));;

let SCPROVABLE_CPROVABLE_LEMMA = Miz3_inline.prove
 (`(!a. E |--_achain a ==> !s t. (a = (s === t)) ==> E |--_sachain s === t) /\
   (!a. E |--_cchain a ==> !s t. (a = (s === t)) ==> E |--_scchain s === t) /\
   (!a. E |--_cong a ==> !s t. (a = (s === t)) ==> E |--_scong s === t) /\
   (!a. E |--- a ==> !s t. (a = (s === t)) ==> E |---- s === t)`,
  ("@binding:Logic/birkhoff.ml:367:4:SCPROVABLE_CPROVABLE_LEMMA:0", {miz|parameter E be form->bool;
(forall a.
     E |--_achain a
     ==> (forall s t. a = s === t ==> E |--_sachain s === t)) /\
(forall a.
     E |--_cchain a
     ==> (forall s t. a = s === t ==> E |--_scchain s === t)) /\
(forall a.
     E |--_cong a ==> (forall s t. a = s === t ==> E |--_scong s === t)) /\
(forall a. E |--- a ==> (forall s t. a = s === t ==> E |---- s === t))
proof
  now [first]
    let t s u be term;
    assume E |--_axiom s === t [hyp];
    assume E |---- t === u [hyp2];
    thus E |--_sachain s === u
    proof
      (exists s' t' i.
           (termsubst i s' = s /\ termsubst i t' = t) /\ s' === t' IN E)
      ==> t IN esubterms E s u [first2] by then_
        (then_
           (then_
              (thenl_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_ (REWRITE_TAC [LEFT_IMP_EXISTS_THM])
                                   (MAP_EVERY X_GEN_TAC
                                      [`v:term`;
                                      `w:term`;
                                      `i:num->term`]))
                                (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)))
                             (ASM_REWRITE_TAC []))
                          (REWRITE_TAC
                             [esubterms;
                             subtermss;
                             IN_UNIONS;
                             IN_ELIM_THM;
                             IN_INSERT]))
                       (EXISTS_TAC `subtermsa (formsubst i (v === w))`))
                    CONJ_TAC) [ASM_MESON_TAC []; ALL_TAC])
              (REWRITE_TAC [subtermsa; FORMSUBST_EQ]))
           (REWRITE_TAC [subtermsa; Equal_DEF; MAP; LIST_UNION; UNION_EMPTY]))
        (MESON_TAC [IN_UNION; SUBTERMS_REFL]), hyp2;
      (exists s' t' i.
           (termsubst i t' = s /\ termsubst i s' = t) /\ s' === t' IN E)
      ==> t IN esubterms E s u [second] by then_
        (then_
           (then_
              (thenl_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_ (REWRITE_TAC [LEFT_IMP_EXISTS_THM])
                                   (MAP_EVERY X_GEN_TAC
                                      [`v:term`;
                                      `w:term`;
                                      `i:num->term`]))
                                (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)))
                             (ASM_REWRITE_TAC []))
                          (REWRITE_TAC
                             [esubterms;
                             subtermss;
                             IN_UNIONS;
                             IN_ELIM_THM;
                             IN_INSERT]))
                       (EXISTS_TAC `subtermsa (formsubst i (v === w))`))
                    CONJ_TAC) [ASM_MESON_TAC []; ALL_TAC])
              (REWRITE_TAC [subtermsa; FORMSUBST_EQ]))
           (REWRITE_TAC [subtermsa; Equal_DEF; MAP; LIST_UNION; UNION_EMPTY]))
        (MESON_TAC [IN_UNION; SUBTERMS_REFL]), hyp2;
      (exists s' t' i.
           (termsubst i s' = s /\ termsubst i t' = t) /\ s' === t' IN E) \/
      (exists s' t' i.
           (termsubst i t' = s /\ termsubst i s' = t) /\ s' === t' IN E)
      ==> t IN esubterms E s u [sufficient8] by DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN MP_TAC), hyp2, first2, second;
      (exists s' t' i. s === t = formsubst i (s' === t') /\ s' === t' IN E) \/
      (exists s' t' i. s === t = formsubst i (t' === s') /\ s' === t' IN E)
      ==> t IN esubterms E s u [sufficient7] by REWRITE_TAC [FORMSUBST_EQ; EQUAL_INJ_ALT], sufficient8;
      t IN esubterms E s u [sufficient6] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [aprovable_CASES])), hyp, hyp2, sufficient7;
      E |--_axiom s === t /\ E |---- t === u /\ t IN esubterms E s u [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient6;
      exists t.
          E |--_axiom s === t /\ E |---- t === u /\ t IN esubterms E s u [sufficient4] by EXISTS_TAC `t:term`, hyp, hyp2, sufficient5;
    qed by MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC_ALL scprovable_RULES))), sufficient4;
  end;
  now [second2]
    let t s u be term;
    assume E |--_scong s === t [hyp3];
    assume E |--_sachain t === u [hyp4];
    thus E |--_scchain s === u
    proof
      E |--_scong s === t /\ E |--_sachain t === u /\ t IN esubterms E s u [sufficient10] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SCPROVABLE_SUBTERMS]), hyp3, hyp4;
      exists t.
          E |--_scong s === t /\
          E |--_sachain t === u /\
          t IN esubterms E s u [sufficient9] by EXISTS_TAC `t:term`, hyp3, hyp4, sufficient10;
    qed by MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL scprovable_RULES))), sufficient9;
  end;
  (forall s t u.
       E |--_axiom s === t /\ E |---- t === u ==> E |--_sachain s === u) /\
  (forall s t u.
       E |--_scong s === t /\ E |--_sachain t === u
       ==> E |--_scchain s === u) [sufficient3] by REPEAT STRIP_TAC, first, second2;
  (forall s t. E |--_axiom s === t ==> E |--_sachain s === t) /\
  (forall s t. E |--_scong s === t ==> E |--_scchain s === t) /\
  (forall s t u.
       E |--_axiom s === t /\ E |---- t === u ==> E |--_sachain s === u) /\
  (forall s t u.
       E |--_scong s === t /\ E |--_sachain t === u
       ==> E |--_scchain s === u) /\
  (forall f a b.
       ALL2 (\l r. E |---- l === r) a b ==> E |--_scong Fn f a === Fn f b) /\
  (forall s t.
       s = t \/ E |--_sachain s === t \/ E |--_scchain s === t
       ==> E |---- s === t) [sufficient2] by REWRITE_TAC [scprovable_RULES], sufficient3;
  (forall s t.
       E |--_axiom s === t
       ==> (forall s' t'.
                s === t = s' === t' ==> E |--_sachain s' === t')) /\
  (forall s t.
       (forall s' t'. s === t = s' === t' ==> E |--_scong s' === t')
       ==> (forall s' t'.
                s === t = s' === t' ==> E |--_scchain s' === t')) /\
  (forall s t u.
       E |--_axiom s === t /\
       (forall s t'. t === u = s === t' ==> E |---- s === t')
       ==> (forall s' t. s === u = s' === t ==> E |--_sachain s' === t)) /\
  (forall s t u.
       (forall s' t'. s === t = s' === t' ==> E |--_scong s' === t') /\
       (forall s t'. t === u = s === t' ==> E |--_sachain s === t')
       ==> (forall s' t. s === u = s' === t ==> E |--_scchain s' === t)) /\
  (forall f a b.
       ALL2 (\l r. forall s t. l === r = s === t ==> E |---- s === t) a b
       ==> (forall s t.
                Fn f a === Fn f b = s === t ==> E |--_scong s === t)) /\
  (forall s t.
       s = t \/
       (forall s' t'. s === t = s' === t' ==> E |--_sachain s' === t') \/
       (forall s' t'. s === t = s' === t' ==> E |--_scchain s' === t')
       ==> (forall s' t'. s === t = s' === t' ==> E |---- s' === t')) [sufficient] by SIMP_TAC
    [EQUAL_INJ_ALT;
    LEFT_FORALL_IMP_THM;
    RIGHT_EXISTS_AND_THM;
    LEFT_EXISTS_AND_THM;
    EXISTS_REFL], sufficient2;
qed by MATCH_MP_TAC cprovable_INDUCT, sufficient;
|miz}));;

let SCPROVABLE_CPROVABLE = Miz3_inline.prove
 (`!E s t. (E |--- s === t) <=> (E |---- s === t)`,
  ("@binding:Logic/birkhoff.ml:395:4:SCPROVABLE_CPROVABLE:0", {miz|forall E s t. E |--- s === t <=> E |---- s === t
proof
  let E be form->bool;
  let s t be term;
  E |--- s === t ==> E |---- s === t [forward] by ASM_MESON_TAC [SCPROVABLE_CPROVABLE_LEMMA];
  E |---- s === t ==> E |--- s === t [backward]
  proof
    (forall s t. E |--_axiom s === t ==> E |--_achain s === t) /\
    (forall s t. E |--_cong s === t ==> E |--_cchain s === t) /\
    (forall s t u.
         E |--_axiom s === t /\ E |--- t === u /\ t IN esubterms E s u
         ==> E |--_achain s === u) /\
    (forall s t u.
         E |--_cong s === t /\ E |--_achain t === u /\ t IN esubterms E s u
         ==> E |--_cchain s === u) /\
    (forall f a b.
         ALL2 (\l r. E |--- l === r) a b ==> E |--_cong Fn f a === Fn f b) /\
    (forall s t.
         s = t \/ E |--_achain s === t \/ E |--_cchain s === t
         ==> E |--- s === t) [sufficient3] by (REWRITE_TAC [cprovable_RULES] THEN MESON_TAC [cprovable_RULES]);
    (forall s t.
         E |--_axiom s === t
         ==> (forall s' t'. s === t = s' === t' ==> E |--_achain s' === t')) /\
    (forall s t.
         (forall s' t'. s === t = s' === t' ==> E |--_cong s' === t')
         ==> (forall s' t'. s === t = s' === t' ==> E |--_cchain s' === t')) /\
    (forall s t u.
         E |--_axiom s === t /\
         (forall s t'. t === u = s === t' ==> E |--- s === t') /\
         t IN esubterms E s u
         ==> (forall s' t. s === u = s' === t ==> E |--_achain s' === t)) /\
    (forall s t u.
         (forall s' t'. s === t = s' === t' ==> E |--_cong s' === t') /\
         (forall s t'. t === u = s === t' ==> E |--_achain s === t') /\
         t IN esubterms E s u
         ==> (forall s' t. s === u = s' === t ==> E |--_cchain s' === t)) /\
    (forall f a b.
         ALL2 (\l r. forall s t. l === r = s === t ==> E |--- s === t) a b
         ==> (forall s t.
                  Fn f a === Fn f b = s === t ==> E |--_cong s === t)) /\
    (forall s t.
         s = t \/
         (forall s' t'. s === t = s' === t' ==> E |--_achain s' === t') \/
         (forall s' t'. s === t = s' === t' ==> E |--_cchain s' === t')
         ==> (forall s' t'. s === t = s' === t' ==> E |--- s' === t')) [sufficient2] by SIMP_TAC
      [EQUAL_INJ_ALT;
      LEFT_FORALL_IMP_THM;
      RIGHT_EXISTS_AND_THM;
      LEFT_EXISTS_AND_THM;
      EXISTS_REFL], sufficient3;
    (forall a.
         E |--_sachain a
         ==> (forall s t. a = s === t ==> E |--_achain s === t)) /\
    (forall a.
         E |--_scchain a
         ==> (forall s t. a = s === t ==> E |--_cchain s === t)) /\
    (forall a.
         E |--_scong a ==> (forall s t. a = s === t ==> E |--_cong s === t)) /\
    (forall a. E |---- a ==> (forall s t. a = s === t ==> E |--- s === t)) [sufficient] by MATCH_MP_TAC scprovable_INDUCT, sufficient2;
  qed by SUBGOAL_THEN
    `(!a. E |--_sachain a ==> !s t. (a = (s === t)) ==> E |--_achain s === t) /\
      (!a. E |--_scchain a ==> !s t. (a = (s === t)) ==> E |--_cchain s === t) /\
      (!a. E |--_scong a ==> !s t. (a = (s === t)) ==> E |--_cong s === t) /\
      (!a. E |---- a ==> !s t. (a = (s === t)) ==> E |--- s === t)`
    (fun th -> MESON_TAC [th]), sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let SCPROVABLE_PROVABLE = Miz3_inline.prove
 (`!E s t. (E |--- s === t) <=> (E |- s === t)`,
  ("@binding:Logic/birkhoff.ml:410:4:SCPROVABLE_PROVABLE:0", {miz|forall E s t. E |--- s === t <=> E |- s === t by MESON_TAC [SCPROVABLE_CPROVABLE; CPROVABLE_PROVABLE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Clausal version of equality properties.                                   *)
(* ------------------------------------------------------------------------- *)

let Eqclause_Func = new_definition
  `Eqclause_Func (f,n) =
      set_of_list
        (CONS (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))
              (MAP (\(s,t). Not(s === t)) (Varpairs n)))`;;

let Eqclause_Pred = new_definition
  `Eqclause_Pred (p,n) =
       set_of_list
        (CONS (Atom p (MAP SND (Varpairs n)))
              (CONS (Not(Atom p (MAP FST (Varpairs n))))
                    (MAP (\(s,t). Not(s === t)) (Varpairs n))))`;;

let Eqclauses_DEF = new_definition
  `Eqclauses L =
     {(V 0 === V 0)} INSERT
     {(Not(V 0 === V 1)), (Not(V 2 === V 1)), (V 0 === V 2)} INSERT
     ({Eqclause_Func fa | fa IN FST L} UNION
      {Eqclause_Pred pa | pa IN SND L})`;;

let EQCLAUSE_EQAXIOM_FUNC = Miz3_inline.prove
 (`!M f n. ~(Dom M :A->bool = {})
           ==> (M satisfies {(interp(Eqclause_Func (f,n)))} <=>
                M satisfies {(Eqaxiom_Func (f,n))})`,
  ("@binding:Logic/birkhoff.ml:438:4:EQCLAUSE_EQAXIOM_FUNC:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) f n. (~(Dom M = {})
==> (M satisfies {interp (Eqclause_Func (f,n))} <=>
     M satisfies {Eqaxiom_Func (f,n)}))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let f n be num;
  ~(Dom M = {})
  ==> ((forall v.
            valuation M v
            ==> holds M v
                (Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n))) \/
                (exists p.
                     p IN
                     set_of_list
                     (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                     holds M v p)) <=>
       (forall v.
            valuation M v
            ==> holds M v
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True)
            ==> holds M v
                (Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n))))) [sufficient9]
  proof
    assume ~(Dom M = {}) [hyp];
    now [sufficient12]
      let v be num->A;
      thus (\v.
           valuation M v
           ==> holds M v
               (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) \/
               (exists p.
                    p IN
                    set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                    holds M v p))
      v <=>
      (\v.
           valuation M v
           ==> holds M v
               (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True)
           ==> holds M v
               (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))))
      v
      proof
        valuation M v
        ==> (holds M v
             (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) \/
             (exists p.
                  p IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                  holds M v p) <=>
             holds M v (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True)
             ==> holds M v
                 (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))) [sufficient14]
        proof
          assume valuation M v [hyp2];
          forall p1 p2 a1.
              (ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) a1 <=>
               holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True))
              ==> (((\x. ~holds M v x) o (\(s,t). Not (s === t))) (p1,p2) /\
                   holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True) <=>
                   holds M v ((\(s,t). s === t) (p1,p2)) /\
                   holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) [sufficient23]
          proof
            let p1 p2 be term;
            let a1 be (term#term)list;
            assume ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) a1 <=>
            holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True) [hyp3];
            ~holds M v (Not (p1 === p2)) /\
            holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True) <=>
            holds M v (p1 === p2) /\
            holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True) [sufficient24] by REWRITE_TAC [HOLDS];
          qed by REWRITE_TAC [o_THM], sufficient24;
          forall a0 a1.
              (ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) a1 <=>
               holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True))
              ==> (((\x. ~holds M v x) o (\(s,t). Not (s === t))) a0 /\
                   holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True) <=>
                   holds M v ((\(s,t). s === t) a0) /\
                   holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) [sufficient22] by GEN_REWRITE_TAC I [FORALL_PAIR_THM], hyp, hyp2, sufficient23;
          forall a0 a1.
              (ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) a1 <=>
               holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True))
              ==> (((\x. ~holds M v x) o (\(s,t). Not (s === t))) a0 /\
                   ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) a1 <=>
                   holds M v ((\(s,t). s === t) a0) /\
                   holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) [sufficient21] by SIMP_TAC [], hyp, hyp2, sufficient22;
          (ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) [] <=>
           holds M v (ITLIST (&&) (MAP (\(s,t). s === t) []) True)) /\
          (forall a0 a1.
               (ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) a1 <=>
                holds M v (ITLIST (&&) (MAP (\(s,t). s === t) a1) True))
               ==> (ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                    (CONS a0 a1) <=>
                    holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) (CONS a0 a1)) True))) [sufficient20] by REWRITE_TAC [ALL; ITLIST; HOLDS; MAP], sufficient21;
          forall l.
              ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) l <=>
              holds M v (ITLIST (&&) (MAP (\(s,t). s === t) l) True) [sufficient19] by MATCH_MP_TAC list_INDUCT, sufficient20;
          forall l.
              ~EX (\p. holds M v p) (MAP (\(s,t). Not (s === t)) l) <=>
              holds M v (ITLIST (&&) (MAP (\(s,t). s === t) l) True) [sufficient18] by REWRITE_TAC [NOT_EX; ALL_MAP; o_THM], sufficient19;
          forall l.
              ~(exists p.
                    holds M v p /\
                    p IN set_of_list (MAP (\(s,t). Not (s === t)) l)) <=>
              holds M v (ITLIST (&&) (MAP (\(s,t). s === t) l) True) [sufficient17] by REWRITE_TAC [EX_MEM; IN_SET_OF_LIST], sufficient18;
          forall l.
              ~(exists p.
                    p IN set_of_list (MAP (\(s,t). Not (s === t)) l) /\
                    holds M v p) <=>
              holds M v (ITLIST (&&) (MAP (\(s,t). s === t) l) True) [sufficient16] by ONCE_REWRITE_TAC [CONJ_SYM], sufficient17;
          ~(exists p.
                p IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                holds M v p) <=>
          holds M v (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True) [sufficient15] by SPEC_TAC (`Varpairs n`, `l:(term#term)list`), hyp, hyp2, sufficient16;
        qed by MATCH_MP_TAC (TAUT `(~a <=> b) ==> (c \/ a <=> b ==> c)`), sufficient15;
        valuation M v
        ==> holds M v
            (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) \/
            (exists p.
                 p IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                 holds M v p) <=>
        valuation M v
        ==> holds M v (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True)
        ==> holds M v
            (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) [sufficient13] by MATCH_MP_TAC
          (TAUT `(a ==> (b <=> c)) ==> (a ==> b <=> a ==> c)`), sufficient14;
      qed by REWRITE_TAC [], sufficient13;
    end;
    forall x.
        (\v.
             valuation M v
             ==> holds M v
                 (Fn f (MAP FST (Varpairs n)) ===
                  Fn f (MAP SND (Varpairs n))) \/
                 (exists p.
                      p IN
                      set_of_list
                      (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                      holds M v p))
        x <=>
        (\v.
             valuation M v
             ==> holds M v
                 (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True)
             ==> holds M v
                 (Fn f (MAP FST (Varpairs n)) ===
                  Fn f (MAP SND (Varpairs n))))
        x [sufficient11] by X_GEN_TAC `v:num->A`, hyp, sufficient12;
    (\v.
         valuation M v
         ==> holds M v
             (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) \/
             (exists p.
                  p IN
                  set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                  holds M v p)) =
    (\v.
         valuation M v
         ==> holds M v
             (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True)
         ==> holds M v
             (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))) [sufficient10] by GEN_REWRITE_TAC I [FUN_EQ_THM], hyp, sufficient11;
  qed by AP_TERM_TAC, sufficient10;
  ~(Dom M = {})
  ==> ((forall v.
            valuation M v
            ==> (exists p.
                     p =
                     Fn f (MAP FST (Varpairs n)) ===
                     Fn f (MAP SND (Varpairs n)) /\
                     holds M v p) \/
                (exists p.
                     p IN
                     set_of_list
                     (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                     holds M v p)) <=>
       (forall v.
            valuation M v
            ==> holds M v
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True)
            ==> holds M v
                (Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n))))) [sufficient8] by REWRITE_TAC [UNWIND_THM2], sufficient9;
  ~(Dom M = {})
  ==> ((forall v.
            valuation M v
            ==> (exists p.
                     (p =
                      Fn f (MAP FST (Varpairs n)) ===
                      Fn f (MAP SND (Varpairs n)) \/
                      p IN
                      set_of_list
                      (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
                     holds M v p)) <=>
       (forall v.
            valuation M v
            ==> holds M v
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True)
            ==> holds M v
                (Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n))))) [sufficient7] by REWRITE_TAC
    [TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`;
    EXISTS_OR_THM], sufficient8;
  ~(Dom M = {})
  ==> ((forall v.
            valuation M v
            ==> (exists p.
                     p IN
                     set_of_list
                     (CONS
                      (Fn f (MAP FST (Varpairs n)) ===
                       Fn f (MAP SND (Varpairs n)))
                     (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
                     holds M v p)) <=>
       (forall v.
            valuation M v
            ==> holds M v
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True -->
                 Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n))))) [sufficient6] by REWRITE_TAC [set_of_list; IN_INSERT; HOLDS], sufficient7;
  ~(Dom M = {})
  ==> ((forall v.
            valuation M v
            ==> holds M v
                (interp
                (set_of_list
                (CONS
                 (Fn f (MAP FST (Varpairs n)) ===
                  Fn f (MAP SND (Varpairs n)))
                (MAP (\(s,t). Not (s === t)) (Varpairs n)))))) <=>
       (forall v.
            valuation M v
            ==> holds M v
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True -->
                 Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n))))) [sufficient5] by SIMP_TAC [HOLDS_INTERP; FINITE_SET_OF_LIST], sufficient6;
  ~(Dom M = {})
  ==> ((forall v.
            valuation M v
            ==> holds M v
                (interp
                (set_of_list
                (CONS
                 (Fn f (MAP FST (Varpairs n)) ===
                  Fn f (MAP SND (Varpairs n)))
                (MAP (\(s,t). Not (s === t)) (Varpairs n)))))) <=>
       (forall v.
            valuation M v
            ==> holds M v
                (uclose
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True -->
                 Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n)))))) [sufficient4] by SIMP_TAC [HOLDS_UCLOSE_ALL_EQ], sufficient5;
  ~(Dom M = {})
  ==> ((forall v.
            valuation M v /\
            (exists p.
                 p =
                 interp
                 (set_of_list
                 (CONS
                  (Fn f (MAP FST (Varpairs n)) ===
                   Fn f (MAP SND (Varpairs n)))
                 (MAP (\(s,t). Not (s === t)) (Varpairs n)))))
            ==> holds M v
                (interp
                (set_of_list
                (CONS
                 (Fn f (MAP FST (Varpairs n)) ===
                  Fn f (MAP SND (Varpairs n)))
                (MAP (\(s,t). Not (s === t)) (Varpairs n)))))) <=>
       (forall v.
            valuation M v /\
            (exists p.
                 p =
                 uclose
                 (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True -->
                  Fn f (MAP FST (Varpairs n)) ===
                  Fn f (MAP SND (Varpairs n))))
            ==> holds M v
                (uclose
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True -->
                 Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n)))))) [sufficient3] by REWRITE_TAC [EXISTS_REFL], sufficient4;
  ~(Dom M = {})
  ==> ((forall v p.
            valuation M v /\
            p =
            interp
            (set_of_list
            (CONS
             (Fn f (MAP FST (Varpairs n)) ===
              Fn f (MAP SND (Varpairs n)))
            (MAP (\(s,t). Not (s === t)) (Varpairs n))))
            ==> holds M v
                (interp
                (set_of_list
                (CONS
                 (Fn f (MAP FST (Varpairs n)) ===
                  Fn f (MAP SND (Varpairs n)))
                (MAP (\(s,t). Not (s === t)) (Varpairs n)))))) <=>
       (forall v p.
            valuation M v /\
            p =
            uclose
            (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True -->
             Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))
            ==> holds M v
                (uclose
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True -->
                 Fn f (MAP FST (Varpairs n)) ===
                 Fn f (MAP SND (Varpairs n)))))) [sufficient2] by REWRITE_TAC [LEFT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM], sufficient3;
  ~(Dom M = {})
  ==> (M satisfies
       {interp
        (set_of_list
        (CONS
         (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))
        (MAP (\(s,t). Not (s === t)) (Varpairs n))))} <=>
       M satisfies
       {uclose
        (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True -->
         Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))}) [sufficient] by SIMP_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY], sufficient2;
qed by REWRITE_TAC [Eqclause_Func; Eqaxiom_Func], sufficient;
|miz}));;

let Eqaxiom_Pred_imp = new_definition
  `Eqaxiom_Pred_imp (p,n) =
        uclose
         (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True
          --> Atom p (MAP FST (Varpairs n))
              --> Atom p (MAP SND (Varpairs n)))`;;

let lemma = Miz3_inline.prove(`a INSERT s = {a} UNION s`,("@binding:Logic/birkhoff.ml:474:4:lemma:0", {miz|parameter a be ?246468;
parameter s be ?246468->bool;
a INSERT s = {a} UNION s by SET_TAC [];
|miz}));;

let EQCLAUSES_EQAXIOMS = Miz3_inline.prove
 (`!M L. ~(Dom M :A->bool = {})
         ==> (M satisfies (IMAGE interp (Eqclauses L)) <=>
              M satisfies (Eqaxioms L))`,
  ("@binding:Logic/birkhoff.ml:476:4:EQCLAUSES_EQAXIOMS:0", {miz|(!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 !L.
     ~(Dom M = {})
     ==> (M satisfies IMAGE interp (Eqclauses L)) =
         (M satisfies Eqaxioms L)) [1]
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let L be (num#num->bool)#(num#num->bool);
  assume ~(Dom M = {}) [2];
  (!v. valuation M v ==> (?p. p = V 0 === V 0 /\ holds M v p)) =
  (!v. valuation M v ==> holds M v (V 0 === V 0)) [3]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),2;
  (!v. valuation M v ==> (?p. p IN {V 0 === V 0} /\ holds M v p)) =
  (!v. valuation M v ==> holds M v (V 0 === V 0)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_SING]),2,3;
  (!v. valuation M v ==> holds M v (interp {V 0 === V 0})) =
  (!v. valuation M v ==> holds M v (V 0 === V 0)) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [HOLDS_INTERP; FINITE_RULES]),2,4;
  (!v. valuation M v ==> holds M v (interp {V 0 === V 0})) =
  (!v. valuation M v ==> holds M v (!! 0 (V 0 === V 0))) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [HOLDS_UCLOSE]),2,5;
  (M satisfies {interp {V 0 === V 0}}) =
  (M satisfies {!! 0 (V 0 === V 0)}) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SATISFIES_1]),2,6;
  M satisfies {!! 0 (V 0 === V 0)}
  ==> (M satisfies
       {interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}} /\
       M satisfies IMAGE interp {Eqclause_Func fa | fa IN FST L} /\
       M satisfies IMAGE interp {Eqclause_Pred pa | pa IN SND L}) =
      (M satisfies
       {!! 0
        (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
       M satisfies {Eqaxiom_Func fa | fa IN FST L} /\
       M satisfies {Eqaxiom_Pred pa | pa IN SND L}) [8]
  proof
    assume M satisfies {!! 0 (V 0 === V 0)} [9];
    !v.
    (valuation M v
    ==> ~holds M v (V 0 === V 1) \/
    ~holds M v (V 2 === V 1) \/
    holds M v (V 0 === V 2)) =
    (valuation M v
    ==> holds M v (V 0 === V 1)
    ==> holds M v (V 2 === V 1)
    ==> holds M v (V 0 === V 2)) [10]
    proof
      let v be num->A;
    qed by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC TAUT),2,9;
    (\v.
    valuation M v
    ==> ~holds M v (V 0 === V 1) \/
    ~holds M v (V 2 === V 1) \/
    holds M v (V 0 === V 2)) =
    (\v.
    valuation M v
    ==> holds M v (V 0 === V 1)
    ==> holds M v (V 2 === V 1)
    ==> holds M v (V 0 === V 2)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),2,9,10;
    (!v.
    valuation M v
    ==> ~holds M v (V 0 === V 1) \/
    ~holds M v (V 2 === V 1) \/
    holds M v (V 0 === V 2)) =
    (!v.
    valuation M v
    ==> holds M v (V 0 === V 1)
    ==> holds M v (V 2 === V 1)
    ==> holds M v (V 0 === V 2)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),2,9,11;
    (!v.
    valuation M v
    ==> holds M v (Not (V 0 === V 1)) \/
    holds M v (Not (V 2 === V 1)) \/
    holds M v (V 0 === V 2)) =
    (!v.
    valuation M v
    ==> holds M v (V 0 === V 1)
    ==> holds M v (V 2 === V 1)
    ==> holds M v (V 0 === V 2)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HOLDS]),2,9,12;
    (!v.
    valuation M v
    ==> (?p.
        p = Not (V 0 === V 1) /\ holds M v p \/
        p = Not (V 2 === V 1) /\ holds M v p \/
        p = V 0 === V 2 /\ holds M v p)) =
    (!v.
    valuation M v
    ==> holds M v (V 0 === V 1)
    ==> holds M v (V 2 === V 1)
    ==> holds M v (V 0 === V 2)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_OR_THM; UNWIND_THM2]),2,9,13;
    (!v.
    valuation M v
    ==> (?p.
        (p = Not (V 0 === V 1) \/
         p = Not (V 2 === V 1) \/
         p = V 0 === V 2) /\
        holds M v p)) =
    (!v.
    valuation M v
    ==> holds M v (V 0 === V 1)
    ==> holds M v (V 2 === V 1)
    ==> holds M v (V 0 === V 2)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c")]),2,9,14;
    (!v.
    valuation M v
    ==> (?p.
        p IN {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
        holds M v p)) =
    (!v.
    valuation M v
    ==> holds M v (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; HOLDS]),2,9,15;
    (!v.
    valuation M v
    ==> holds M v
    (interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2})) =
    (!v.
    valuation M v
    ==> holds M v (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [HOLDS_INTERP; FINITE_INSERT; FINITE_EMPTY]),2,9,16;
    (!v.
    valuation M v
    ==> holds M v
    (interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2})) =
    (!v.
    valuation M v
    ==> holds M v
    (!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))))) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [HOLDS_UCLOSE]),2,9,17;
    (M satisfies {interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}}) =
    (M satisfies
    {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SATISFIES_1]),2,9,18;
    M satisfies
    {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}
    ==> (M satisfies IMAGE interp {Eqclause_Func fa | fa IN FST L} /\
    M satisfies IMAGE interp {Eqclause_Pred pa | pa IN SND L}) =
    (M satisfies {Eqaxiom_Func fa | fa IN FST L} /\
    M satisfies {Eqaxiom_Pred pa | pa IN SND L}) [20]
    proof
      assume M satisfies
             {!! 0
              (!! 1
              (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} [21];
      (!f n.
           (!v.
                valuation M v
                ==> holds M v (interp (Eqclause_Func (f,n)))) =
           (!v. valuation M v ==> holds M v (Eqaxiom_Func (f,n))))
      ==> (!x v p1 p2.
               valuation M v /\
               p1,p2 IN FST L /\
               x = Eqclause_Func (p1,p2)
               ==> holds M v (interp (Eqclause_Func (p1,p2)))) =
          (!v p p1 p2.
               valuation M v /\
               p1,p2 IN FST L /\
               p = Eqaxiom_Func (p1,p2)
               ==> holds M v (Eqaxiom_Func (p1,p2))) [22]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),2,9,21;
      (!f n.
           (!v.
                valuation M v
                ==> holds M v (interp (Eqclause_Func (f,n)))) =
           (!v. valuation M v ==> holds M v (Eqaxiom_Func (f,n))))
      ==> (!x v fa.
               valuation M v /\ fa IN FST L /\ x = Eqclause_Func fa
               ==> holds M v (interp (Eqclause_Func fa))) =
          (!v p fa.
               valuation M v /\ fa IN FST L /\ p = Eqaxiom_Func fa
               ==> holds M v (Eqaxiom_Func fa)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [FORALL_PAIR_THM]),2,9,21,22;
      (!f n.
           (M satisfies {interp (Eqclause_Func (f,n))}) =
           (M satisfies {Eqaxiom_Func (f,n)}))
      ==> (!x v fa.
               valuation M v /\ fa IN FST L /\ x = Eqclause_Func fa
               ==> holds M v (interp (Eqclause_Func fa))) =
          (!v p fa.
               valuation M v /\ fa IN FST L /\ p = Eqaxiom_Func fa
               ==> holds M v (Eqaxiom_Func fa)) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SATISFIES_1]),2,9,21,23;
      (!x v fa.
           valuation M v /\ fa IN FST L /\ x = Eqclause_Func fa
           ==> holds M v (interp (Eqclause_Func fa))) =
      (!v p fa.
           valuation M v /\ fa IN FST L /\ p = Eqaxiom_Func fa
           ==> holds M v (Eqaxiom_Func fa)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP EQCLAUSE_EQAXIOM_FUNC))),2,9,21,24;
      (!x v.
           valuation M v /\ (?fa. fa IN FST L /\ x = Eqclause_Func fa)
           ==> holds M v (interp x)) =
      (!v p.
           valuation M v /\ (?fa. fa IN FST L /\ p = Eqaxiom_Func fa)
           ==> holds M v p) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),2,9,21,25;
      (!x v.
           valuation M v /\ x IN {Eqclause_Func fa | fa IN FST L}
           ==> holds M v (interp x)) =
      (M satisfies {Eqaxiom_Func fa | fa IN FST L}) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_ELIM_THM]),2,9,21,26;
      (M satisfies IMAGE interp {Eqclause_Func fa | fa IN FST L}) =
      (M satisfies {Eqaxiom_Func fa | fa IN FST L}) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SATISFIES_IMAGE]),2,9,21,27;
      M satisfies {Eqaxiom_Func fa | fa IN FST L}
      ==> (M satisfies IMAGE interp {Eqclause_Pred pa | pa IN SND L}) =
          (M satisfies {Eqaxiom_Pred pa | pa IN SND L}) [29]
      proof
        assume M satisfies {Eqaxiom_Func fa | fa IN FST L} [30];
        !p n.
            (!v.
                 valuation M v
                 ==> holds M v (interp (Eqclause_Pred (p,n)))) =
            (!v. valuation M v ==> holds M v (Eqaxiom_Pred (p,n))) [31]
        proof
          let p be num;
          !n.
              (!v.
                   valuation M v
                   ==> holds M v (interp (Eqclause_Pred (p,n)))) =
              (!v. valuation M v ==> holds M v (Eqaxiom_Pred (p,n))) [32]
          proof
            let n be num;
            !v.
                (\v.
                     valuation M v
                     ==> holds M v (Atom p (MAP SND (Varpairs n))) \/
                         holds M v
                         (Not (Atom p (MAP FST (Varpairs n)))) \/
                         (?p.
                              p IN
                              set_of_list
                              (MAP (\(s,t). Not (s === t))
                              (Varpairs n)) /\
                              holds M v p))
                v =
                (\v.
                     valuation M v
                     ==> holds M v
                         (ITLIST (&&)
                          (MAP (\(s,t). s === t) (Varpairs n))
                         True)
                     ==> Pred M p
                         (MAP (termval M v) (MAP FST (Varpairs n)))
                     ==> Pred M p
                         (MAP (termval M v) (MAP SND (Varpairs n))))
                v [33]
            proof
              let v be num->A;
              valuation M v
              ==> (holds M v (Atom p (MAP SND (Varpairs n))) \/
                   holds M v (Not (Atom p (MAP FST (Varpairs n)))) \/
                   (?p.
                        p IN
                        set_of_list
                        (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                        holds M v p)) =
                  (holds M v
                   (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                   True)
                   ==> Pred M p
                       (MAP (termval M v) (MAP FST (Varpairs n)))
                   ==> Pred M p
                       (MAP (termval M v) (MAP SND (Varpairs n)))) [34]
              proof
                assume valuation M v [35];
                !p1 p2 a1.
                    ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                    a1 =
                    holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)
                    ==> (((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                         (p1,p2) /\
                         holds M v
                         (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) =
                        (holds M v ((\(s,t). s === t) (p1,p2)) /\
                         holds M v
                         (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) [36]
                proof
                  let p1 p2 be term;
                  let a1 be (term#term)list;
                  assume ALL
                         ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                         a1 =
                         holds M v
                         (ITLIST (&&) (MAP (\(s,t). s === t) a1) True) [37];
                  (~holds M v (Not (p1 === p2)) /\
                   holds M v
                   (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) =
                  (holds M v (p1 === p2) /\
                   holds M v
                   (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) [38]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [HOLDS]),2,9,21,30,35,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),2,9,21,30,35,37,38;
                !a0 a1.
                    ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                    a1 =
                    holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)
                    ==> (((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                         a0 /\
                         holds M v
                         (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) =
                        (holds M v ((\(s,t). s === t) a0) /\
                         holds M v
                         (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),2,9,21,30,35,36;
                !a0 a1.
                    ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                    a1 =
                    holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)
                    ==> (((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                         a0 /\
                         ALL
                         ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                         a1) =
                        (holds M v ((\(s,t). s === t) a0) /\
                         holds M v
                         (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC []),2,9,21,30,35,39;
                ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t))) [] =
                holds M v (ITLIST (&&) (MAP (\(s,t). s === t) []) True) /\
                (!a0 a1.
                     ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                     a1 =
                     holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) a1) True)
                     ==> ALL
                         ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                         (CONS a0 a1) =
                         holds M v
                         (ITLIST (&&)
                          (MAP (\(s,t). s === t) (CONS a0 a1))
                         True)) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL; ITLIST; HOLDS; MAP]),2,9,21,30,35,40;
                !l.
                    ALL ((\x. ~holds M v x) o (\(s,t). Not (s === t)))
                    l =
                    holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) l) True) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC list_INDUCT),2,9,21,30,35,41;
                !l.
                    ~EX (\p. holds M v p)
                     (MAP (\(s,t). Not (s === t)) l) =
                    holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) l) True) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EX; ALL_MAP; o_THM]),2,9,21,30,35,42;
                !l.
                    ~(?p.
                          holds M v p /\
                          p IN
                          set_of_list (MAP (\(s,t). Not (s === t)) l)) =
                    holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) l) True) [44]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EX_MEM; IN_SET_OF_LIST]),2,9,21,30,35,43;
                !l.
                    ~(?p.
                          p IN
                          set_of_list (MAP (\(s,t). Not (s === t)) l) /\
                          holds M v p) =
                    holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) l) True) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),2,9,21,30,35,44;
                ~(?p.
                      p IN
                      set_of_list
                      (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                      holds M v p) =
                holds M v
                (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "Varpairs n"), (parse_term "l:(term#term)list"))),2,9,21,30,35,45;
                (Pred M p (MAP (termval M v) (MAP SND (Varpairs n))) \/
                 ~Pred M p (MAP (termval M v) (MAP FST (Varpairs n))) \/
                 (?p.
                      p IN
                      set_of_list
                      (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                      holds M v p)) =
                (holds M v
                 (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                 True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n)))
                 ==> Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n)))) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(~c <=> d) ==> (a \\/ ~b \\/ c <=> d ==> b ==> a)"))),2,9,21,30,35,46;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),2,9,21,30,35,47;
              (valuation M v
               ==> holds M v (Atom p (MAP SND (Varpairs n))) \/
                   holds M v (Not (Atom p (MAP FST (Varpairs n)))) \/
                   (?p.
                        p IN
                        set_of_list
                        (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                        holds M v p)) =
              (valuation M v
               ==> holds M v
                   (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                   True)
               ==> Pred M p (MAP (termval M v) (MAP FST (Varpairs n)))
               ==> Pred M p (MAP (termval M v) (MAP SND (Varpairs n)))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a ==> b <=> a ==> c)"))),2,9,21,30,34;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),2,9,21,30,48;
            !x.
                (\v.
                     valuation M v
                     ==> holds M v (Atom p (MAP SND (Varpairs n))) \/
                         holds M v
                         (Not (Atom p (MAP FST (Varpairs n)))) \/
                         (?p.
                              p IN
                              set_of_list
                              (MAP (\(s,t). Not (s === t))
                              (Varpairs n)) /\
                              holds M v p))
                x =
                (\v.
                     valuation M v
                     ==> holds M v
                         (ITLIST (&&)
                          (MAP (\(s,t). s === t) (Varpairs n))
                         True)
                     ==> Pred M p
                         (MAP (termval M v) (MAP FST (Varpairs n)))
                     ==> Pred M p
                         (MAP (termval M v) (MAP SND (Varpairs n))))
                x [49]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num->A"))),2,9,21,30,33;
            (\v.
                 valuation M v
                 ==> holds M v (Atom p (MAP SND (Varpairs n))) \/
                     holds M v (Not (Atom p (MAP FST (Varpairs n)))) \/
                     (?p.
                          p IN
                          set_of_list
                          (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                          holds M v p)) =
            (\v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                     True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n)))
                 ==> Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n)))) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),2,9,21,30,49;
            (!v.
                 valuation M v
                 ==> holds M v (Atom p (MAP SND (Varpairs n))) \/
                     holds M v (Not (Atom p (MAP FST (Varpairs n)))) \/
                     (?p.
                          p IN
                          set_of_list
                          (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                          holds M v p)) =
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                     True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n)))
                 ==> Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n)))) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),2,9,21,30,50;
            (!v.
                 valuation M v
                 ==> (?p'.
                          p' = Atom p (MAP SND (Varpairs n)) /\
                          holds M v p') \/
                     (?p'.
                          p' = Not (Atom p (MAP FST (Varpairs n))) /\
                          holds M v p') \/
                     (?p.
                          p IN
                          set_of_list
                          (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                          holds M v p)) =
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                     True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n)))
                 ==> Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n)))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),2,9,21,30,51;
            (!v.
                 valuation M v
                 ==> (?p'.
                          (p' = Atom p (MAP SND (Varpairs n)) \/
                           p' = Not (Atom p (MAP FST (Varpairs n))) \/
                           p' IN
                           set_of_list
                           (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
                          holds M v p')) =
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                     True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n)))
                 ==> Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n)))) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c");
  EXISTS_OR_THM]),2,9,21,30,52;
            (!v.
                 valuation M v
                 ==> (?p'.
                          p' IN
                          set_of_list
                          (CONS (Atom p (MAP SND (Varpairs n)))
                          (CONS (Not (Atom p (MAP FST (Varpairs n))))
                          (MAP (\(s,t). Not (s === t)) (Varpairs n)))) /\
                          holds M v p')) =
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True -->
                      Atom p (MAP FST (Varpairs n)) -->
                      Atom p (MAP SND (Varpairs n)))) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list; IN_INSERT; HOLDS]),2,9,21,30,53;
            (!v.
                 valuation M v
                 ==> holds M v
                     (interp
                     (set_of_list
                     (CONS (Atom p (MAP SND (Varpairs n)))
                     (CONS (Not (Atom p (MAP FST (Varpairs n))))
                     (MAP (\(s,t). Not (s === t)) (Varpairs n))))))) =
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True -->
                      Atom p (MAP FST (Varpairs n)) -->
                      Atom p (MAP SND (Varpairs n)))) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [HOLDS_INTERP; FINITE_SET_OF_LIST]),2,9,21,30,54;
            (!v.
                 valuation M v
                 ==> holds M v
                     (interp
                     (set_of_list
                     (CONS (Atom p (MAP SND (Varpairs n)))
                     (CONS (Not (Atom p (MAP FST (Varpairs n))))
                     (MAP (\(s,t). Not (s === t)) (Varpairs n))))))) =
            (!v.
                 valuation M v
                 ==> holds M v
                     (uclose
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True -->
                      Atom p (MAP FST (Varpairs n)) -->
                      Atom p (MAP SND (Varpairs n))))) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [HOLDS_UCLOSE_ALL_EQ]),2,9,21,30,55;
            (!v.
                 valuation M v
                 ==> holds M v (interp (Eqclause_Pred (p,n)))) =
            (!v. valuation M v ==> holds M v (Eqaxiom_Pred_imp (p,n))) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Eqclause_Pred; Eqaxiom_Pred_imp]),2,9,21,30,56;
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                     True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n)))
                 ==> Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n))))
            ==> (!v.
                     valuation M v
                     ==> holds M v
                         (ITLIST (&&)
                          (MAP (\(s,t). s === t) (Varpairs n))
                         True)
                     ==> Pred M p
                         (MAP (termval M v) (MAP FST (Varpairs n))) =
                         Pred M p
                         (MAP (termval M v) (MAP SND (Varpairs n)))) [58]
            proof
              assume !v.
                         valuation M v
                         ==> holds M v
                             (ITLIST (&&)
                              (MAP (\(s,t). s === t) (Varpairs n))
                             True)
                         ==> Pred M p
                             (MAP (termval M v) (MAP FST (Varpairs n)))
                         ==> Pred M p
                             (MAP (termval M v) (MAP SND (Varpairs n))) [59];
              !v.
                  valuation M v
                  ==> holds M v
                      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True)
                  ==> Pred M p
                      (MAP (termval M v) (MAP FST (Varpairs n))) =
                      Pred M p
                      (MAP (termval M v) (MAP SND (Varpairs n))) [60]
              proof
                let v be num->A;
                valuation M v
                ==> holds M v
                    (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                    True)
                ==> Pred M p (MAP (termval M v) (MAP FST (Varpairs n))) =
                    Pred M p (MAP (termval M v) (MAP SND (Varpairs n))) [61]
                proof
                  assume valuation M v [62];
                  holds M v
                  (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                  True)
                  ==> Pred M p
                      (MAP (termval M v) (MAP FST (Varpairs n))) =
                      Pred M p
                      (MAP (termval M v) (MAP SND (Varpairs n))) [63]
                  proof
                    assume holds M v
                           (ITLIST (&&)
                            (MAP (\(s,t). s === t) (Varpairs n))
                           True) [64];
                    Pred M p (MAP (termval M v) (MAP FST (Varpairs n)))
                    ==> Pred M p
                        (MAP (termval M v) (MAP SND (Varpairs n))) [65]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),2,9,21,30,59,62,64;
                    Pred M p (MAP (termval M v) (MAP SND (Varpairs n)))
                    ==> Pred M p
                        (MAP (termval M v) (MAP FST (Varpairs n))) [66]
                    proof
                      assume Pred M p
                             (MAP (termval M v) (MAP SND (Varpairs n))) [67];
                      !x.
                          (if EVEN x then v (x + 1) else v (x - 1)) IN
                          Dom M [68]
                      proof
                        let x be num;
                        EVEN x ==> v (x + 1) IN Dom M [69]
                        proof
                          assume EVEN x [70];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [valuation]),2,9,21,30,62,70;
                        ~EVEN x ==> v (x - 1) IN Dom M [71]
                        proof
                          assume ~EVEN x [72];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [valuation]),2,9,21,30,62,72;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,9,21,30,62,69,71;
                      valuation M
                      (\x. if EVEN x then v (x + 1) else v (x - 1)) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),2,9,21,30,62,68;
                      !w x y.
                          valuation M w
                          ==> holds M w (V x === V y) =
                              holds M w (V y === V x) [74]
                      proof
                        let w be num->A;
                        !y x.
                            valuation M w
                            ==> holds M w (V x === V y) =
                                holds M w (V y === V x) [75]
                        proof
                          let y x be num;
                          assume valuation M w [76];
                          ((!x. w x IN Dom M)
                          ==> (!x. v x IN Dom M)
                          ==> ((!x'.
                                    (if x' = 2 then w x else w y) IN
                                    Dom M)
                               ==> Pred M 0 [w y; w y]) /\
                              ((!x'.
                                    (if x' = 2 then w x else w y) IN
                                    Dom M)
                               ==> Pred M 0 [w y; w y]
                               ==> Pred M 0 [w x; w y]
                               ==> Pred M 0 [w y; w x])
                          ==> ((!x'.
                                    (if x' = 2 then w y else w x) IN
                                    Dom M)
                               ==> Pred M 0 [w x; w x]) /\
                              ((!x'.
                                    (if x' = 2 then w y else w x) IN
                                    Dom M)
                               ==> Pred M 0 [w x; w x]
                               ==> Pred M 0 [w y; w x]
                               ==> Pred M 0 [w x; w y])
                          ==> Pred M 0 [w x; w y] = Pred M 0 [w y; w x]) [77]
                          proof
                            assume !x. w x IN Dom M [78];
                            assume !x. v x IN Dom M [79];
                            (Pred M 0 [w y; w y] /\
                            (Pred M 0 [w y; w y]
                             ==> Pred M 0 [w x; w y]
                             ==> Pred M 0 [w y; w x])
                            ==> Pred M 0 [w x; w x] /\
                                (Pred M 0 [w x; w x]
                                 ==> Pred M 0 [w y; w x]
                                 ==> Pred M 0 [w x; w y])
                            ==> Pred M 0 [w x; w y] =
                                Pred M 0 [w y; w x]) [80]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC TAUT),2,30,79,78;
                            (((!x'.
                                  if x' = 2
                                  then w x IN Dom M
                                  else w y IN Dom M)
                             ==> Pred M 0 [w y; w y]) /\
                            ((!x'.
                                  if x' = 2
                                  then w x IN Dom M
                                  else w y IN Dom M)
                             ==> Pred M 0 [w y; w y]
                             ==> Pred M 0 [w x; w y]
                             ==> Pred M 0 [w y; w x])
                            ==> ((!x'.
                                      if x' = 2
                                      then w y IN Dom M
                                      else w x IN Dom M)
                                 ==> Pred M 0 [w x; w x]) /\
                                ((!x'.
                                      if x' = 2
                                      then w y IN Dom M
                                      else w x IN Dom M)
                                 ==> Pred M 0 [w x; w x]
                                 ==> Pred M 0 [w y; w x]
                                 ==> Pred M 0 [w x; w y])
                            ==> Pred M 0 [w x; w y] =
                                Pred M 0 [w y; w x]) [81]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [COND_ID]),2,30,79,78,80;
                            (((!x'.
                                  (if x' = 2
                                   then (IN) (w x)
                                   else (IN) (w y))
                                  (Dom M))
                             ==> Pred M 0 [w y; w y]) /\
                            ((!x'.
                                  (if x' = 2
                                   then (IN) (w x)
                                   else (IN) (w y))
                                  (Dom M))
                             ==> Pred M 0 [w y; w y]
                             ==> Pred M 0 [w x; w y]
                             ==> Pred M 0 [w y; w x])
                            ==> ((!x'.
                                      (if x' = 2
                                       then (IN) (w y)
                                       else (IN) (w x))
                                      (Dom M))
                                 ==> Pred M 0 [w x; w x]) /\
                                ((!x'.
                                      (if x' = 2
                                       then (IN) (w y)
                                       else (IN) (w x))
                                      (Dom M))
                                 ==> Pred M 0 [w x; w x]
                                 ==> Pred M 0 [w y; w x]
                                 ==> Pred M 0 [w x; w y])
                            ==> Pred M 0 [w x; w y] =
                                Pred M 0 [w y; w x]) [82]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),2,30,79,78,81;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),2,30,79,78,82;
                          (((!x'.
                                (if x' = 2 then w x else w y) IN Dom M)
                           ==> Pred M 0 [w y; w y]) /\
                          ((!x'.
                                (if x' = 2 then w x else w y) IN Dom M)
                           ==> Pred M 0 [w y; w y]
                           ==> Pred M 0 [w x; w y]
                           ==> Pred M 0 [w y; w x])
                          ==> ((!x'.
                                    (if x' = 2 then w y else w x) IN
                                    Dom M)
                               ==> Pred M 0 [w x; w x]) /\
                              ((!x'.
                                    (if x' = 2 then w y else w x) IN
                                    Dom M)
                               ==> Pred M 0 [w x; w x]
                               ==> Pred M 0 [w y; w x]
                               ==> Pred M 0 [w x; w y])
                          ==> Pred M 0 [w x; w y] = Pred M 0 [w y; w x]) [83]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation])),2,30,62,76,77;
                          (valuation M (\n. if n = 2 then w x else w y)
                           ==> holds M (\n. if n = 2 then w x else w y)
                               (V 0 === V 0)) /\
                          (valuation M (\n. if n = 2 then w x else w y)
                           ==> holds M (\n. if n = 2 then w x else w y)
                               (V 0 === V 1 -->
                                V 2 === V 1 -->
                                V 0 === V 2))
                          ==> (valuation M
                               (\n. if n = 2 then w y else w x)
                               ==> holds M
                                   (\n. if n = 2 then w y else w x)
                                   (V 0 === V 0)) /\
                              (valuation M
                               (\n. if n = 2 then w y else w x)
                               ==> holds M
                                   (\n. if n = 2 then w y else w x)
                                   (V 0 === V 1 -->
                                    V 2 === V 1 -->
                                    V 0 === V 2))
                          ==> holds M w (V x === V y) =
                              holds M w (V y === V x) [84]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS; Equal_DEF; MAP; termval; ARITH_EQ; valuation]),2,30,62,76,83;
                          (!v.
                               (valuation M v
                                ==> holds M v (V 0 === V 0)) /\
                               (valuation M v
                                ==> holds M v
                                    (V 0 === V 1 -->
                                     V 2 === V 1 -->
                                     V 0 === V 2)))
                          ==> holds M w (V x === V y) =
                              holds M w (V y === V x) [85]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_
       (MP_TAC
          (SPEC (parse_term "\\n. if n = 2 then (w:num->A)(y) else w(x)") th))
       (MP_TAC
          (SPEC (parse_term "\\n. if n = 2 then (w:num->A)(x) else w(y)") th)))),2,30,62,76,84;
                          (!v.
                               valuation M v
                               ==> holds M v (V 0 === V 0)) /\
                          (!v.
                               valuation M v
                               ==> holds M v
                                   (V 0 === V 1 -->
                                    V 2 === V 1 -->
                                    V 0 === V 2))
                          ==> holds M w (V x === V y) =
                              holds M w (V y === V x) [86]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [AND_FORALL_THM]),2,30,62,76,85;
                          (!v.
                               valuation M v
                               ==> holds M v (V 0 === V 0))
                          ==> (!v.
                                   valuation M v
                                   ==> holds M v
                                       (V 0 === V 1 -->
                                        V 2 === V 1 -->
                                        V 0 === V 2))
                          ==> holds M w (V x === V y) =
                              holds M w (V y === V x) [87]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),2,30,62,76,86;
                          (!v.
                               valuation M v
                               ==> holds M v (!! 0 (V 0 === V 0)))
                          ==> (!v.
                                   valuation M v
                                   ==> holds M v
                                       (!! 0
                                       (!! 1
                                       (!! 2
                                       (V 0 === V 1 -->
                                        V 2 === V 1 -->
                                        V 0 === V 2)))))
                          ==> holds M w (V x === V y) =
                              holds M w (V y === V x) [88]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HOLDS_UCLOSE]),2,30,62,76,87;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [SATISFIES_1])))),2,9,21,30,62,76,88;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),2,9,21,30,62,75;
                      !v x y.
                          valuation M v
                          ==> holds M v (V x === V y) =
                              holds M v (V y === V x) [89]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num->A")),2,9,21,30,62,74;
                      (!v x y.
                           valuation M v
                           ==> holds M v (V x === V y) =
                               holds M v (V y === V x))
                      ==> holds M v
                          (ITLIST (&&)
                           (MAP (\(s,t). s === t) (Varpairs n))
                          True) =
                          holds M
                          (\x. if EVEN x then v (x + 1) else v (x - 1))
                          (ITLIST (&&)
                           (MAP (\(s,t). s === t) (Varpairs n))
                          True) /\
                          Pred M p
                          (MAP (termval M v) (MAP SND (Varpairs n))) =
                          Pred M p
                          (MAP
                           (termval M
                            (\x.
                                 if EVEN x
                                 then v (x + 1)
                                 else v (x - 1)) o
                            FST)
                          (Varpairs n)) /\
                          Pred M p
                          (MAP
                           (termval M
                            (\x.
                                 if EVEN x
                                 then v (x + 1)
                                 else v (x - 1)) o
                            SND)
                          (Varpairs n)) =
                          Pred M p
                          (MAP (termval M v o FST) (Varpairs n)) [90]
                      proof
                        assume !v x y.
                                   valuation M v
                                   ==> holds M v (V x === V y) =
                                       holds M v (V y === V x) [91];
                        holds M v
                        (ITLIST (&&)
                         (MAP (\(s,t). s === t) (Varpairs 0))
                        True) =
                        holds M
                        (\x. if EVEN x then v (x + 1) else v (x - 1))
                        (ITLIST (&&)
                         (MAP (\(s,t). s === t) (Varpairs 0))
                        True) [92]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [Varpairs_DEF; MAP; ITLIST; HOLDS]),2,9,21,30,62,91;
                        !n.
                            holds M v
                            (ITLIST (&&)
                             (MAP (\(s,t). s === t) (Varpairs n))
                            True) =
                            holds M
                            (\x.
                                 if EVEN x
                                 then v (x + 1)
                                 else v (x - 1))
                            (ITLIST (&&)
                             (MAP (\(s,t). s === t) (Varpairs n))
                            True)
                            ==> holds M v
                                (ITLIST (&&)
                                 (MAP (\(s,t). s === t)
                                 (Varpairs (SUC n)))
                                True) =
                                holds M
                                (\x.
                                     if EVEN x
                                     then v (x + 1)
                                     else v (x - 1))
                                (ITLIST (&&)
                                 (MAP (\(s,t). s === t)
                                 (Varpairs (SUC n)))
                                True) [93]
                        proof
                          let n be num;
                          assume holds M v
                                 (ITLIST (&&)
                                  (MAP (\(s,t). s === t) (Varpairs n))
                                 True) =
                                 holds M
                                 (\x.
                                      if EVEN x
                                      then v (x + 1)
                                      else v (x - 1))
                                 (ITLIST (&&)
                                  (MAP (\(s,t). s === t) (Varpairs n))
                                 True) [94];
                          holds M v (V (2 * n) === V (2 * n + 1)) =
                          holds M v (V (2 * n + 1) === V (2 * n)) [95]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),2,9,21,30,62,91,94;
                          (Pred M 0 [v (2 * n + 1); v (2 * n)] =
                          Pred M 0 [v (2 * n + 1); v ((2 * n + 1) - 1)]) [96]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_SUB]),2,9,21,30,62,91,94;
                          (Pred M 0 [v (2 * n + 1); v (2 * n)] =
                          Pred M 0
                          [if EVEN (2 * n)
                           then v (2 * n + 1)
                           else v (2 * n - 1);
                           if EVEN (2 * n + 1)
                           then v ((2 * n + 1) + 1)
                           else v ((2 * n + 1) - 1)]) [97]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH]),2,9,21,30,62,91,94,96;
                          holds M v (V (2 * n + 1) === V (2 * n)) =
                          holds M
                          (\x. if EVEN x then v (x + 1) else v (x - 1))
                          (V (2 * n) === V (2 * n + 1)) [98]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS; Equal_DEF; MAP; termval; ARITH_EQ]),2,9,21,30,62,91,94,97;
                          holds M v (V (2 * n) === V (2 * n + 1)) =
                          holds M v (V (2 * n + 1) === V (2 * n)) /\
                          holds M v (V (2 * n + 1) === V (2 * n)) =
                          holds M
                          (\x. if EVEN x then v (x + 1) else v (x - 1))
                          (V (2 * n) === V (2 * n + 1)) [99]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,9,21,30,62,91,94,95,98;
                          ?y.
                              holds M v (V (2 * n) === V (2 * n + 1)) =
                              y /\
                              y =
                              holds M
                              (\x.
                                   if EVEN x
                                   then v (x + 1)
                                   else v (x - 1))
                              (V (2 * n) === V (2 * n + 1)) [100]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "holds M (v:num->A) (V(2 * n + 1) === V(2 * n))")),2,9,21,30,62,91,94,99;
                          holds M v (V (2 * n) === V (2 * n + 1)) =
                          holds M
                          (\x. if EVEN x then v (x + 1) else v (x - 1))
                          (V (2 * n) === V (2 * n + 1)) [101]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),2,9,21,30,62,91,94,100;
                          (/\)
                          (holds M v (V (2 * n) === V (2 * n + 1))) =
                          (/\)
                          (holds M
                           (\x.
                                if EVEN x then v (x + 1) else v (x - 1))
                          (V (2 * n) === V (2 * n + 1))) [102]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,9,21,30,62,91,94,101;
                          (holds M v (V (2 * n) === V (2 * n + 1)) /\
                           holds M
                           (\x.
                                if EVEN x then v (x + 1) else v (x - 1))
                           (ITLIST (&&)
                            (MAP (\(s,t). s === t) (Varpairs n))
                           True)) =
                          (holds M
                           (\x.
                                if EVEN x then v (x + 1) else v (x - 1))
                           (V (2 * n) === V (2 * n + 1)) /\
                           holds M
                           (\x.
                                if EVEN x then v (x + 1) else v (x - 1))
                           (ITLIST (&&)
                            (MAP (\(s,t). s === t) (Varpairs n))
                           True)) [103]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),2,9,21,30,62,91,94,102;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [Varpairs_DEF; MAP; ITLIST; HOLDS]),2,9,21,30,62,91,94,103;
                        !n.
                            holds M v
                            (ITLIST (&&)
                             (MAP (\(s,t). s === t) (Varpairs n))
                            True) =
                            holds M
                            (\x.
                                 if EVEN x
                                 then v (x + 1)
                                 else v (x - 1))
                            (ITLIST (&&)
                             (MAP (\(s,t). s === t) (Varpairs n))
                            True) [104]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),2,9,21,30,62,91,92,93;
                        holds M v
                        (ITLIST (&&)
                         (MAP (\(s,t). s === t) (Varpairs n))
                        True) =
                        holds M
                        (\x. if EVEN x then v (x + 1) else v (x - 1))
                        (ITLIST (&&)
                         (MAP (\(s,t). s === t) (Varpairs n))
                        True) [105]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),2,9,21,30,62,91,104;
                        Pred M p
                        (MAP (termval M v) (MAP SND (Varpairs n))) =
                        Pred M p
                        (MAP
                         (termval M
                          (\x. if EVEN x then v (x + 1) else v (x - 1)) o
                          FST)
                        (Varpairs n)) [106]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (then_
  (then_
     (then_
        (then_
           (then_ AP_TERM_TAC
              (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))))
           INDUCT_TAC) (ASM_REWRITE_TAC [Varpairs_DEF; MAP]))
     (REWRITE_TAC [CONS_11]))
  (REWRITE_TAC [ADD_SUB; o_THM; termval; EVEN_ADD; EVEN_MULT; ARITH])),2,9,21,30,62,91;
                        Pred M p
                        (MAP
                         (termval M
                          (\x. if EVEN x then v (x + 1) else v (x - 1)) o
                          SND)
                        (Varpairs n)) =
                        Pred M p (MAP (termval M v o FST) (Varpairs n)) [107]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (then_
  (then_
     (then_
        (then_
           (then_ AP_TERM_TAC
              (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))))
           INDUCT_TAC) (ASM_REWRITE_TAC [Varpairs_DEF; MAP]))
     (REWRITE_TAC [CONS_11]))
  (REWRITE_TAC [ADD_SUB; o_THM; termval; EVEN_ADD; EVEN_MULT; ARITH])),2,9,21,30,62,91;
                        Pred M p
                        (MAP (termval M v) (MAP SND (Varpairs n))) =
                        Pred M p
                        (MAP
                         (termval M
                          (\x. if EVEN x then v (x + 1) else v (x - 1)) o
                          FST)
                        (Varpairs n)) /\
                        Pred M p
                        (MAP
                         (termval M
                          (\x. if EVEN x then v (x + 1) else v (x - 1)) o
                          SND)
                        (Varpairs n)) =
                        Pred M p (MAP (termval M v o FST) (Varpairs n)) [108]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,9,21,30,62,91,106,107;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,9,21,30,62,91,105,108;
                      holds M v
                      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True) =
                      holds M
                      (\x. if EVEN x then v (x + 1) else v (x - 1))
                      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True) /\
                      Pred M p
                      (MAP (termval M v) (MAP SND (Varpairs n))) =
                      Pred M p
                      (MAP
                       (termval M
                        (\x. if EVEN x then v (x + 1) else v (x - 1)) o
                        FST)
                      (Varpairs n)) /\
                      Pred M p
                      (MAP
                       (termval M
                        (\x. if EVEN x then v (x + 1) else v (x - 1)) o
                        SND)
                      (Varpairs n)) =
                      Pred M p (MAP (termval M v o FST) (Varpairs n)) [109] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!v:num->A x y. valuation M v\n                   ==> (holds M v (V x === V y) <=> holds M v (V y === V x))")
  ASSUME_TAC),2,9,21,30,62,89,90;
                      valuation M
                      (\x. if EVEN x then v (x + 1) else v (x - 1)) /\
                      holds M v
                      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True) =
                      holds M
                      (\x. if EVEN x then v (x + 1) else v (x - 1))
                      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True) /\
                      Pred M p
                      (MAP (termval M v) (MAP SND (Varpairs n))) =
                      Pred M p
                      (MAP
                       (termval M
                        (\x. if EVEN x then v (x + 1) else v (x - 1)) o
                        FST)
                      (Varpairs n)) /\
                      Pred M p
                      (MAP
                       (termval M
                        (\x. if EVEN x then v (x + 1) else v (x - 1)) o
                        SND)
                      (Varpairs n)) =
                      Pred M p (MAP (termval M v o FST) (Varpairs n)) [110]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,9,21,30,62,73,109;
                      holds M v
                      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True)
                      ==> Pred M p
                          (MAP (termval M v) (MAP SND (Varpairs n)))
                      ==> (valuation M
                           (\x.
                                if EVEN x then v (x + 1) else v (x - 1))
                           ==> holds M
                               (\x.
                                    if EVEN x
                                    then v (x + 1)
                                    else v (x - 1))
                               (ITLIST (&&)
                                (MAP (\(s,t). s === t) (Varpairs n))
                               True)
                           ==> Pred M p
                               (MAP
                                (termval M
                                 (\x.
                                      if EVEN x
                                      then v (x + 1)
                                      else v (x - 1)) o
                                 FST)
                               (Varpairs n))
                           ==> Pred M p
                               (MAP
                                (termval M
                                 (\x.
                                      if EVEN x
                                      then v (x + 1)
                                      else v (x - 1)) o
                                 SND)
                               (Varpairs n)))
                      ==> Pred M p
                          (MAP (termval M v o FST) (Varpairs n)) [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "a /\\ (x <=> b) /\\ (y <=> c) /\\ (d <=> e)\n    ==> x ==> y ==> (a ==> b ==> c ==> d) ==> e"))),2,9,21,30,62,110;
                      (valuation M
                       (\x. if EVEN x then v (x + 1) else v (x - 1))
                       ==> holds M
                           (\x.
                                if EVEN x then v (x + 1) else v (x - 1))
                           (ITLIST (&&)
                            (MAP (\(s,t). s === t) (Varpairs n))
                           True)
                       ==> Pred M p
                           (MAP
                            (termval M
                             (\x.
                                  if EVEN x
                                  then v (x + 1)
                                  else v (x - 1)) o
                             FST)
                           (Varpairs n))
                       ==> Pred M p
                           (MAP
                            (termval M
                             (\x.
                                  if EVEN x
                                  then v (x + 1)
                                  else v (x - 1)) o
                             SND)
                           (Varpairs n)))
                      ==> Pred M p
                          (MAP (termval M v o FST) (Varpairs n)) [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "Pred M p (MAP (termval M (v:num->A)) (MAP SND (Varpairs n)))";
  parse_term
    "holds M (v:num->A)\n             (ITLIST (&&) (MAP (\\(s,t). s === t) (Varpairs n)) True)"]),2,9,21,30,62,64,67,111;
                      (valuation M
                       (\x. if EVEN x then v (x + 1) else v (x - 1))
                       ==> holds M
                           (\x.
                                if EVEN x then v (x + 1) else v (x - 1))
                           (ITLIST (&&)
                            (MAP (\(s,t). s === t) (Varpairs n))
                           True)
                       ==> Pred M p
                           (MAP
                            (termval M
                            (\x.
                                 if EVEN x
                                 then v (x + 1)
                                 else v (x - 1)))
                           (MAP FST (Varpairs n)))
                       ==> Pred M p
                           (MAP
                            (termval M
                            (\x.
                                 if EVEN x
                                 then v (x + 1)
                                 else v (x - 1)))
                           (MAP SND (Varpairs n))))
                      ==> Pred M p
                          (MAP (termval M v) (MAP FST (Varpairs n))) [113]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),2,9,21,30,62,64,67,112;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPEC (parse_term "\\x. if EVEN(x) then v(x + 1):A else v(x - 1)")))),2,9,21,30,59,62,64,67,113;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),2,9,21,30,59,62,64,65,66;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,9,21,30,59,62,63;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),2,9,21,30,59,61;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num->A")),2,9,21,30,59,60;
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                     True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n))) =
                     Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n))))
            ==> (!v.
                     valuation M v
                     ==> holds M v
                         (ITLIST (&&)
                          (MAP (\(s,t). s === t) (Varpairs n))
                         True)
                     ==> Pred M p
                         (MAP (termval M v) (MAP FST (Varpairs n)))
                     ==> Pred M p
                         (MAP (termval M v) (MAP SND (Varpairs n)))) [114]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC []),2,9,21,30;
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                     True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n)))
                 ==> Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n)))) =
            (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                     True)
                 ==> Pred M p
                     (MAP (termval M v) (MAP FST (Varpairs n))) =
                     Pred M p
                     (MAP (termval M v) (MAP SND (Varpairs n)))) [115]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (EQ_TAC),2,9,21,30,58,114;
            (!v.
                 valuation M v
                 ==> holds M v
                     (uclose
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True -->
                      Atom p (MAP FST (Varpairs n)) -->
                      Atom p (MAP SND (Varpairs n))))) =
            (!v.
                 valuation M v
                 ==> holds M v
                     (uclose
                     (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n))
                      True -->
                      (Atom p (MAP FST (Varpairs n)) <->
                       Atom p (MAP SND (Varpairs n)))))) [116]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [HOLDS_UCLOSE_ALL_EQ; HOLDS]),2,9,21,30,115;
            (!v. valuation M v ==> holds M v (Eqaxiom_Pred_imp (p,n))) =
            (!v. valuation M v ==> holds M v (Eqaxiom_Pred (p,n))) [117]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Eqaxiom_Pred_imp; Eqaxiom_Pred; HOLDS]),2,9,21,30,116;
            (!v.
                 valuation M v
                 ==> holds M v (interp (Eqclause_Pred (p,n)))) =
            (!v. valuation M v ==> holds M v (Eqaxiom_Pred_imp (p,n))) /\
            (!v. valuation M v ==> holds M v (Eqaxiom_Pred_imp (p,n))) =
            (!v. valuation M v ==> holds M v (Eqaxiom_Pred (p,n))) [118]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,9,21,30,57,117;
            ?y.
                (!v.
                     valuation M v
                     ==> holds M v (interp (Eqclause_Pred (p,n)))) =
                y /\
                y =
                (!v. valuation M v ==> holds M v (Eqaxiom_Pred (p,n))) [119]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "!v:num->A. valuation M v ==> holds M v (Eqaxiom_Pred_imp(p,n))")),2,9,21,30,118;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),2,9,21,30,119;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),2,9,21,30,32;
        (!x v.
             valuation M v /\
             (?p1 p2. p1,p2 IN SND L /\ x = Eqclause_Pred (p1,p2))
             ==> holds M v (interp x)) =
        (!v p.
             valuation M v /\
             (?p1 p2. p1,p2 IN SND L /\ p = Eqaxiom_Pred (p1,p2))
             ==> holds M v p) [120] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!p n. (!v:num->A. valuation M v\n                      ==> holds M v (interp(Eqclause_Pred(p,n)))) <=>\n          (!v:num->A. valuation M v\n                      ==> holds M v (Eqaxiom_Pred(p,n)))")
  (fun th -> MESON_TAC [th])),2,9,21,30,31;
        (!x v.
             valuation M v /\
             (?pa. pa IN SND L /\ x = Eqclause_Pred pa)
             ==> holds M v (interp x)) =
        (!v p.
             valuation M v /\ (?pa. pa IN SND L /\ p = Eqaxiom_Pred pa)
             ==> holds M v p) [121]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EXISTS_PAIR_THM]),2,9,21,30,120;
        (!x v.
             valuation M v /\ x IN {Eqclause_Pred pa | pa IN SND L}
             ==> holds M v (interp x)) =
        (M satisfies {Eqaxiom_Pred pa | pa IN SND L}) [122]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_ELIM_THM]),2,9,21,30,121;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SATISFIES_IMAGE]),2,9,21,30,122;
      (M satisfies IMAGE interp {Eqclause_Func fa | fa IN FST L}) =
      (M satisfies {Eqaxiom_Func fa | fa IN FST L}) /\
      (M satisfies {Eqaxiom_Func fa | fa IN FST L}
       ==> (M satisfies IMAGE interp {Eqclause_Pred pa | pa IN SND L}) =
           (M satisfies {Eqaxiom_Pred pa | pa IN SND L})) [123]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,9,21,28,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a' <=> a) /\\ (a ==> (b' <=> b)) ==> (a' /\\ b' <=> a /\\ b)"))),2,9,21,123;
    (M satisfies {interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}}) =
    (M satisfies
    {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}) /\
    (M satisfies
    {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}
    ==> (M satisfies IMAGE interp {Eqclause_Func fa | fa IN FST L} /\
    M satisfies IMAGE interp {Eqclause_Pred pa | pa IN SND L}) =
    (M satisfies {Eqaxiom_Func fa | fa IN FST L} /\
    M satisfies {Eqaxiom_Pred pa | pa IN SND L})) [124]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,9,19,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a' <=> a) /\\ (a ==> (b' <=> b)) ==> (a' /\\ b' <=> a /\\ b)"))),2,9,124;
  (M satisfies {interp {V 0 === V 0}}) =
  (M satisfies {!! 0 (V 0 === V 0)}) /\
  (M satisfies {!! 0 (V 0 === V 0)}
   ==> (M satisfies
        {interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}} /\
        M satisfies IMAGE interp {Eqclause_Func fa | fa IN FST L} /\
        M satisfies IMAGE interp {Eqclause_Pred pa | pa IN SND L}) =
       (M satisfies
        {!! 0
         (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
        M satisfies {Eqaxiom_Func fa | fa IN FST L} /\
        M satisfies {Eqaxiom_Pred pa | pa IN SND L})) [125]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,7,8;
  (M satisfies {interp {V 0 === V 0}} /\
   M satisfies
   {interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}} /\
   M satisfies IMAGE interp {Eqclause_Func fa | fa IN FST L} /\
   M satisfies IMAGE interp {Eqclause_Pred pa | pa IN SND L}) =
  (M satisfies {!! 0 (V 0 === V 0)} /\
   M satisfies
   {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
   M satisfies {Eqaxiom_Func fa | fa IN FST L} /\
   M satisfies {Eqaxiom_Pred pa | pa IN SND L}) [126]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a' <=> a) /\\ (a ==> (b' <=> b)) ==> (a' /\\ b' <=> a /\\ b)"))),2,125;
  (M satisfies
   {interp {V 0 === V 0}} UNION
   {interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}} UNION
   IMAGE interp {Eqclause_Func fa | fa IN FST L} UNION
   IMAGE interp {Eqclause_Pred pa | pa IN SND L}) =
  (M satisfies
   {!! 0 (V 0 === V 0)} UNION
   {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} UNION
   {Eqaxiom_Func fa | fa IN FST L} UNION
   {Eqaxiom_Pred pa | pa IN SND L}) [127]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SATISFIES_UNION]),2,126;
  (M satisfies
   interp {V 0 === V 0} INSERT
   ({interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}} UNION
    IMAGE interp {Eqclause_Func fa | fa IN FST L} UNION
    IMAGE interp {Eqclause_Pred pa | pa IN SND L})) =
  (M satisfies
   {!! 0 (V 0 === V 0)} UNION
   {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} UNION
   {Eqaxiom_Func fa | fa IN FST L} UNION
   {Eqaxiom_Pred pa | pa IN SND L}) [128]
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [lemma]),2,127;
  (M satisfies
   interp {V 0 === V 0} INSERT
   interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
   (IMAGE interp {Eqclause_Func fa | fa IN FST L} UNION
    IMAGE interp {Eqclause_Pred pa | pa IN SND L})) =
  (M satisfies
   {!! 0 (V 0 === V 0)} UNION
   {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} UNION
   {Eqaxiom_Func fa | fa IN FST L} UNION
   {Eqaxiom_Pred pa | pa IN SND L}) [129]
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV) [lemma]),2,128;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Eqclauses_DEF; Eqaxioms_DEF; IMAGE_CLAUSES; IMAGE_UNION]),2,129;
|miz}));;

let FUNCTIONS_VAREQLIST = Miz3_inline.prove
 (`!n. functions(set_of_list (MAP (\(s,t). Not(s === t)) (Varpairs n))) = {}`,
  ("@binding:Logic/birkhoff.ml:602:4:FUNCTIONS_VAREQLIST:0", {miz|!n.
    functions (set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
    {} [1]
proof
  functions {} = {} [2]
    by REWRITE_TAC [functions; NOT_IN_EMPTY; IN_ELIM_THM; EXTENSION; IN_UNIONS];
  functions (set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs 0))) =
  {} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Varpairs_DEF; MAP; set_of_list]),2;
  !n.
      functions
      (set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
      {}
      ==> functions
          (set_of_list
          (MAP (\(s,t). Not (s === t)) (Varpairs (SUC n)))) =
          {} [4]
  proof
    let n be num;
    assume functions
           (set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
           {} [5];
    (LIST_UNION :(num#num->bool)list->num#num->bool) [{}; {}] UNION {} = {} [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LIST_UNION; UNION_EMPTY]),5;
    functions_form (Not (V (2 * n) === V (2 * n + 1))) = {} [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Equal_DEF; functions_form; Not_DEF; MAP; functions_term]),5,6;
    functions
    (Not (V (2 * n) === V (2 * n + 1)) INSERT
    set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
    {} [8]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FUNCTIONS_INSERT; UNION_EMPTY]),5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Varpairs_DEF; MAP; set_of_list]),5,8;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}));;

let FUNCTIONS_TERM_FN_VARPAIRS = Miz3_inline.prove
 (`(!f n. functions_term(Fn f (MAP FST (Varpairs n))) = {(f,n)}) /\
   (!f n. functions_term(Fn f (MAP SND (Varpairs n))) = {(f,n)})`,
  ("@binding:Logic/birkhoff.ml:611:4:FUNCTIONS_TERM_FN_VARPAIRS:0", {miz|(!f n. functions_term (Fn f (MAP FST (Varpairs n))) = {(f,n)}) /\
(!f n. functions_term (Fn f (MAP SND (Varpairs n))) = {(f,n)}) [1]
proof
  !f n.
      (f,n) INSERT
      LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
      {(f,n)} [2]
  proof
    let f n be num;
    LIST_UNION (MAP functions_term (MAP FST (Varpairs 0))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs 0))) = {} [3]
      by REWRITE_TAC [Varpairs_DEF; MAP; LIST_UNION; functions_term];
    !n.
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {}
    ==> LIST_UNION (MAP functions_term (MAP FST (Varpairs (SUC n)))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs (SUC n)))) = {} [4]
    proof
      let n be num;
      assume LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
             {} /\
             LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
             {} [5];
      {} UNION LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
      {} /\
      {} UNION LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
      {} [6] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [UNION_EMPTY]),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Varpairs_DEF; MAP; LIST_UNION; functions_term]),5,6;
    !n.
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [7]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [8]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),7;
  qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "(LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {}) /\\\n    (LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {})")
  (fun th -> REWRITE_TAC [th])),8;
  !f n.
      (f,n) INSERT
      LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
      {(f,n)} [9]
  proof
    let f n be num;
    LIST_UNION (MAP functions_term (MAP FST (Varpairs 0))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs 0))) = {} [10]
      from REWRITE_TAC [Varpairs_DEF; MAP; LIST_UNION; functions_term];
    !n.
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {}
    ==> LIST_UNION (MAP functions_term (MAP FST (Varpairs (SUC n)))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs (SUC n)))) = {} [11]
    proof
      let n be num;
      assume LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
             {} /\
             LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
             {} [12];
      {} UNION LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
      {} /\
      {} UNION LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
      {} [13]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [UNION_EMPTY]),12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Varpairs_DEF; MAP; LIST_UNION; functions_term]),12,13;
    !n.
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [14]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),10,11;
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [15]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),14;
  qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "(LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {}) /\\\n    (LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {})")
  (fun th -> REWRITE_TAC [th])),15;
  (!f n.
       (f,n) INSERT
       LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
       {(f,n)}) /\
  (!f n.
       (f,n) INSERT
       LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
       {(f,n)}) [16] by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; LENGTH_VARPAIRS; LENGTH_MAP]),16;
|miz}));;

let FUNCTIONS_FORM_PRED_VARPAIRS = Miz3_inline.prove
 (`(!p n. functions_form(Atom p (MAP FST (Varpairs n))) = {}) /\
   (!p n. functions_form(Atom p (MAP SND (Varpairs n))) = {})`,
  ("@binding:Logic/birkhoff.ml:624:4:FUNCTIONS_FORM_PRED_VARPAIRS:0", {miz|(!p n. functions_form (Atom p (MAP FST (Varpairs n))) = {}) /\
(!p n. functions_form (Atom p (MAP SND (Varpairs n))) = {}) [1]
proof
  !n. LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} [2]
  proof
    let n be num;
    LIST_UNION (MAP functions_term (MAP FST (Varpairs 0))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs 0))) = {} [3]
      by REWRITE_TAC [Varpairs_DEF; MAP; LIST_UNION; functions_term];
    !n.
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {}
    ==> LIST_UNION (MAP functions_term (MAP FST (Varpairs (SUC n)))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs (SUC n)))) = {} [4]
    proof
      let n be num;
      assume LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
             {} /\
             LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
             {} [5];
      {} UNION LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
      {} /\
      {} UNION LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
      {} [6] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [UNION_EMPTY]),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Varpairs_DEF; MAP; LIST_UNION; functions_term]),5,6;
    !n.
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [7]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [8]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),7;
  qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "(LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {}) /\\\n    (LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {})")
  (fun th -> REWRITE_TAC [th])),8;
  !n. LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [9]
  proof
    let n be num;
    LIST_UNION (MAP functions_term (MAP FST (Varpairs 0))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs 0))) = {} [10]
      from REWRITE_TAC [Varpairs_DEF; MAP; LIST_UNION; functions_term];
    !n.
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {}
    ==> LIST_UNION (MAP functions_term (MAP FST (Varpairs (SUC n)))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs (SUC n)))) = {} [11]
    proof
      let n be num;
      assume LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
             {} /\
             LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
             {} [12];
      {} UNION LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
      {} /\
      {} UNION LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
      {} [13]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [UNION_EMPTY]),12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Varpairs_DEF; MAP; LIST_UNION; functions_term]),12,13;
    !n.
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [14]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),10,11;
    LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} /\
    LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [15]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),14;
  qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "(LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {}) /\\\n    (LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {})")
  (fun th -> REWRITE_TAC [th])),15;
  (!n. LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {}) /\
  (!n. LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {}) [16]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; LENGTH_VARPAIRS; LENGTH_MAP]),16;
|miz}));;

let FUNCTIONS_FORM_EQCLAUSE_FUNC = Miz3_inline.prove
 (`!fn. functions_form(interp(Eqclause_Func fn)) = {fn}`,
  ("@binding:Logic/birkhoff.ml:637:4:FUNCTIONS_FORM_EQCLAUSE_FUNC:0", {miz|forall fn. functions_form (interp (Eqclause_Func fn)) = {fn}
proof
  now [sufficient2]
    let f n be num;
    thus functions_form (interp (Eqclause_Func (f,n))) = {(f,n)}
    proof
      LIST_UNION [{(f,n)}; {(f,n)}] UNION
      functions
      (set_of_list (MAP (\(s,t). Not (Atom 0 [s; t])) (Varpairs n))) =
      {(f,n)} [sufficient6] by REWRITE_TAC [GSYM Equal_DEF; FUNCTIONS_VAREQLIST; LIST_UNION; UNION_EMPTY; UNION_ACI];
      functions_form
      (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) UNION
      functions (set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
      {(f,n)} [sufficient5] by REWRITE_TAC [functions_form; Equal_DEF; MAP; FUNCTIONS_TERM_FN_VARPAIRS], sufficient6;
      functions
      (set_of_list
      (CONS (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))
      (MAP (\(s,t). Not (s === t)) (Varpairs n)))) =
      {(f,n)} [sufficient4] by REWRITE_TAC [set_of_list; FUNCTIONS_INSERT; FUNCTIONS_UNION], sufficient5;
      functions_form
      (interp
      (set_of_list
      (CONS (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))
      (MAP (\(s,t). Not (s === t)) (Varpairs n))))) =
      {(f,n)} [sufficient3] by SIMP_TAC [FUNCTIONS_FORM_INTERP; FINITE_SET_OF_LIST], sufficient4;
    qed by REWRITE_TAC [Eqclause_Func], sufficient3;
  end;
  forall p1 p2.
      functions_form (interp (Eqclause_Func (p1,p2))) = {(p1,p2)} [sufficient] by MAP_EVERY X_GEN_TAC [`f:num`; `n:num`], sufficient2;
qed by GEN_REWRITE_TAC I [FORALL_PAIR_THM], sufficient;
|miz}));;

let FUNCTIONS_FORM_EQCLAUSE_PRED = Miz3_inline.prove
 (`!pn. functions_form(interp(Eqclause_Pred pn)) = {}`,
  ("@binding:Logic/birkhoff.ml:648:4:FUNCTIONS_FORM_EQCLAUSE_PRED:0", {miz|forall pn. functions_form (interp (Eqclause_Pred pn)) = {}
proof
  now [sufficient2]
    let p n be num;
    thus functions_form (interp (Eqclause_Pred (p,n))) = {}
    proof
      {} UNION {} UNION functions_form False = {} [sufficient9] by REWRITE_TAC [functions_form; UNION_EMPTY];
      {} UNION
      functions_form (Atom p (MAP FST (Varpairs n))) UNION
      functions_form False =
      {} [sufficient8] by REWRITE_TAC [FUNCTIONS_FORM_PRED_VARPAIRS], sufficient9;
      {} UNION functions_form (Atom p (MAP FST (Varpairs n)) --> False) = {} [sufficient7] by ONCE_REWRITE_TAC [functions_form], sufficient8;
      functions_form (Atom p (MAP SND (Varpairs n))) UNION
      functions_form (Not (Atom p (MAP FST (Varpairs n)))) =
      {} [sufficient6] by REWRITE_TAC [Not_DEF; FUNCTIONS_FORM_PRED_VARPAIRS], sufficient7;
      functions_form (Atom p (MAP SND (Varpairs n))) UNION
      functions_form (Not (Atom p (MAP FST (Varpairs n)))) UNION
      functions (set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
      {} [sufficient5] by REWRITE_TAC [FUNCTIONS_VAREQLIST; UNION_EMPTY], sufficient6;
      functions
      (set_of_list
      (CONS (Atom p (MAP SND (Varpairs n)))
      (CONS (Not (Atom p (MAP FST (Varpairs n))))
      (MAP (\(s,t). Not (s === t)) (Varpairs n))))) =
      {} [sufficient4] by REWRITE_TAC [set_of_list; FUNCTIONS_INSERT; FUNCTIONS_UNION], sufficient5;
      functions_form
      (interp
      (set_of_list
      (CONS (Atom p (MAP SND (Varpairs n)))
      (CONS (Not (Atom p (MAP FST (Varpairs n))))
      (MAP (\(s,t). Not (s === t)) (Varpairs n)))))) =
      {} [sufficient3] by SIMP_TAC [FUNCTIONS_FORM_INTERP; FINITE_SET_OF_LIST], sufficient4;
    qed by REWRITE_TAC [Eqclause_Pred], sufficient3;
  end;
  forall p1 p2. functions_form (interp (Eqclause_Pred (p1,p2))) = {} [sufficient] by MAP_EVERY X_GEN_TAC [`p:num`; `n:num`], sufficient2;
qed by GEN_REWRITE_TAC I [FORALL_PAIR_THM], sufficient;
|miz}));;

let FUNCTIONS_EQCLAUSES = Miz3_inline.prove
 (`functions(IMAGE interp (Eqclauses(language s))) = functions s`,
  ("@binding:Logic/birkhoff.ml:661:4:FUNCTIONS_EQCLAUSES:0", {miz|parameter s be form->bool;
functions (IMAGE interp (Eqclauses (language s))) = functions s
proof
  now [sufficient5]
    let f n be num;
    thus (exists t.
         (exists f.
              (exists x.
                   f = interp x /\
                   x IN
                   {V 0 === V 0} INSERT
                   {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
                   ({Eqclause_Func fa | fa IN FST (language s)} UNION
                    {Eqclause_Pred pa | pa IN SND (language s)})) /\
              t = functions_form f) /\
         f,n IN t) <=>
    (exists t. (exists f. f IN s /\ t = functions_form f) /\ f,n IN t)
    proof
      (exists t p1 p2.
           (exists t.
                (exists f. f IN s /\ t = functions_form f) /\ p1,p2 IN t) /\
           ~(t = {(p1,p2)} ==> ~(f,n = p1,p2))) <=>
      (exists t f'.
           f' IN s /\
           ~(t = functions_form f' ==> ~(f,n IN functions_form f'))) [sufficient35] by (REWRITE_TAC [PAIR_EQ; NOT_IMP] THEN MESON_TAC []);
      (exists t p1 p2.
           p1,p2 IN functions s /\ ~(t = {(p1,p2)} ==> ~(f,n = p1,p2))) <=>
      (exists t f'.
           f' IN s /\
           ~(t = functions_form f' ==> ~(f,n IN functions_form f'))) [sufficient34] by REWRITE_TAC [functions; IN_UNIONS; IN_ELIM_THM], sufficient35;
      (exists t p1 p2.
           p1,p2 IN FST (language s) /\ ~(t = {(p1,p2)} ==> ~(f,n = p1,p2))) <=>
      (exists t f'.
           f' IN s /\
           ~(t = functions_form f' ==> ~(f,n IN functions_form f'))) [sufficient33] by REWRITE_TAC [language], sufficient34;
      (exists t p1 p2.
           p1,p2 IN FST (language s) /\ ~(t = {(p1,p2)} ==> ~(f,n IN t))) \/
      (exists t p1 p2.
           p1,p2 IN SND (language s) /\ ~(t = {} ==> ~(f,n IN t))) <=>
      (exists t f'. f' IN s /\ ~(t = functions_form f' ==> ~(f,n IN t))) [sufficient32] by SIMP_TAC [IN_INSERT; NOT_IN_EMPTY], sufficient33;
      (exists t p1 p2.
           p1,p2 IN FST (language s) /\ t = {(p1,p2)} /\ f,n IN t) \/
      (exists t p1 p2. p1,p2 IN SND (language s) /\ t = {} /\ f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient31] by ONCE_REWRITE_TAC [TAUT `a /\ b /\ c <=> a /\ ~(b ==> ~c)`], sufficient32;
      (exists t p1 p2.
           p1,p2 IN FST (language s) /\
           t = functions_form (interp (Eqclause_Func (p1,p2))) /\
           f,n IN t) \/
      (exists t p1 p2.
           p1,p2 IN SND (language s) /\
           t = functions_form (interp (Eqclause_Pred (p1,p2))) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient30] by REWRITE_TAC [FUNCTIONS_FORM_EQCLAUSE_PRED; FUNCTIONS_FORM_EQCLAUSE_FUNC], sufficient31;
      (exists t p1 p2.
           p1,p2 IN FST (language s) /\
           t =
           functions_form
           (interp
           (set_of_list
           (CONS
            (Fn p1 (MAP FST (Varpairs p2)) === Fn p1 (MAP SND (Varpairs p2)))
           (MAP (\(s,t). Not (s === t)) (Varpairs p2))))) /\
           f,n IN t) \/
      (exists t p1 p2.
           p1,p2 IN SND (language s) /\
           t =
           functions_form
           (interp
           (set_of_list
           (CONS (Atom p1 (MAP SND (Varpairs p2)))
           (CONS (Not (Atom p1 (MAP FST (Varpairs p2))))
           (MAP (\(s,t). Not (s === t)) (Varpairs p2)))))) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient29] by REWRITE_TAC [GSYM Eqclause_Func; GSYM Eqclause_Pred], sufficient30;
      (exists t p1 p2.
           p1,p2 IN FST (language s) /\
           t = functions_form (interp (Eqclause_Func (p1,p2))) /\
           f,n IN t) \/
      (exists t p1 p2.
           p1,p2 IN SND (language s) /\
           t = functions_form (interp (Eqclause_Pred (p1,p2))) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient28] by REWRITE_TAC
        [Eqclause_Func; Eqclause_Pred; FINITE_SET_OF_LIST; FUNCTIONS_FORM_INTERP], sufficient29;
      (exists t fa.
           fa IN FST (language s) /\
           t = functions_form (interp (Eqclause_Func fa)) /\
           f,n IN t) \/
      (exists t pa.
           pa IN SND (language s) /\
           t = functions_form (interp (Eqclause_Pred pa)) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient27] by ONCE_REWRITE_TAC [EXISTS_PAIR_THM], sufficient28;
      (exists t fa x.
           x = Eqclause_Func fa /\
           fa IN FST (language s) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t pa x.
           x = Eqclause_Pred pa /\
           pa IN SND (language s) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient26] by REWRITE_TAC [UNWIND_THM2], sufficient27;
      (exists t fa x.
           (fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t pa x.
           (pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient25] by ONCE_REWRITE_TAC
        [TAUT `(a /\ b) /\ c /\ d <=> b /\ a /\ c /\ d`], sufficient26;
      (exists t x fa.
           (fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x pa.
           (pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient24] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV BINOP_CONV) BINDER_CONV)
        [SWAP_EXISTS_THM], sufficient25;
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient23] by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient24;
      (exists t x.
           ~((exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa)
             ==> ~(t = functions_form (interp x) /\ f,n IN t))) \/
      (exists t x.
           ~((exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa)
             ==> ~(t = functions_form (interp x) /\ f,n IN t))) <=>
      (exists t f'. ~(f' IN s ==> ~(t = functions_form f' /\ f,n IN t))) [sufficient22] by REWRITE_TAC [NOT_IMP], sufficient23;
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient21] by ONCE_REWRITE_TAC [TAUT `a /\ b <=> ~(a ==> ~b)`], sufficient22;
      f,n IN {} \/
      (exists t. t = {} /\ f,n IN t) \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient20] by REWRITE_TAC [UNWIND_THM2; NOT_IN_EMPTY], sufficient21;
      f,n IN LIST_UNION [{}; {}] \/
      (exists t.
           (t = LIST_UNION [{}; {}] UNION {} \/
            t = LIST_UNION [{}; {}] UNION {} \/
            t = LIST_UNION [{}; {}]) /\
           f,n IN t) \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient19] by REWRITE_TAC [LIST_UNION; UNION_EMPTY], sufficient20;
      f,n IN functions_form (V 0 === V 0) \/
      (exists t.
           (t = functions_form (Not (V 0 === V 1)) \/
            t = functions_form (Not (V 2 === V 1)) \/
            t = functions_form (V 0 === V 2)) /\
           f,n IN t) \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient18] by REWRITE_TAC [functions_form; Not_DEF; Equal_DEF; MAP; functions_term], sufficient19;
      f,n IN functions_form (V 0 === V 0) \/
      (exists t.
           (exists f.
                f = Not (V 0 === V 1) /\ t = functions_form f \/
                f = Not (V 2 === V 1) /\ t = functions_form f \/
                f = V 0 === V 2 /\ t = functions_form f) /\
           f,n IN t) \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient17] by REWRITE_TAC [EXISTS_OR_THM; UNWIND_THM2], sufficient18;
      f,n IN functions_form (V 0 === V 0) \/
      (exists t.
           (exists f.
                (f = Not (V 0 === V 1) \/
                 f = Not (V 2 === V 1) \/
                 f = V 0 === V 2) /\
                t = functions_form f) /\
           f,n IN t) \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient16] by REWRITE_TAC [TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`], sufficient17;
      (exists t.
           (exists f. f = V 0 === V 0 /\ t = functions_form f) /\ f,n IN t) \/
      (exists t.
           (exists f.
                (f = Not (V 0 === V 1) \/
                 f = Not (V 2 === V 1) \/
                 f = V 0 === V 2) /\
                t = functions_form f) /\
           f,n IN t) \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient15] by REWRITE_TAC [UNWIND_THM2], sufficient16;
      f,n IN functions {V 0 === V 0} \/
      f,n IN functions {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient14] by REWRITE_TAC [functions; IN_UNIONS; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY], sufficient15;
      f,n IN functions_form (interp {V 0 === V 0}) \/
      f,n IN
      functions_form
      (interp {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}) \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient13] by SIMP_TAC [FUNCTIONS_FORM_INTERP; FINITE_INSERT; FINITE_EMPTY], sufficient14;
      (exists t x.
           x = {V 0 === V 0} /\ t = functions_form (interp x) /\ f,n IN t) \/
      (exists t x.
           x = {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t) \/
      (exists t x.
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient12] by REWRITE_TAC [UNWIND_THM2], sufficient13;
      (exists t x.
           x = {V 0 === V 0} /\ t = functions_form (interp x) /\ f,n IN t \/
           x = {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
           t = functions_form (interp x) /\
           f,n IN t \/
           (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) /\
           t = functions_form (interp x) /\
           f,n IN t \/
           (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient11] by REWRITE_TAC [EXISTS_OR_THM], sufficient12;
      (exists t x.
           (x = {V 0 === V 0} \/
            x = {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} \/
            (exists fa. fa IN FST (language s) /\ x = Eqclause_Func fa) \/
            (exists pa. pa IN SND (language s) /\ x = Eqclause_Pred pa)) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient10] by REWRITE_TAC [TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`], sufficient11;
      (exists t x.
           x IN
           {V 0 === V 0} INSERT
           {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
           ({Eqclause_Func fa | fa IN FST (language s)} UNION
            {Eqclause_Pred pa | pa IN SND (language s)}) /\
           t = functions_form (interp x) /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient9] by REWRITE_TAC [IN_INSERT; IN_UNION; NOT_IN_EMPTY; IN_ELIM_THM], sufficient10;
      (exists t x f'.
           f' = interp x /\
           x IN
           {V 0 === V 0} INSERT
           {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
           ({Eqclause_Func fa | fa IN FST (language s)} UNION
            {Eqclause_Pred pa | pa IN SND (language s)}) /\
           t = functions_form f' /\
           f,n IN t) <=>
      (exists t f'. f' IN s /\ t = functions_form f' /\ f,n IN t) [sufficient8] by REWRITE_TAC [UNWIND_THM2], sufficient9;
      (exists t x f'.
           ((f' = interp x /\
             x IN
             {V 0 === V 0} INSERT
             {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
             ({Eqclause_Func fa | fa IN FST (language s)} UNION
              {Eqclause_Pred pa | pa IN SND (language s)})) /\
            t = functions_form f') /\
           f,n IN t) <=>
      (exists t f'. (f' IN s /\ t = functions_form f') /\ f,n IN t) [sufficient7] by REWRITE_TAC [GSYM CONJ_ASSOC], sufficient8;
      (exists t f' x.
           ((f' = interp x /\
             x IN
             {V 0 === V 0} INSERT
             {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
             ({Eqclause_Func fa | fa IN FST (language s)} UNION
              {Eqclause_Pred pa | pa IN SND (language s)})) /\
            t = functions_form f') /\
           f,n IN t) <=>
      (exists t f'. (f' IN s /\ t = functions_form f') /\ f,n IN t) [sufficient6] by GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [SWAP_EXISTS_THM], sufficient7;
    qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient6;
  end;
  forall p1 p2.
      (exists t.
           (exists f.
                (exists x.
                     f = interp x /\
                     x IN
                     {V 0 === V 0} INSERT
                     {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
                     ({Eqclause_Func fa | fa IN FST (language s)} UNION
                      {Eqclause_Pred pa | pa IN SND (language s)})) /\
                t = functions_form f) /\
           p1,p2 IN t) <=>
      (exists t.
           (exists f. f IN s /\ t = functions_form f) /\ p1,p2 IN t) [sufficient4] by MAP_EVERY X_GEN_TAC [`f:num`; `n:num`], sufficient5;
  forall x.
      (exists t.
           (exists f.
                (exists x.
                     f = interp x /\
                     x IN
                     {V 0 === V 0} INSERT
                     {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
                     ({Eqclause_Func fa | fa IN FST (language s)} UNION
                      {Eqclause_Pred pa | pa IN SND (language s)})) /\
                t = functions_form f) /\
           x IN t) <=>
      (exists t. (exists f. f IN s /\ t = functions_form f) /\ x IN t) [sufficient3] by GEN_REWRITE_TAC I [FORALL_PAIR_THM], sufficient4;
  forall x.
      x IN
      UNIONS
      {functions_form f | f IN
                          IMAGE interp
                          ({V 0 === V 0} INSERT
                           {Not (V 0 === V 1), Not (V 2 === V 1),
                            V 0 === V 2} INSERT
                           ({Eqclause_Func fa | fa IN FST (language s)} UNION
                            {Eqclause_Pred pa | pa IN SND (language s)}))} <=>
      x IN UNIONS {functions_form f | f IN s} [sufficient2] by REWRITE_TAC [IN_ELIM_THM; IN_IMAGE; IN_UNIONS], sufficient3;
  UNIONS
  {functions_form f | f IN
                      IMAGE interp
                      ({V 0 === V 0} INSERT
                       {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
                       ({Eqclause_Func fa | fa IN FST (language s)} UNION
                        {Eqclause_Pred pa | pa IN SND (language s)}))} =
  UNIONS {functions_form f | f IN s} [sufficient] by GEN_REWRITE_TAC I [EXTENSION], sufficient2;
qed by REWRITE_TAC [functions; Eqclauses_DEF], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Completeness.                                                             *)
(* ------------------------------------------------------------------------- *)

let FUNCTIONS_FORM_NOT_UCLOSE = Miz3_inline.prove
 (`functions_form(Not(uclose p)) = functions_form p`,
  ("@binding:Logic/birkhoff.ml:701:4:FUNCTIONS_FORM_NOT_UCLOSE:0", {miz|parameter p be form;
functions_form (Not (uclose p)) = functions_form p by REWRITE_TAC [Not_DEF; functions_form; FUNCTIONS_FORM_UCLOSE; UNION_EMPTY];
|miz}));;

let PREDICATES_FORM_NOT_UCLOSE = Miz3_inline.prove
 (`predicates_form(Not(uclose p)) = predicates_form p`,
  ("@binding:Logic/birkhoff.ml:705:4:PREDICATES_FORM_NOT_UCLOSE:0", {miz|parameter p be form;
predicates_form (Not (uclose p)) = predicates_form p by REWRITE_TAC [Not_DEF; predicates_form; PREDICATES_FORM_UCLOSE; UNION_EMPTY];
|miz}));;

let FUNCTIONS_INSERT_NOT_UCLOSE = Miz3_inline.prove
 (`functions(p INSERT s) = functions(Not(uclose p) INSERT s)`,
  ("@binding:Logic/birkhoff.ml:709:4:FUNCTIONS_INSERT_NOT_UCLOSE:0", {miz|parameter p be form;
parameter s be form->bool;
functions (p INSERT s) = functions (Not (uclose p) INSERT s)
proof
  forall x.
      (exists t.
           (exists f. f IN p INSERT s /\ t = functions_form f) /\ x IN t) <=>
      (exists t.
           (exists f.
                f IN Not (uclose p) INSERT s /\ t = functions_form f) /\
           x IN t) [sufficient2] by (REWRITE_TAC [IN_INSERT] THEN MESON_TAC [FUNCTIONS_FORM_NOT_UCLOSE]);
  forall x.
      x IN functions (p INSERT s) <=>
      x IN functions (Not (uclose p) INSERT s) [sufficient] by REWRITE_TAC [functions; IN_UNIONS; IN_ELIM_THM], sufficient2;
qed by ONCE_REWRITE_TAC [EXTENSION], sufficient;
|miz}));;

let PREDICATES_INSERT_NOT_UCLOSE = Miz3_inline.prove
 (`predicates(p INSERT s) = predicates(Not(uclose p) INSERT s)`,
  ("@binding:Logic/birkhoff.ml:715:4:PREDICATES_INSERT_NOT_UCLOSE:0", {miz|parameter p be form;
parameter s be form->bool;
predicates (p INSERT s) = predicates (Not (uclose p) INSERT s)
proof
  forall x.
      (exists t.
           (exists f. f IN p INSERT s /\ t = predicates_form f) /\ x IN t) <=>
      (exists t.
           (exists f.
                f IN Not (uclose p) INSERT s /\ t = predicates_form f) /\
           x IN t) [sufficient2] by (REWRITE_TAC [IN_INSERT] THEN MESON_TAC [PREDICATES_FORM_NOT_UCLOSE]);
  forall x.
      x IN predicates (p INSERT s) <=>
      x IN predicates (Not (uclose p) INSERT s) [sufficient] by REWRITE_TAC [predicates; IN_UNIONS; IN_ELIM_THM], sufficient2;
qed by ONCE_REWRITE_TAC [EXTENSION], sufficient;
|miz}));;

let LANGUAGE_INSERT_NOT_UCLOSE = Miz3_inline.prove
 (`language(p INSERT s) = language (Not(uclose p) INSERT s)`,
  ("@binding:Logic/birkhoff.ml:721:4:LANGUAGE_INSERT_NOT_UCLOSE:0", {miz|parameter p be form;
parameter s be form->bool;
language (p INSERT s) = language (Not (uclose p) INSERT s) by REWRITE_TAC
  [language;
  GSYM FUNCTIONS_INSERT_NOT_UCLOSE;
  GSYM PREDICATES_INSERT_NOT_UCLOSE];
|miz}));;

let lemma1 = Miz3_inline.prove
 (`(!m. p m /\ q m /\ r m /\ s m ==> t m) <=>
  ~(?m. p m /\ q m /\ r m /\ s m /\ ~(t m))`,
  ("@binding:Logic/birkhoff.ml:726:4:lemma1:0", {miz|parameter p q r s t be ?247264->bool;
(forall m. p m /\ q m /\ r m /\ s m ==> t m) <=>
~(exists m. p m /\ q m /\ r m /\ s m /\ ~t m) by MESON_TAC [];
|miz}));;

let lemma2 = Miz3_inline.prove
 (`(x INSERT s) UNION t = x INSERT (s UNION t)`,
  ("@binding:Logic/birkhoff.ml:731:4:lemma2:0", {miz|parameter x be ?247280;
parameter s t be ?247280->bool;
x INSERT s UNION t = x INSERT (s UNION t) by SET_TAC [];
|miz}));;

let EQCLAUSES_DEFINITE = Miz3_inline.prove
 (`!L cl. cl IN Eqclauses L ==> definite cl`,
  ("@binding:Logic/birkhoff.ml:735:4:EQCLAUSES_DEFINITE:0", {miz|forall L cl. cl IN Eqclauses L ==> definite cl
proof
  let L be (num#num->bool)#(num#num->bool);
  let cl be form->bool;
  definite {V 0 === V 0} [first]
  proof
    {p | p = V 0 === V 0 /\ positive p} = {V 0 === V 0} [first2] by (REWRITE_TAC
      [EXTENSION; IN_ELIM_THM; IN_SING; positive; negative; Equal_DEF; Not_DEF] THEN MESON_TAC [form_DISTINCT]);
    clause {V 0 === V 0} /\ CARD {V 0 === V 0} = 1 [second]
    proof
      forall p. p = V 0 === V 0 ==> literal p [sufficient6] by (SIMP_TAC [Equal_DEF] THEN MESON_TAC [LITERAL]);
      (forall p. p IN {V 0 === V 0} ==> literal p) /\
      (if V 0 === V 0 IN {} then 0 else SUC 0) = 1 [sufficient5] by REWRITE_TAC [NOT_IN_EMPTY; ARITH; IN_SING], sufficient6;
    qed by SIMP_TAC [clause; FINITE_INSERT; CARD_CLAUSES; FINITE_EMPTY], sufficient5;
    clause {V 0 === V 0} /\ CARD {p | p = V 0 === V 0 /\ positive p} = 1 [sufficient4] by SUBGOAL_THEN
      (parse_term "{p | (p = V 0 === V 0) /\\ positive p} = {(V 0 === V 0)}")
      SUBST1_TAC, first2, second;
  qed by REWRITE_TAC [definite; IN_SING], sufficient4;
  cl = {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} \/
  (exists p1 p2. p1,p2 IN FST L /\ cl = Eqclause_Func (p1,p2)) \/
  (exists p1 p2. p1,p2 IN SND L /\ cl = Eqclause_Pred (p1,p2))
  ==> definite cl [second2]
  proof
    definite {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} [first3]
    proof
      {p | p IN {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
           positive p} =
      {V 0 === V 2} [first4]
      proof
        forall x.
            (x = Not (V 0 === V 1) \/ x = Not (V 2 === V 1) \/ x = V 0 === V 2) /\
            positive x <=>
            x = V 0 === V 2 [sufficient8] by (REWRITE_TAC [Equal_DEF; positive; negative] THEN MESON_TAC [Not_DEF; form_DISTINCT]);
      qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY], sufficient8;
      clause {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
      CARD {V 0 === V 2} = 1 [second3]
      proof
        forall p.
            p = Not (V 0 === V 1) \/ p = Not (V 2 === V 1) \/ p = V 0 === V 2
            ==> literal p [sufficient10] by (SIMP_TAC [Equal_DEF] THEN MESON_TAC [LITERAL]);
        (forall p.
             p IN {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}
             ==> literal p) /\
        (if V 0 === V 2 IN {} then 0 else SUC 0) = 1 [sufficient9] by REWRITE_TAC [NOT_IN_EMPTY; ARITH; IN_INSERT], sufficient10;
      qed by SIMP_TAC [clause; FINITE_INSERT; CARD_CLAUSES; FINITE_EMPTY], sufficient9;
      clause {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
      CARD
      {p | p IN {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
           positive p} =
      1 [sufficient7] by SUBGOAL_THEN
        (parse_term
           "{p | p IN {(Not (V 0 === V 1)), (Not (V 2 === V 1)), (V 0 === V 2)} /\\\n           positive p} = {(V 0 === V 2)}")
        SUBST1_TAC, first4, second3;
    qed by REWRITE_TAC [definite; IN_SING], sufficient7;
    (exists p1 p2. p1,p2 IN FST L /\ cl = Eqclause_Func (p1,p2)) \/
    (exists p1 p2. p1,p2 IN SND L /\ cl = Eqclause_Pred (p1,p2))
    ==> definite cl [second4]
    proof
      (exists p1 p2. p1,p2 IN FST L /\ cl = Eqclause_Func (p1,p2))
      ==> definite cl [first5]
      proof
        now [sufficient12]
          let f n be num;
          thus f,n IN FST L /\ cl = Eqclause_Func (f,n) ==> definite cl
          proof
            assume f,n IN FST L /\ cl = Eqclause_Func (f,n) [hyp];
            {p | p IN
                 (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) INSERT
                 set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                 positive p} =
            {Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))} [first6]
            proof
              forall x.
                  (x = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)) \/
                   x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
                  positive x <=>
                  x = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)) \/
                  x IN {} [sufficient14]
              proof
                let x be form;
                (x = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))
                 ==> positive x) /\
                (x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))
                 ==> ~positive x) [sufficient16]
                proof
                  thus x = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))
                  ==> positive x
                  proof
                    positive (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) [sufficient21] by REWRITE_TAC [positive; negative; Equal_DEF; Not_DEF; form_DISTINCT];
                    x = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))
                    ==> positive
                        (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) [sufficient20] by DISCH_THEN (K ALL_TAC), hyp, sufficient21;
                  qed by SIMP_TAC [], hyp, sufficient20;
                  thus x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))
                  ==> ~positive x
                  proof
                    now [sufficient18]
                      let p1 p2 be term;
                      assume MEM (p1,p2) (Varpairs n) [hyp2];
                      assume x = Not (p1 === p2) [hyp3];
                      thus ~positive x
                      proof
                        ~positive (Not (p1 === p2)) [sufficient19] by (REWRITE_TAC [positive; negative] THEN MESON_TAC []), hyp, hyp2, hyp3;
                      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient19;
                    end;
                    (exists p1 p2. MEM (p1,p2) (Varpairs n) /\ x = Not (p1 === p2))
                    ==> ~positive x [sufficient17] by STRIP_TAC, hyp, sufficient18;
                  qed by REWRITE_TAC [IN_SET_OF_LIST; MEM_MAP; EXISTS_PAIR_THM], sufficient17;
                end;
                (x = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)) \/
                 x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
                positive x <=>
                x = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)) [sufficient15] by MATCH_MP_TAC
                  (TAUT (parse_term "(a ==> c) /\\ (b ==> ~c) ==> ((a \\/ b) /\\ c <=> a)")), sufficient16;
              qed by REWRITE_TAC [NOT_IN_EMPTY], sufficient15;
            qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT], sufficient14;
            clause
            ((Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) INSERT
             set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
            CARD {Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))} = 1 [second5]
            proof
              now [first7]
                let p be form;
                assume p = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)) [hyp4];
                thus literal p
                proof
                  literal (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) [sufficient24] by ASM_REWRITE_TAC [LITERAL; Equal_DEF];
                qed by ASM_REWRITE_TAC [], hyp, hyp4, sufficient24;
              end;
              now [second6]
                let p1 p2 be term;
                let p be form;
                assume MEM (p1,p2) (Varpairs n) [hyp5];
                assume p = Not (p1 === p2) [hyp6];
                thus literal p
                proof
                  literal (Not (p1 === p2)) [sufficient25] by ASM_REWRITE_TAC [LITERAL; Equal_DEF];
                qed by ASM_REWRITE_TAC [], hyp, hyp5, hyp6, sufficient25;
              end;
              forall p.
                  p = Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)) \/
                  (exists p1 p2. MEM (p1,p2) (Varpairs n) /\ p = Not (p1 === p2))
                  ==> literal p [sufficient23] by REPEAT STRIP_TAC, hyp, first7, second6;
              forall p.
                  p IN
                  (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) INSERT
                  set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))
                  ==> literal p [sufficient22] by REWRITE_TAC [IN_INSERT; IN_SET_OF_LIST; MEM_MAP; EXISTS_PAIR_THM], sufficient23;
            qed by SIMP_TAC
              [clause;
              CARD_CLAUSES;
              FINITE_INSERT;
              FINITE_EMPTY;
              NOT_IN_EMPTY;
              ARITH;
              FINITE_SET_OF_LIST], hyp, sufficient22;
            clause
            ((Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) INSERT
             set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
            CARD
            {p | p IN
                 (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) INSERT
                 set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                 positive p} =
            1 [sufficient13] by SUBGOAL_THEN
              (parse_term
                 "{p | p IN\n       (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n))) INSERT\n       set_of_list (MAP (\\(s,t). Not (s === t)) (Varpairs n)) /\\\n       positive p} =\n      {(Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))}")
              SUBST1_TAC, hyp, first6, second5;
          qed by ASM_REWRITE_TAC [Eqclause_Pred; Eqclause_Func; definite; set_of_list], hyp, sufficient13;
        end;
        forall p1 p2.
            p1,p2 IN FST L /\ cl = Eqclause_Func (p1,p2) ==> definite cl [sufficient11] by MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "n:num"], sufficient12;
      qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient11;
      (exists p1 p2. p1,p2 IN SND L /\ cl = Eqclause_Pred (p1,p2))
      ==> definite cl [second7]
      proof
        now [sufficient27]
          let f n be num;
          thus f,n IN SND L /\ cl = Eqclause_Pred (f,n) ==> definite cl
          proof
            assume f,n IN SND L /\ cl = Eqclause_Pred (f,n) [hyp7];
            {p | p IN
                 Atom f (MAP SND (Varpairs n)) INSERT
                 Not (Atom f (MAP FST (Varpairs n))) INSERT
                 set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                 positive p} =
            {Atom f (MAP SND (Varpairs n))} [first8]
            proof
              forall x.
                  (x = Atom f (MAP SND (Varpairs n)) \/
                   x = Not (Atom f (MAP FST (Varpairs n))) \/
                   x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
                  positive x <=>
                  x = Atom f (MAP SND (Varpairs n)) \/ x IN {} [sufficient29]
              proof
                let x be form;
                (x = Atom f (MAP SND (Varpairs n)) ==> positive x) /\
                (x = Not (Atom f (MAP FST (Varpairs n))) ==> ~positive x) /\
                (x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))
                 ==> ~positive x) [sufficient31]
                proof
                  thus x = Atom f (MAP SND (Varpairs n)) ==> positive x
                  proof
                    positive (Atom f (MAP SND (Varpairs n))) [sufficient37] by REWRITE_TAC [positive; negative; Equal_DEF; Not_DEF; form_DISTINCT];
                    x = Atom f (MAP SND (Varpairs n))
                    ==> positive (Atom f (MAP SND (Varpairs n))) [sufficient36] by DISCH_THEN (K ALL_TAC), hyp7, sufficient37;
                  qed by SIMP_TAC [], hyp7, sufficient36;
                  thus (x = Not (Atom f (MAP FST (Varpairs n))) ==> ~positive x) /\
                  (x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))
                   ==> ~positive x)
                  proof
                    (x = Not (Atom f (MAP FST (Varpairs n)))
                     ==> ~positive (Not (Atom f (MAP FST (Varpairs n))))) /\
                    (x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))
                     ==> ~positive x) [sufficient32]
                    proof
                      thus x = Not (Atom f (MAP FST (Varpairs n)))
                      ==> ~positive (Not (Atom f (MAP FST (Varpairs n)))) by MESON_TAC [positive; negative], hyp7;
                      thus x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))
                      ==> ~positive x
                      proof
                        now [sufficient34]
                          let p1 p2 be term;
                          assume MEM (p1,p2) (Varpairs n) [hyp8];
                          assume x = Not (p1 === p2) [hyp9];
                          thus ~positive x
                          proof
                            ~positive (Not (p1 === p2)) [sufficient35] by (REWRITE_TAC [positive; negative] THEN MESON_TAC []), hyp7, hyp8, hyp9;
                          qed by ASM_REWRITE_TAC [], hyp7, hyp8, hyp9, sufficient35;
                        end;
                        (exists p1 p2. MEM (p1,p2) (Varpairs n) /\ x = Not (p1 === p2))
                        ==> ~positive x [sufficient33] by STRIP_TAC, hyp7, sufficient34;
                      qed by REWRITE_TAC [IN_SET_OF_LIST; MEM_MAP; EXISTS_PAIR_THM], sufficient33;
                    end;
                  qed by SIMP_TAC [], hyp7, sufficient32;
                end;
                (x = Atom f (MAP SND (Varpairs n)) \/
                 x = Not (Atom f (MAP FST (Varpairs n))) \/
                 x IN set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
                positive x <=>
                x = Atom f (MAP SND (Varpairs n)) [sufficient30] by MATCH_MP_TAC
                  (TAUT
                     (parse_term
                        "(a ==> c) /\\ (b ==> ~c) /\\ (d ==> ~c)\n      ==> ((a \\/ b \\/ d) /\\ c <=> a)")), sufficient31;
              qed by REWRITE_TAC [NOT_IN_EMPTY], sufficient30;
            qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT], sufficient29;
            clause
            (Atom f (MAP SND (Varpairs n)) INSERT
             Not (Atom f (MAP FST (Varpairs n))) INSERT
             set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
            CARD {Atom f (MAP SND (Varpairs n))} = 1 [second8]
            proof
              now [branch]
                let p be form;
                assume p = Atom f (MAP SND (Varpairs n)) [hyp10];
                thus literal p
                proof
                  literal (Atom f (MAP SND (Varpairs n))) [sufficient40] by ASM_REWRITE_TAC [LITERAL; Equal_DEF];
                qed by ASM_REWRITE_TAC [], hyp7, hyp10, sufficient40;
              end;
              now [branch2]
                let p be form;
                assume p = Not (Atom f (MAP FST (Varpairs n))) [hyp11];
                thus literal p
                proof
                  literal (Not (Atom f (MAP FST (Varpairs n)))) [sufficient41] by ASM_REWRITE_TAC [LITERAL; Equal_DEF];
                qed by ASM_REWRITE_TAC [], hyp7, hyp11, sufficient41;
              end;
              now [branch3]
                let p1 p2 be term;
                let p be form;
                assume MEM (p1,p2) (Varpairs n) [hyp12];
                assume p = Not (p1 === p2) [hyp13];
                thus literal p
                proof
                  literal (Not (p1 === p2)) [sufficient42] by ASM_REWRITE_TAC [LITERAL; Equal_DEF];
                qed by ASM_REWRITE_TAC [], hyp7, hyp12, hyp13, sufficient42;
              end;
              forall p.
                  p = Atom f (MAP SND (Varpairs n)) \/
                  p = Not (Atom f (MAP FST (Varpairs n))) \/
                  (exists p1 p2. MEM (p1,p2) (Varpairs n) /\ p = Not (p1 === p2))
                  ==> literal p [sufficient39] by REPEAT STRIP_TAC, hyp7, branch, branch2, branch3;
              forall p.
                  p IN
                  Atom f (MAP SND (Varpairs n)) INSERT
                  Not (Atom f (MAP FST (Varpairs n))) INSERT
                  set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))
                  ==> literal p [sufficient38] by REWRITE_TAC [IN_INSERT; IN_SET_OF_LIST; MEM_MAP; EXISTS_PAIR_THM], sufficient39;
            qed by SIMP_TAC
              [clause;
              CARD_CLAUSES;
              FINITE_INSERT;
              FINITE_EMPTY;
              NOT_IN_EMPTY;
              ARITH;
              FINITE_SET_OF_LIST], hyp7, sufficient38;
            clause
            (Atom f (MAP SND (Varpairs n)) INSERT
             Not (Atom f (MAP FST (Varpairs n))) INSERT
             set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
            CARD
            {p | p IN
                 Atom f (MAP SND (Varpairs n)) INSERT
                 Not (Atom f (MAP FST (Varpairs n))) INSERT
                 set_of_list (MAP (\(s,t). Not (s === t)) (Varpairs n)) /\
                 positive p} =
            1 [sufficient28] by SUBGOAL_THEN
              (parse_term
                 "{p | p IN\n     Atom f (MAP SND (Varpairs n)) INSERT\n       Not (Atom f (MAP FST (Varpairs n))) INSERT\n       set_of_list (MAP (\\(s,t). Not (s === t)) (Varpairs n)) /\\\n       positive p} =\n    {(Atom f (MAP SND (Varpairs n)))}")
              SUBST1_TAC, hyp7, first8, second8;
          qed by ASM_REWRITE_TAC [Eqclause_Pred; Eqclause_Func; definite; set_of_list], hyp7, sufficient28;
        end;
        forall p1 p2.
            p1,p2 IN SND L /\ cl = Eqclause_Pred (p1,p2) ==> definite cl [sufficient26] by MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "n:num"], sufficient27;
      qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient26;
    qed by DISCH_THEN (DISJ_CASES_THEN MP_TAC), first5, second7;
  qed by DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC), first3, second4;
  cl = {V 0 === V 0} \/
  cl = {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} \/
  (exists p1 p2. p1,p2 IN FST L /\ cl = Eqclause_Func (p1,p2)) \/
  (exists p1 p2. p1,p2 IN SND L /\ cl = Eqclause_Pred (p1,p2))
  ==> definite cl [sufficient3] by DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC MP_TAC), first, second2;
  cl = {V 0 === V 0} \/
  cl = {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} \/
  (exists fa. fa IN FST L /\ cl = Eqclause_Func fa) \/
  (exists pa. pa IN SND L /\ cl = Eqclause_Pred pa)
  ==> definite cl [sufficient2] by ONCE_REWRITE_TAC [EXISTS_PAIR_THM], sufficient3;
  cl IN
  {V 0 === V 0} INSERT
  {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} INSERT
  ({Eqclause_Func fa | fa IN FST L} UNION
   {Eqclause_Pred pa | pa IN SND L})
  ==> definite cl [sufficient] by REWRITE_TAC [IN_INSERT; IN_UNION; IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [Eqclauses_DEF], sufficient;
|miz}));;

let EQLOGIC_COMPLETE = Miz3_inline.prove
 (`!E s t. (!e. e IN E ==> ?s t. e = (s === t)) /\
           (!M. interpretation (language((s === t) INSERT E)) M /\
                ~(Dom M :term->bool = {}) /\
                normal (functions ((s === t) INSERT E)) M /\
                M satisfies E
                ==> M satisfies {(s === t)})
           ==> E |- s === t`,
  ("@binding:Logic/birkhoff.ml:823:4:EQLOGIC_COMPLETE:0", {miz|!E s t.
    (!e. e IN E ==> (?s t. e = s === t)) /\
    (!M.
         interpretation (language ((s === t) INSERT E)) M /\
         ~(Dom M = ({} :term->bool)) /\
         normal (functions ((s === t) INSERT E)) M /\
         M satisfies E
         ==> M satisfies {s === t})
    ==> E |- s === t [1]
proof
  let E be form->bool;
  let s t be term;
  (!e. e IN E ==> (?s t. e = s === t))
  ==> (!M.
           interpretation (language ((s === t) INSERT E)) M /\
           ~(Dom M = ({} :term->bool)) /\
           normal (functions ((s === t) INSERT E)) M /\
           M satisfies E
           ==> M satisfies {s === t})
  ==> E |- s === t [2]
  proof
    assume !e. e IN E ==> (?s t. e = s === t) [3];
    (!M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language ((s === t) INSERT E))
    M /\
    ~(Dom M = {}) /\
    M satisfies E /\
    M satisfies Eqaxioms (language ((s === t) INSERT E))
    ==> M satisfies {s === t})
    ==> E |- s === t [4]
    proof
      assume !M.
                 (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                 (language ((s === t) INSERT E))
                 M /\
                 ~(Dom M = {}) /\
                 M satisfies E /\
                 M satisfies Eqaxioms (language ((s === t) INSERT E))
                 ==> M satisfies {s === t} [5];
      atom (s === t) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [Equal_DEF; atom]),3,5;
      !c. c IN {{e} | e IN E} ==> FINITE c [7]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM; FINITE_RULES]),3,5;
      functions (IMAGE interp {{e} | e IN E}) =
      UNIONS {functions p | p IN {{e} | e IN E}} [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FUNCTIONS_IMAGE_INTERP),3,5,7;
      !x.
          (?t.
               (?p.
                    (?e. e IN E /\ p = {e}) /\
                    t = UNIONS {functions_form f | f IN p}) /\
               x IN t) =
          (?t. (?f. f IN E /\ t = functions_form f) /\ x IN t) [9]
      proof
        let x be num#num;
        (?e.
             e IN E /\
             (?t. (?f. f = e /\ t = functions_form f) /\ x IN t)) =
        (?t f. t = functions_form f /\ f IN E /\ x IN t) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),3,5;
        (?e. e IN E /\ x IN UNIONS {functions_form f | f IN {e}}) =
        (?t f. t = functions_form f /\ f IN E /\ x IN t) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_UNIONS; IN_SING; IN_ELIM_THM]),3,5,10;
        (?e p.
             p = {e} /\
             e IN E /\
             x IN UNIONS {functions_form f | f IN p}) =
        (?t f. t = functions_form f /\ f IN E /\ x IN t) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),3,5,11;
        (?e p.
             (e IN E /\ p = {e}) /\
             x IN UNIONS {functions_form f | f IN p}) =
        (?t f. t = functions_form f /\ f IN E /\ x IN t) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ c <=> b /\\ a /\\ c")]),3,5,12;
        (?p e.
             (e IN E /\ p = {e}) /\
             x IN UNIONS {functions_form f | f IN p}) =
        (?t f. t = functions_form f /\ f IN E /\ x IN t) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM]),3,5,13;
        (?p.
             (?e. e IN E /\ p = {e}) /\
             x IN UNIONS {functions_form f | f IN p}) =
        (?t f. t = functions_form f /\ f IN E /\ x IN t) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [LEFT_AND_EXISTS_THM]),3,5,14;
        (?p t.
             t = UNIONS {functions_form f | f IN p} /\
             (?e. e IN E /\ p = {e}) /\
             x IN t) =
        (?t f. t = functions_form f /\ f IN E /\ x IN t) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),3,5,15;
        (?p t.
             ((?e. e IN E /\ p = {e}) /\
              t = UNIONS {functions_form f | f IN p}) /\
             x IN t) =
        (?t f. (f IN E /\ t = functions_form f) /\ x IN t) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ c <=> b /\\ a /\\ c")]),3,5,16;
        (?t p.
             ((?e. e IN E /\ p = {e}) /\
              t = UNIONS {functions_form f | f IN p}) /\
             x IN t) =
        (?t f. (f IN E /\ t = functions_form f) /\ x IN t) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM]),3,5,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [LEFT_AND_EXISTS_THM]),3,5,18;
      !x.
          (x IN UNIONS {functions p | p IN {{e} | e IN E}}) =
          (x IN UNIONS {functions_form f | f IN E}) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_UNIONS; functions; IN_ELIM_THM]),3,5,9;
      UNIONS {functions p | p IN {{e} | e IN E}} =
      UNIONS {functions_form f | f IN E} [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),3,5,19;
      UNIONS {functions p | p IN {{e} | e IN E}} = functions E [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [functions]),3,5,20;
      functions (IMAGE interp {{e} | e IN E}) =
      UNIONS {functions p | p IN {{e} | e IN E}} /\
      UNIONS {functions p | p IN {{e} | e IN E}} = functions E [22]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,5,8,21;
      ?y.
          functions (IMAGE interp {{e} | e IN E}) = y /\
          y = functions E [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "UNIONS {functions p | p IN {{e} | e IN E}}")),3,5,22;
      functions (IMAGE interp {{e} | e IN E}) = functions E [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),3,5,23;
      functions (IMAGE interp {{e} | e IN E}) = functions E
      ==> (!v.
               (!x.
                    v x IN
                    terms
                    (functions
                    (IMAGE interp
                    ({{e} | e IN E} UNION
                     Eqclauses (language ((s === t) INSERT E))))))
               ==> holds
                   (iminmodel
                   (IMAGE interp
                   ({{e} | e IN E} UNION
                    Eqclauses (language ((s === t) INSERT E)))))
                   v
                   (s === t)) /\
          (!cl.
               cl IN
               {{e} | e IN E} UNION
               Eqclauses (language ((s === t) INSERT E))
               ==> definite cl) [25]
      proof
        assume functions (IMAGE interp {{e} | e IN E}) = functions E [26];
        functions (IMAGE interp {{e} | e IN E}) UNION
        functions_form (s === t) UNION
        functions E =
        functions_form (s === t) UNION functions E [27]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [FUNCTIONS_INSERT; UNION_ACI]),3,5,26;
        functions (IMAGE interp {{e} | e IN E}) UNION
        functions ((s === t) INSERT E) =
        functions ((s === t) INSERT E) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUNCTIONS_INSERT]),3,5,26,27;
        functions
        (IMAGE interp
        ({{e} | e IN E} UNION
         Eqclauses (language ((s === t) INSERT E)))) =
        functions ((s === t) INSERT E) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IMAGE_UNION; FUNCTIONS_UNION; FUNCTIONS_EQCLAUSES]),3,5,26,28;
        functions
        (IMAGE interp
        ({{e} | e IN E} UNION
         Eqclauses (language ((s === t) INSERT E)))) =
        functions ((s === t) INSERT E)
        ==> (!v.
                 (!x.
                      v x IN
                      terms
                      (functions
                      (IMAGE interp
                      ({{e} | e IN E} UNION
                       Eqclauses (language ((s === t) INSERT E))))))
                 ==> holds
                     (iminmodel
                     (IMAGE interp
                     ({{e} | e IN E} UNION
                      Eqclauses (language ((s === t) INSERT E)))))
                     v
                     (s === t)) /\
            (!cl.
                 cl IN
                 {{e} | e IN E} UNION
                 Eqclauses (language ((s === t) INSERT E))
                 ==> definite cl) [30]
        proof
          assume functions
                 (IMAGE interp
                 ({{e} | e IN E} UNION
                  Eqclauses (language ((s === t) INSERT E)))) =
                 functions ((s === t) INSERT E) [31];
          !v.
              (!x. v x IN terms (functions ((s === t) INSERT E)))
              ==> holds
                  (iminmodel
                  (IMAGE interp
                  ({{e} | e IN E} UNION
                   Eqclauses (language ((s === t) INSERT E)))))
                  v
                  (s === t) [32]
          proof
            let v be num->term;
            (!x. v x IN terms (functions ((s === t) INSERT E)))
            ==> holds
                (iminmodel
                (IMAGE interp
                ({{e} | e IN E} UNION
                 Eqclauses (language ((s === t) INSERT E)))))
                v
                (s === t) [33]
            proof
              assume !x. v x IN terms (functions ((s === t) INSERT E)) [34];
              !C.
                  (interpretation (language ((s === t) INSERT E)) C /\
                   ~(Dom C = {}) /\
                   C satisfies E /\
                   C satisfies Eqaxioms (language ((s === t) INSERT E))
                   ==> C satisfies {s === t})
                  ==> Dom C =
                      terms
                      (functions
                      (IMAGE interp
                      ({{e} | e IN E} UNION
                       Eqclauses (language ((s === t) INSERT E))))) /\
                      Fun C = Fn /\
                      (!v q.
                           q IN
                           IMAGE interp
                           ({{e} | e IN E} UNION
                            Eqclauses (language ((s === t) INSERT E))) /\
                           valuation C v
                           ==> holds C v q)
                  ==> holds C v (s === t) [35]
              proof
                let C be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                !f l.
                    f,LENGTH l IN functions ((s === t) INSERT E) /\
                    ALL
                    (\x. x IN terms (functions ((s === t) INSERT E)))
                    l
                    ==> Fn f l IN
                        terms (functions ((s === t) INSERT E)) [36]
                proof
                  let f be num;
                  let l be (term)list;
                  f,LENGTH l IN functions ((s === t) INSERT E)
                  ==> ALL
                      (\x. x IN terms (functions ((s === t) INSERT E)))
                      l
                  ==> Fn f l IN terms (functions ((s === t) INSERT E)) [37]
                  proof
                    assume f,LENGTH l IN functions ((s === t) INSERT E) [38];
                    ALL (terms (functions ((s === t) INSERT E))) l
                    ==> terms (functions ((s === t) INSERT E)) (Fn f l) [39]
                    proof
                      assume ALL
                             (terms (functions ((s === t) INSERT E)))
                             l [40];
                      f,LENGTH l IN functions ((s === t) INSERT E) /\
                      ALL (terms (functions ((s === t) INSERT E))) l [41]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,26,31,34,38,40;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL terms_RULES))),3,26,31,34,38,40,41;
                    ALL (\x. terms (functions ((s === t) INSERT E)) x)
                    l
                    ==> terms (functions ((s === t) INSERT E)) (Fn f l) [42]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),3,26,31,34,38,39;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),3,26,31,34,38,42;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,26,31,34,37;
                Dom C = terms (functions ((s === t) INSERT E)) /\
                Fun C = Fn
                ==> (!f l.
                         f,LENGTH l IN functions ((s === t) INSERT E) /\
                         ALL
                         (\x.
                              x IN
                              terms (functions ((s === t) INSERT E)))
                         l
                         ==> Fn f l IN
                             terms (functions ((s === t) INSERT E))) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),3,26,31,34,36;
                Dom C = terms (functions ((s === t) INSERT E)) /\
                Fun C = Fn
                ==> interpretation (language ((s === t) INSERT E)) C [44]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [interpretation; language; Dom_DEF]),3,26,31,34,43;
                V 0 IN terms (functions ((s === t) INSERT E)) [45]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [IN; terms_RULES]),3,26,31,34;
                ?x. x IN terms (functions ((s === t) INSERT E)) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "V 0")),3,26,31,34,45;
                ~(terms (functions ((s === t) INSERT E)) = {}) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; NOT_FORALL_THM]),3,26,31,34,46;
                Dom C = terms (functions ((s === t) INSERT E))
                ==> ~(Dom C = {}) [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),3,26,31,34,47;
                Dom C = terms (functions ((s === t) INSERT E))
                ==> ~(Dom C = {})
                ==> (!v q.
                         q IN
                         IMAGE interp
                         ({{e} | e IN E} UNION
                          Eqclauses (language ((s === t) INSERT E))) /\
                         valuation C v
                         ==> holds C v q)
                ==> C satisfies E /\
                    C satisfies
                    Eqaxioms (language ((s === t) INSERT E)) [49]
                proof
                  assume Dom C = terms (functions ((s === t) INSERT E)) [50];
                  ~(Dom C = {})
                  ==> (!v q.
                           q IN
                           IMAGE interp {{e} | e IN E} UNION
                           IMAGE interp
                           (Eqclauses (language ((s === t) INSERT E))) /\
                           valuation C v
                           ==> holds C v q)
                  ==> C satisfies E /\
                      C satisfies
                      IMAGE interp
                      (Eqclauses (language ((s === t) INSERT E))) [51]
                  proof
                    assume ~(Dom C = {}) [52];
                    (!v q x e.
                         (q = interp x /\ e IN E /\ x = {e}) /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v e)
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) [53]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),3,26,31,34,50,52;
                    (!v q x e.
                         (q = interp x /\ e IN E /\ x = {e}) /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> (?p. p IN {e} /\ holds C v p))
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SING; UNWIND_THM2]),3,26,31,34,50,52,53;
                    (!v q x e.
                         (q = interp x /\ e IN E /\ x = {e}) /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v (interp {e}))
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [HOLDS_INTERP; FINITE_RULES]),3,26,31,34,50,52,54;
                    (!v q.
                         (?x. q = interp x /\ (?e. e IN E /\ x = {e})) /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v q)
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM]),3,26,31,34,50,52,55;
                    (!v q.
                         q IN IMAGE interp {{e} | e IN E} /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v q)
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM; IN_SING]),3,26,31,34,50,52,56;
                    (!v q.
                         q IN IMAGE interp {{e} | e IN E} /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v q) /\
                    (!v q.
                         q IN
                         IMAGE interp
                         (Eqclauses (language ((s === t) INSERT E))) /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v q)
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT1)),3,26,31,34,50,52,57;
                    (!v q.
                         q IN IMAGE interp {{e} | e IN E} /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v q) /\
                    (!v q.
                         q IN
                         IMAGE interp
                         (Eqclauses (language ((s === t) INSERT E))) /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v q)
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) /\
                        (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN
                             IMAGE interp
                             (Eqclauses
                             (language ((s === t) INSERT E)))
                             ==> holds C v p) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),3,26,31,34,50,52,58;
                    (!v q.
                         (q IN IMAGE interp {{e} | e IN E} /\
                          (!x.
                               v x IN
                               terms (functions ((s === t) INSERT E)))
                          ==> holds C v q) /\
                         (q IN
                          IMAGE interp
                          (Eqclauses (language ((s === t) INSERT E))) /\
                          (!x.
                               v x IN
                               terms (functions ((s === t) INSERT E)))
                          ==> holds C v q))
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) /\
                        (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN
                             IMAGE interp
                             (Eqclauses
                             (language ((s === t) INSERT E)))
                             ==> holds C v p) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),3,26,31,34,50,52,59;
                    (!v q.
                         q IN IMAGE interp {{e} | e IN E} /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E))) \/
                         q IN
                         IMAGE interp
                         (Eqclauses (language ((s === t) INSERT E))) /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v q)
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) /\
                        (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN
                             IMAGE interp
                             (Eqclauses
                             (language ((s === t) INSERT E)))
                             ==> holds C v p) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),3,26,31,34,50,52,60;
                    (!v q.
                         q IN
                         IMAGE interp {{e} | e IN E} UNION
                         IMAGE interp
                         (Eqclauses (language ((s === t) INSERT E))) /\
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E)))
                         ==> holds C v q)
                    ==> (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN E
                             ==> holds C v p) /\
                        (!v p.
                             (!x.
                                  v x IN
                                  terms
                                  (functions ((s === t) INSERT E))) /\
                             p IN
                             IMAGE interp
                             (Eqclauses
                             (language ((s === t) INSERT E)))
                             ==> holds C v p) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [IN_UNION; TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c")]),3,26,31,34,50,52,61;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [satisfies; valuation]),3,26,31,34,50,52,62;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [IMAGE_UNION; GSYM EQCLAUSES_EQAXIOMS]),3,26,31,34,50,51;
                Dom C = terms (functions ((s === t) INSERT E))
                ==> (!v p.
                         (!x.
                              v x IN
                              terms (functions ((s === t) INSERT E))) /\
                         p = s === t
                         ==> holds C v (s === t))
                ==> holds C v (s === t) [63]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,26,31,34;
                Dom C = terms (functions ((s === t) INSERT E))
                ==> C satisfies {s === t}
                ==> holds C v (s === t) [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [satisfies; valuation; IN_SING]),3,26,31,34,63;
                (Dom C = terms (functions ((s === t) INSERT E))
                 ==> ~(Dom C = {})
                 ==> (!v q.
                          q IN
                          IMAGE interp
                          ({{e} | e IN E} UNION
                           Eqclauses (language ((s === t) INSERT E))) /\
                          valuation C v
                          ==> holds C v q)
                 ==> C satisfies E /\
                     C satisfies
                     Eqaxioms (language ((s === t) INSERT E))) /\
                (Dom C = terms (functions ((s === t) INSERT E))
                 ==> C satisfies {s === t}
                 ==> holds C v (s === t)) [65]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,26,31,34,49,64;
                (Dom C = terms (functions ((s === t) INSERT E))
                 ==> ~(Dom C = {})) /\
                (Dom C = terms (functions ((s === t) INSERT E))
                 ==> ~(Dom C = {})
                 ==> (!v q.
                          q IN
                          IMAGE interp
                          ({{e} | e IN E} UNION
                           Eqclauses (language ((s === t) INSERT E))) /\
                          valuation C v
                          ==> holds C v q)
                 ==> C satisfies E /\
                     C satisfies
                     Eqaxioms (language ((s === t) INSERT E))) /\
                (Dom C = terms (functions ((s === t) INSERT E))
                 ==> C satisfies {s === t}
                 ==> holds C v (s === t)) [66]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,26,31,34,48,65;
                (Dom C = terms (functions ((s === t) INSERT E)) /\
                 Fun C = Fn
                 ==> interpretation (language ((s === t) INSERT E)) C) /\
                (Dom C = terms (functions ((s === t) INSERT E))
                 ==> ~(Dom C = {})) /\
                (Dom C = terms (functions ((s === t) INSERT E))
                 ==> ~(Dom C = {})
                 ==> (!v q.
                          q IN
                          IMAGE interp
                          ({{e} | e IN E} UNION
                           Eqclauses (language ((s === t) INSERT E))) /\
                          valuation C v
                          ==> holds C v q)
                 ==> C satisfies E /\
                     C satisfies
                     Eqaxioms (language ((s === t) INSERT E))) /\
                (Dom C = terms (functions ((s === t) INSERT E))
                 ==> C satisfies {s === t}
                 ==> holds C v (s === t)) [67]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,26,31,34,44,66;
                (interpretation (language ((s === t) INSERT E)) C /\
                 ~(Dom C = {}) /\
                 C satisfies E /\
                 C satisfies Eqaxioms (language ((s === t) INSERT E))
                 ==> C satisfies {s === t})
                ==> Dom C = terms (functions ((s === t) INSERT E)) /\
                    Fun C = Fn /\
                    (!v q.
                         q IN
                         IMAGE interp
                         ({{e} | e IN E} UNION
                          Eqclauses (language ((s === t) INSERT E))) /\
                         valuation C v
                         ==> holds C v q)
                ==> holds C v (s === t) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(w /\\ x ==> a1) /\\ (w ==> b1) /\\\n              (w ==> b1 ==> y ==> c1 /\\ d1) /\\ (w ==> e1 ==> z)\n              ==> (a1 /\\ b1 /\\ c1 /\\ d1 ==> e1) ==> w /\\ x /\\ y ==> z"))),3,26,31,34,67;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,26,31,34,68;
              !M.
                  (interpretation (language ((s === t) INSERT E)) M /\
                   ~(Dom M = {}) /\
                   M satisfies E /\
                   M satisfies Eqaxioms (language ((s === t) INSERT E))
                   ==> M satisfies {s === t})
                  ==> Dom M =
                      terms
                      (functions
                      (IMAGE interp
                      ({{e} | e IN E} UNION
                       Eqclauses (language ((s === t) INSERT E))))) /\
                      Fun M = Fn /\
                      (!v q.
                           q IN
                           IMAGE interp
                           ({{e} | e IN E} UNION
                            Eqclauses (language ((s === t) INSERT E))) /\
                           valuation M v
                           ==> holds M v q)
                  ==> holds M v (s === t) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC
  (parse_term
     "C:(term->bool)#\n           ((num->((term)list->term))#(num->((term)list->bool)))")),3,26,31,34,35;
              !C.
                  Dom C =
                  terms
                  (functions
                  (IMAGE interp
                  ({{e} | e IN E} UNION
                   Eqclauses (language ((s === t) INSERT E))))) /\
                  Fun C = Fn /\
                  (!v q.
                       q IN
                       IMAGE interp
                       ({{e} | e IN E} UNION
                        Eqclauses (language ((s === t) INSERT E))) /\
                       valuation C v
                       ==> holds C v q)
                  ==> holds C v (s === t) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> then_ (MP_TAC th) (MATCH_MP_TAC MONO_FORALL))),3,5,26,31,34,69;
              atom (s === t)
              ==> holds
                  (iminmodel
                  (IMAGE interp
                  ({{e} | e IN E} UNION
                   Eqclauses (language ((s === t) INSERT E)))))
                  v
                  (s === t) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [MATCH_MP IMINMODEL_MINIMAL th])),3,5,26,31,34,70;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "atom(s === t)") MP_TAC),3,5,26,31,34,6,71;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),3,5,26,31,33;
          !cl e. e IN E /\ cl = {e} ==> definite {e} [72]
          proof
            let cl be form->bool;
            !e. e IN E /\ cl = {e} ==> definite {e} [73]
            proof
              let e be form;
              !u v. e = u === v ==> definite {e} [74]
              proof
                let u v be term;
                !x. (x = u === v /\ positive x) = x = u === v [75]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [Equal_DEF; positive; negative; Not_DEF; form_DISTINCT]),3,5,26,31;
                {p | p = u === v /\ positive p} = {u === v} [76]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_SING]),3,5,26,31,75;
                CARD {u === v} = 1 [77]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [CARD_CLAUSES; FINITE_RULES; ARITH; NOT_IN_EMPTY]),3,5,26,31;
                CARD {p | p = u === v /\ positive p} = 1 [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{p | (p = u === v) /\\ positive p} = {(u === v)}")
  SUBST1_TAC),3,5,26,31,76,77;
                CARD {p | p = Atom 0 [u; v] /\ positive p} = 1 [79]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM Equal_DEF]),3,5,26,31,78;
                definite {u === v} [80]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [FINITE_RULES; definite; clause; IN_SING; LITERAL; Equal_DEF]),3,5,26,31,79;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),3,5,26,31,80;
              !s t. e = s === t ==> definite {e} [81]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "u:term"; parse_term "v:term"]),3,5,26,31,74;
              (?s t. e = s === t) ==> definite {e} [82]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3,5,26,31,81;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (fun th -> FIRST_ASSUM ((o) MP_TAC (C MATCH_MP (CONJUNCT1 th))))),3,5,26,31,82;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:form")),3,5,26,31,73;
          !cl. cl IN {{e} | e IN E} ==> definite cl [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),3,5,26,31,72;
          !cl.
              (cl IN {{e} | e IN E} ==> definite cl) /\
              (cl IN Eqclauses (language ((s === t) INSERT E))
               ==> definite cl) [84]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EQCLAUSES_DEFINITE]),3,5,26,31,83;
          !cl.
              cl IN
              {{e} | e IN E} UNION
              Eqclauses (language ((s === t) INSERT E))
              ==> definite cl [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [IN_UNION; TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),3,5,26,31,84;
          (!v.
               (!x. v x IN terms (functions ((s === t) INSERT E)))
               ==> holds
                   (iminmodel
                   (IMAGE interp
                   ({{e} | e IN E} UNION
                    Eqclauses (language ((s === t) INSERT E)))))
                   v
                   (s === t)) /\
          (!cl.
               cl IN
               {{e} | e IN E} UNION
               Eqclauses (language ((s === t) INSERT E))
               ==> definite cl) [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,5,26,31,32,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,26,31,86;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "functions(IMAGE interp\n           ({{e} | e IN E} UNION Eqclauses (language ((s === t) INSERT E)))) =\n      functions((s === t) INSERT E)")
  ASSUME_TAC),3,5,26,29,30;
      (!v.
           (!x.
                v x IN
                terms
                (functions
                (IMAGE interp
                ({{e} | e IN E} UNION
                 Eqclauses (language ((s === t) INSERT E))))))
           ==> holds
               (iminmodel
               (IMAGE interp
               ({{e} | e IN E} UNION
                Eqclauses (language ((s === t) INSERT E)))))
               v
               (s === t)) /\
      (!cl.
           cl IN
           {{e} | e IN E} UNION
           Eqclauses (language ((s === t) INSERT E))
           ==> definite cl) [87] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "functions (IMAGE interp {{e} | e IN E}) = functions E")
  ASSUME_TAC),3,5,24,25;
      atom (s === t) /\
      (!v.
           (!x.
                v x IN
                terms
                (functions
                (IMAGE interp
                ({{e} | e IN E} UNION
                 Eqclauses (language ((s === t) INSERT E))))))
           ==> holds
               (iminmodel
               (IMAGE interp
               ({{e} | e IN E} UNION
                Eqclauses (language ((s === t) INSERT E)))))
               v
               (s === t)) /\
      (!cl.
           cl IN
           {{e} | e IN E} UNION
           Eqclauses (language ((s === t) INSERT E))
           ==> definite cl) [88]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,5,6,87;
      ((!cl.
            cl IN
            {{e} | e IN E} UNION
            Eqclauses (language ((s === t) INSERT E))
            ==> definite cl) /\
       atom (s === t)
       ==> (!v.
                (!x.
                     v x IN
                     terms
                     (functions
                     (IMAGE interp
                     ({{e} | e IN E} UNION
                      Eqclauses (language ((s === t) INSERT E))))))
                ==> holds
                    (iminmodel
                    (IMAGE interp
                    ({{e} | e IN E} UNION
                     Eqclauses (language ((s === t) INSERT E)))))
                    v
                    (s === t)) =
           (?n.
                ibackchain
                ({{e} | e IN E} UNION
                 Eqclauses (language ((s === t) INSERT E)))
                n
                (s === t)))
      ==> (?n.
               ibackchain
               ({{e} | e IN E} UNION
                Eqclauses (language ((s === t) INSERT E)))
               n
               (s === t)) [89]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "b /\\ c /\\ a ==> (a /\\ b ==> (c <=> d)) ==> d"))),3,5,88;
      ?n.
          ibackchain
          ({{e} | e IN E} UNION
           Eqclauses (language ((s === t) INSERT E)))
          n
          (s === t) [90] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL
     [parse_term
        "{{e} | e IN E} UNION\n       Eqclauses(language ((s === t) INSERT E))";
     parse_term "s === t"] IBACKCHAIN_MINIMAL)),3,5,89;
      !ns i cl.
          cl IN
          {{e} | e IN E} UNION
          Eqclauses (language ((s === t) INSERT E)) /\
          (!x.
               i x IN
               terms
               (functions
               (IMAGE interp
               ({{e} | e IN E} UNION
                Eqclauses (language ((s === t) INSERT E)))))) /\
          ALL2 (\(n :num) p. !s t. p = s === t ==> E |- s === t) ns
          (MAP (formsubst i) (hypotheses cl))
          ==> (!s t.
                   formsubst i (conclusion cl) = s === t
                   ==> E |- s === t) [91]
      proof
        let ns be (num)list;
        let i be num->term;
        let cl be form->bool;
        ALL2 (\n p. !s t. p = s === t ==> E |- s === t) ns
        (MAP (formsubst i) (hypotheses cl))
        ==> cl IN
            {{e} | e IN E} UNION
            Eqclauses (language ((s === t) INSERT E))
        ==> (!s t.
                 formsubst i (conclusion cl) = s === t ==> E |- s === t) [92]
        proof
          assume ALL2 (\n p. !s t. p = s === t ==> E |- s === t) ns
                 (MAP (formsubst i) (hypotheses cl)) [93];
          assume cl IN
                 {{e} | e IN E} UNION
                 Eqclauses (language ((s === t) INSERT E)) [94];
          !si ti.
              formsubst i (conclusion cl) = si === ti
              ==> E |- si === ti [95]
          proof
            let si ti be term;
            formsubst i (conclusion cl) = si === ti ==> E |- si === ti [96]
            proof
              assume formsubst i (conclusion cl) = si === ti [97];
              !e. e IN E /\ cl = {e} ==> E |- si === ti [98]
              proof
                let e be form;
                cl = {e} ==> e IN E ==> E |- si === ti [99]
                proof
                  assume cl = {e} [100];
                  assume e IN E [101];
                  !s0 t0.
                      e = s0 === t0
                      ==> formsubst i (conclusion {e}) = si === ti
                      ==> E |- si === ti [102]
                  proof
                    let s0 t0 be term;
                    cl = {s0 === t0}
                    ==> s0 === t0 IN E
                    ==> formsubst i (conclusion {s0 === t0}) =
                        si === ti
                    ==> E |- si === ti [103]
                    proof
                      assume cl = {s0 === t0} [104];
                      assume s0 === t0 IN E [105];
                      ~(?q. Atom 0 [s0; t0] = q --> False) [106]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [form_DISTINCT]),5,93,105,104;
                      positive (s0 === t0) [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [positive; negative; Equal_DEF; Not_DEF]),5,93,105,104,106;
                      positive (s0 === t0)
                      ==> clause {s0 === t0} /\
                          CARD {p | p = s0 === t0 /\ positive p} = 1 [108]
                      proof
                        assume positive (s0 === t0) [109];
                        !x.
                            (x = s0 === t0 /\ positive x) =
                            x =
                            s0 === t0 [110]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,93,105,104,109;
                        {p | p = s0 === t0 /\ positive p} = {s0 === t0} [111]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_SING]),5,93,105,104,109,110;
                        (!p. p = s0 === t0 ==> literal (s0 === t0)) /\
                        (if s0 === t0 IN {} then 0 else SUC 0) = 1 [112]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [Equal_DEF; NOT_IN_EMPTY; ARITH; LITERAL]),5,93,105,104,109;
                        (!p. p = s0 === t0 ==> literal (s0 === t0)) /\
                        CARD {s0 === t0} = 1 [113]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]),5,93,105,104,109,112;
                        (!p. p = s0 === t0 ==> literal (s0 === t0)) /\
                        CARD {p | p = s0 === t0 /\ positive p} = 1 [114] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "{p | (p = s0 === t0) /\\ positive p} = {(s0 === t0)}")
  SUBST1_TAC),5,93,105,104,109,111,113;
                        (FINITE {s0 === t0} /\
                         (!p. p IN {s0 === t0} ==> literal p)) /\
                        CARD {p | p = s0 === t0 /\ positive p} = 1 [115]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_INSERT; FINITE_EMPTY; IN_SING]),5,93,105,104,109,114;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [clause]),5,93,105,104,109,115;
                      positive (s0 === t0) /\
                      (positive (s0 === t0)
                       ==> clause {s0 === t0} /\
                           CARD {p | p = s0 === t0 /\ positive p} = 1) [116]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,93,105,104,107,108;
                      (clause {s0 === t0} /\
                       CARD {p | p = s0 === t0 /\ positive p} = 1) /\
                      positive (s0 === t0) [117]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "b /\\ (b ==> a) ==> a /\\ b"))),5,93,105,104,116;
                      definite {s0 === t0} /\
                      s0 === t0 IN {s0 === t0} /\
                      positive (s0 === t0) [118]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [definite; IN_SING]),5,93,105,104,117;
                      conclusion {s0 === t0} = s0 === t0 [119]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONCLUSION_DEFINITE),5,93,105,104,118;
                      E |- formsubst i (s0 === t0) [120]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [provable_RULES]),5,93,105,104;
                      formsubst i (s0 === t0) = si === ti
                      ==> E |- si === ti [121]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),5,93,105,104,120;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "conclusion {(s0 === t0)} = (s0 === t0)") SUBST1_TAC),5,93,105,104,119,121;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,93,101,100,103;
                  !s t.
                      e = s === t
                      ==> formsubst i (conclusion {e}) = si === ti
                      ==> E |- si === ti [122]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "s0:term"; parse_term "t0:term"]),5,93,101,100,102;
                  (e IN E ==> (?s t. e = s === t))
                  ==> formsubst i (conclusion cl) = si === ti
                  ==> E |- si === ti [123]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,93,101,100,122;
                  formsubst i (conclusion cl) = si === ti
                  ==> E |- si === ti [124]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "e:form")))),3,5,93,101,100,123;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "formsubst i (conclusion cl) = si === ti")),3,5,93,97,101,100,124;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,5,93,97,99;
              cl IN {{e} | e IN E} ==> E |- si === ti [125]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),3,5,93,97,98;
              definite cl
              ==> cl IN Eqclauses (language ((s === t) INSERT E))
              ==> E |- si === ti [126]
              proof
                assume definite cl [127];
                definite {V 0 === V 0}
                ==> formsubst i (conclusion {V 0 === V 0}) = si === ti
                ==> ALL2 (\n p. !s t. p = s === t ==> E |- s === t) ns
                    (MAP (formsubst i) (hypotheses {V 0 === V 0}))
                ==> E |- si === ti [128]
                proof
                  assume definite {V 0 === V 0} [129];
                  assume formsubst i (conclusion {V 0 === V 0}) =
                         si === ti [130];
                  assume ALL2
                         (\n p. !s t. p = s === t ==> E |- s === t)
                         ns
                         (MAP (formsubst i) (hypotheses {V 0 === V 0})) [131];
                  positive (V 0 === V 0) [132]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [positive; Equal_DEF; negative; Not_DEF; form_DISTINCT]),3,5,131,130,129;
                  definite {V 0 === V 0} /\
                  V 0 === V 0 IN {V 0 === V 0} /\
                  positive (V 0 === V 0) [133]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SING]),3,5,131,130,129,132;
                  conclusion {V 0 === V 0} = V 0 === V 0 [134]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONCLUSION_DEFINITE),3,5,131,130,129,133;
                  definite {V 0 === V 0}
                  ==> formsubst i (V 0 === V 0) = si === ti
                  ==> E |- si === ti [135]
                  proof
                    assume definite {V 0 === V 0} [136];
                    assume formsubst i (V 0 === V 0) = si === ti [137];
                    E |- formsubst i (V 0 === V 0) [138]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [provable_RULES]),3,5,131,136;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),3,5,131,137,136,138;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "conclusion {(V 0 === V 0)} = (V 0 === V 0)")
  SUBST_ALL_TAC),3,5,131,130,129,134,135;
                definite
                {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}
                ==> formsubst i
                    (conclusion
                    {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}) =
                    si === ti
                ==> ALL2 (\n p. !s t. p = s === t ==> E |- s === t) ns
                    (MAP (formsubst i)
                    (hypotheses
                    {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}))
                ==> E |- si === ti [139]
                proof
                  assume definite
                         {Not (V 0 === V 1), Not (V 2 === V 1),
                          V 0 === V 2} [140];
                  assume formsubst i
                         (conclusion
                         {Not (V 0 === V 1), Not (V 2 === V 1),
                          V 0 === V 2}) =
                         si === ti [141];
                  assume ALL2
                         (\n p. !s t. p = s === t ==> E |- s === t)
                         ns
                         (MAP (formsubst i)
                         (hypotheses
                         {Not (V 0 === V 1), Not (V 2 === V 1),
                          V 0 === V 2})) [142];
                  ~(?q. Atom 0 [V 0; V 2] = Not q) /\
                  (!q.
                       (q = Not (Atom 0 [V 0; V 1]) /\
                        ~(q = Atom 0 [V 0; V 2])
                        ==> (?q. Not (Atom 0 [V 0; V 1]) = Not q)) /\
                       (q = Not (Atom 0 [V 2; V 1]) /\
                        ~(q = Atom 0 [V 0; V 2])
                        ==> (?q. Not (Atom 0 [V 2; V 1]) = Not q)) /\
                       (q = Atom 0 [V 0; V 2] /\
                        ~(q = Atom 0 [V 0; V 2])
                        ==> (?q. Atom 0 [V 0; V 2] = Not q))) [143]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [Not_DEF; form_DISTINCT]),3,5,142,141,140;
                  positive (Atom 0 [V 0; V 2]) /\
                  (!q.
                       (q = Not (Atom 0 [V 0; V 1]) /\
                        ~(q = Atom 0 [V 0; V 2])
                        ==> negative (Not (Atom 0 [V 0; V 1]))) /\
                       (q = Not (Atom 0 [V 2; V 1]) /\
                        ~(q = Atom 0 [V 0; V 2])
                        ==> negative (Not (Atom 0 [V 2; V 1]))) /\
                       (q = Atom 0 [V 0; V 2] /\
                        ~(q = Atom 0 [V 0; V 2])
                        ==> negative (Atom 0 [V 0; V 2]))) [144]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [positive; negative]),3,5,142,141,140,143;
                  (!p.
                       (p = Not (V 0 === V 1) ==> literal p) /\
                       (p = Not (V 2 === V 1) ==> literal p) /\
                       (p = V 0 === V 2 ==> literal p)) /\
                  positive (V 0 === V 2) /\
                  (!q.
                       (q = Not (V 0 === V 1) /\ ~(q = V 0 === V 2)
                        ==> negative q) /\
                       (q = Not (V 2 === V 1) /\ ~(q = V 0 === V 2)
                        ==> negative q) /\
                       (q = V 0 === V 2 /\ ~(q = V 0 === V 2)
                        ==> negative q)) [145]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [Equal_DEF; LITERAL]),3,5,142,141,140,144;
                  (!p.
                       p = Not (V 0 === V 1) \/
                       p = Not (V 2 === V 1) \/
                       p = V 0 === V 2
                       ==> literal p) /\
                  positive (V 0 === V 2) /\
                  (!q.
                       q = Not (V 0 === V 1) /\ ~(q = V 0 === V 2) \/
                       q = Not (V 2 === V 1) /\ ~(q = V 0 === V 2) \/
                       q = V 0 === V 2 /\ ~(q = V 0 === V 2)
                       ==> negative q) [146]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),3,5,142,141,140,145;
                  (!p.
                       p = Not (V 0 === V 1) \/
                       p = Not (V 2 === V 1) \/
                       p = V 0 === V 2
                       ==> literal p) /\
                  positive (V 0 === V 2) /\
                  (!q.
                       (q = Not (V 0 === V 1) \/
                        q = Not (V 2 === V 1) \/
                        q = V 0 === V 2) /\
                       ~(q = V 0 === V 2)
                       ==> negative q) [147]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c")]),3,5,142,141,140,146;
                  (!p.
                       p IN
                       {Not (V 0 === V 1), Not (V 2 === V 1),
                        V 0 === V 2}
                       ==> literal p) /\
                  positive (V 0 === V 2) /\
                  (!q.
                       (q = Not (V 0 === V 1) \/
                        q = Not (V 2 === V 1) \/
                        q = V 0 === V 2) /\
                       ~(q = V 0 === V 2)
                       ==> negative q) [148]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [IN_INSERT; NOT_IN_EMPTY]),3,5,142,141,140,147;
                  clause
                  {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
                  positive (V 0 === V 2) /\
                  (!q.
                       (q = Not (V 0 === V 1) \/
                        q = Not (V 2 === V 1) \/
                        q = V 0 === V 2) /\
                       ~(q = V 0 === V 2)
                       ==> negative q) [149]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [clause; FINITE_INSERT; FINITE_RULES]),3,5,142,141,140,148;
                  clause
                  {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
                  V 0 === V 2 IN
                  {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} /\
                  positive (V 0 === V 2) /\
                  (!q.
                       q IN
                       {Not (V 0 === V 1), Not (V 2 === V 1),
                        V 0 === V 2} /\
                       ~(q = V 0 === V 2)
                       ==> negative q) [150]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),3,5,142,141,140,149;
                  conclusion
                  {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} =
                  V 0 === V 2 [151]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONCLUSION_DEFINITE_ALT),3,5,142,141,140,150;
                  conclusion
                  {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} =
                  V 0 === V 2
                  ==> definite
                      {Not (V 0 === V 1), Not (V 2 === V 1),
                       V 0 === V 2}
                  ==> formsubst i (V 0 === V 2) = si === ti
                  ==> E |- si === ti [152]
                  proof
                    assume conclusion
                           {Not (V 0 === V 1), Not (V 2 === V 1),
                            V 0 === V 2} =
                           V 0 === V 2 [153];
                    assume definite
                           {Not (V 0 === V 1), Not (V 2 === V 1),
                            V 0 === V 2} [154];
                    assume formsubst i (V 0 === V 2) = si === ti [155];
                    !x.
                        (?x'.
                             x = ~~ x' /\
                             (x' = Not (Atom 0 [V 0; V 1]) \/
                              x' = Not (Atom 0 [V 2; V 1]) \/
                              x' = Atom 0 [V 0; V 2]) /\
                             ~(x' = Atom 0 [V 0; V 2])) =
                        (x = Atom 0 [V 0; V 1] \/
                         x = Atom 0 [V 2; V 1]) [156] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC
  [NEGATE_NEG;
  NEGATE_ATOM;
  atom;
  NEGATE_NEGATE;
  literal;
  Not_DEF;
  form_DISTINCT]),3,5,154,153;
                    !x.
                        (?x'.
                             x = ~~ x' /\
                             (x' = Not (V 0 === V 1) \/
                              x' = Not (V 2 === V 1) \/
                              x' = V 0 === V 2) /\
                             ~(x' = V 0 === V 2)) =
                        (x = V 0 === V 1 \/ x = V 2 === V 1) [157]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF]),3,5,154,153,156;
                    IMAGE ~~
                    ({Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} DELETE
                     (V 0 === V 2)) =
                    {V 0 === V 1, V 2 === V 1} [158]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; IN_DELETE; IN_INSERT; NOT_IN_EMPTY]),3,5,154,153,157;
                    (!s t.
                         formsubst i (V 0 === V 1) = s === t
                         ==> E |- s === t) /\
                    (!s t.
                         formsubst i (V 2 === V 1) = s === t
                         ==> E |- s === t)
                    ==> E |- formsubst i (V 0 === V 2) [159]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [provable_RULES; FORMSUBST_EQ]),3,5,154,153;
                    (!x.
                         (x = V 0 === V 1
                          ==> (!s t.
                                   formsubst i (V 0 === V 1) = s === t
                                   ==> E |- s === t)) /\
                         (x = V 2 === V 1
                          ==> (!s t.
                                   formsubst i (V 2 === V 1) = s === t
                                   ==> E |- s === t)))
                    ==> E |- formsubst i (V 0 === V 2) [160]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM; LEFT_FORALL_IMP_THM; EXISTS_REFL]),3,5,154,153,159;
                    (!x.
                         (x = V 0 === V 1
                          ==> ((\p. !s t. p = s === t ==> E |- s === t) o
                               formsubst i)
                              x) /\
                         (x = V 2 === V 1
                          ==> ((\p. !s t. p = s === t ==> E |- s === t) o
                               formsubst i)
                              x))
                    ==> E |- formsubst i (V 0 === V 2) [161]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [o_THM]),3,5,154,153,160;
                    (!x.
                         x = V 0 === V 1 \/ x = V 2 === V 1
                         ==> ((\p. !s t. p = s === t ==> E |- s === t) o
                              formsubst i)
                             x)
                    ==> E |- formsubst i (V 0 === V 2) [162]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),3,5,154,153,161;
                    (!x.
                         x IN {V 0 === V 1, V 2 === V 1}
                         ==> ((\p. !s t. p = s === t ==> E |- s === t) o
                              formsubst i)
                             x)
                    ==> E |- formsubst i (V 0 === V 2) [163]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),3,5,154,153,162;
                    (!x.
                         x IN
                         IMAGE ~~
                         ({Not (V 0 === V 1), Not (V 2 === V 1),
                           V 0 === V 2} DELETE
                          (V 0 === V 2))
                         ==> ((\p. !s t. p = s === t ==> E |- s === t) o
                              formsubst i)
                             x)
                    ==> E |- formsubst i (V 0 === V 2) [164] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "IMAGE ~~\n         ({(Not(V 0 === V 1)), (Not(V 2 === V 1)), (V 0 === V 2)}\n          DELETE (V 0 === V 2)) =\n        {(V 0 === V 1), (V 2 === V 1)}")
  SUBST1_TAC),3,5,154,153,158,163;
                    (!x.
                         x IN
                         set_of_list
                         (hypotheses
                         {Not (V 0 === V 1), Not (V 2 === V 1),
                          V 0 === V 2})
                         ==> ((\p. !s t. p = s === t ==> E |- s === t) o
                              formsubst i)
                             x)
                    ==> E |- formsubst i (V 0 === V 2) [165]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [HYPOTHESES_CONCLUSION]),3,5,154,153,164;
                    (!x.
                         MEM x
                         (hypotheses
                         {Not (V 0 === V 1), Not (V 2 === V 1),
                          V 0 === V 2})
                         ==> ((\p. !s t. p = s === t ==> E |- s === t) o
                              formsubst i)
                             x)
                    ==> E |- formsubst i (V 0 === V 2) [166]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IN_SET_OF_LIST]),3,5,154,153,165;
                    ALL
                    ((\p. !s t. p = s === t ==> E |- s === t) o
                     formsubst i)
                    (hypotheses
                    {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2})
                    ==> E |- formsubst i (V 0 === V 2) [167]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,5,154,153,166;
                    ALL (\p. !s t. p = s === t ==> E |- s === t)
                    (MAP (formsubst i)
                    (hypotheses
                    {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}))
                    ==> E |- formsubst i (V 0 === V 2) [168]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),3,5,154,153,167;
                    LENGTH ns =
                    LENGTH
                    (MAP (formsubst i)
                    (hypotheses
                    {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2})) /\
                    ALL (\p. !s t. p = s === t ==> E |- s === t)
                    (MAP (formsubst i)
                    (hypotheses
                    {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2}))
                    ==> E |- formsubst i (V 0 === V 2) [169]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),3,5,154,153,168;
                    E |- formsubst i (V 0 === V 2) [170]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ALL2_TRIV]))),3,5,142,154,153,169;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),3,5,142,155,154,153,170;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "conclusion {(Not (V 0 === V 1)), (Not(V 2 === V 1)), (V 0 === V 2)} =\n        (V 0 === V 2)")
  (fun th -> then_ (SUBST_ALL_TAC th) (ASSUME_TAC th))),3,5,142,141,140,151,152;
                !f n.
                    f,n IN FST (language ((s === t) INSERT E)) /\
                    cl =
                    set_of_list
                    (CONS
                     (Fn f (MAP FST (Varpairs n)) ===
                      Fn f (MAP SND (Varpairs n)))
                    (MAP (\(s,t). Not (s === t)) (Varpairs n)))
                    ==> E |- si === ti [171]
                proof
                  let f n be num;
                  set_of_list
                  (CONS
                   (Fn f (MAP FST (Varpairs n)) ===
                    Fn f (MAP SND (Varpairs n)))
                  (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
                  cl
                  ==> f,n IN FST (language ((s === t) INSERT E))
                  ==> E |- si === ti [172]
                  proof
                    assume set_of_list
                           (CONS
                            (Fn f (MAP FST (Varpairs n)) ===
                             Fn f (MAP SND (Varpairs n)))
                           (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
                           cl [173];
                    assume f,n IN FST (language ((s === t) INSERT E)) [174];
                    ~(?q.
                          Fn f (MAP FST (Varpairs n)) ===
                          Fn f (MAP SND (Varpairs n)) =
                          q --> False) [175]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Equal_DEF; form_DISTINCT]),3,5,93,97,127,174,173;
                    Fn f (MAP FST (Varpairs n)) ===
                    Fn f (MAP SND (Varpairs n)) IN
                    set_of_list
                    (CONS
                     (Fn f (MAP FST (Varpairs n)) ===
                      Fn f (MAP SND (Varpairs n)))
                    (MAP (\(s,t). Not (s === t)) (Varpairs n))) /\
                    ~(?q.
                          Fn f (MAP FST (Varpairs n)) ===
                          Fn f (MAP SND (Varpairs n)) =
                          q --> False) [176]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SET_OF_LIST; MEM]),3,5,93,97,127,174,173,175;
                    Fn f (MAP FST (Varpairs n)) ===
                    Fn f (MAP SND (Varpairs n)) IN
                    cl /\
                    ~(?q.
                          Fn f (MAP FST (Varpairs n)) ===
                          Fn f (MAP SND (Varpairs n)) =
                          q --> False) [177]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "cl"),3,5,93,97,127,174,173,176;
                    Fn f (MAP FST (Varpairs n)) ===
                    Fn f (MAP SND (Varpairs n)) IN
                    cl /\
                    positive
                    (Fn f (MAP FST (Varpairs n)) ===
                     Fn f (MAP SND (Varpairs n))) [178]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [positive; negative; form_DISTINCT; Not_DEF]),3,5,93,97,127,174,173,177;
                    definite cl /\
                    Fn f (MAP FST (Varpairs n)) ===
                    Fn f (MAP SND (Varpairs n)) IN
                    cl /\
                    positive
                    (Fn f (MAP FST (Varpairs n)) ===
                     Fn f (MAP SND (Varpairs n))) [179]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,93,97,127,174,173,178;
                    conclusion cl =
                    Fn f (MAP FST (Varpairs n)) ===
                    Fn f (MAP SND (Varpairs n)) [180]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONCLUSION_DEFINITE),3,5,93,97,127,174,173,179;
                    conclusion cl =
                    Fn f (MAP FST (Varpairs n)) ===
                    Fn f (MAP SND (Varpairs n))
                    ==> set_of_list
                        (CONS
                         (Fn f (MAP FST (Varpairs n)) ===
                          Fn f (MAP SND (Varpairs n)))
                        (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
                        cl
                    ==> f,n IN FST (language ((s === t) INSERT E))
                    ==> definite cl
                    ==> formsubst i
                        (Fn f (MAP FST (Varpairs n)) ===
                         Fn f (MAP SND (Varpairs n))) =
                        si === ti
                    ==> E |- si === ti [181]
                    proof
                      assume conclusion cl =
                             Fn f (MAP FST (Varpairs n)) ===
                             Fn f (MAP SND (Varpairs n)) [182];
                      assume set_of_list
                             (CONS
                              (Fn f (MAP FST (Varpairs n)) ===
                               Fn f (MAP SND (Varpairs n)))
                             (MAP (\(s,t). Not (s === t)) (Varpairs n))) =
                             cl [183];
                      assume f,n IN FST (language ((s === t) INSERT E)) [184];
                      assume definite cl [185];
                      assume formsubst i
                             (Fn f (MAP FST (Varpairs n)) ===
                              Fn f (MAP SND (Varpairs n))) =
                             si === ti [186];
                      !x.
                          (?x'.
                               x = ~~ x' /\
                               (?p1 p2.
                                    MEM (p1,p2) (Varpairs n) /\
                                    x' = Not (Atom 0 [p1; p2])) /\
                               ~(x' =
                                 Atom 0
                                 [Fn f (MAP FST (Varpairs n));
                                  Fn f (MAP SND (Varpairs n))])) =
                          (?s t.
                               MEM (s,t) (Varpairs n) /\
                               x = Atom 0 [s; t]) [187] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC
  [NEGATE_NEG;
  NEGATE_ATOM;
  atom;
  NEGATE_NEGATE;
  literal;
  Not_DEF;
  form_DISTINCT]),3,5,185,184,183,182;
                      !x.
                          (?x'.
                               x = ~~ x' /\
                               (?p1 p2.
                                    MEM (p1,p2) (Varpairs n) /\
                                    x' = Not (p1 === p2)) /\
                               ~(x' =
                                 Fn f (MAP FST (Varpairs n)) ===
                                 Fn f (MAP SND (Varpairs n)))) =
                          (?s t. MEM (s,t) (Varpairs n) /\ x = s === t) [188]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF]),3,5,185,184,183,182,187;
                      !x.
                          (?x'.
                               x = ~~ x' /\
                               MEM x'
                               (MAP (\(s,t). Not (s === t))
                               (Varpairs n)) /\
                               ~(x' =
                                 Fn f (MAP FST (Varpairs n)) ===
                                 Fn f (MAP SND (Varpairs n)))) =
                          (?s t. MEM (s,t) (Varpairs n) /\ x = s === t) [189]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM_MAP; EXISTS_PAIR_THM]),3,5,185,184,183,182,188;
                      !x.
                          (?x'.
                               x = ~~ x' /\
                               (x' =
                                Fn f (MAP FST (Varpairs n)) ===
                                Fn f (MAP SND (Varpairs n)) /\
                                ~(x' =
                                  Fn f (MAP FST (Varpairs n)) ===
                                  Fn f (MAP SND (Varpairs n))) \/
                                MEM x'
                                (MAP (\(s,t). Not (s === t))
                                (Varpairs n)) /\
                                ~(x' =
                                  Fn f (MAP FST (Varpairs n)) ===
                                  Fn f (MAP SND (Varpairs n))))) =
                          (x IN {s === t | MEM (s,t) (Varpairs n)}) [190]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(p /\\ ~p)"); IN_ELIM_THM]),3,5,185,184,183,182,189;
                      !x.
                          (?x'.
                               x = ~~ x' /\
                               MEM x'
                               (CONS
                                (Fn f (MAP FST (Varpairs n)) ===
                                 Fn f (MAP SND (Varpairs n)))
                               (MAP (\(s,t). Not (s === t))
                               (Varpairs n))) /\
                               ~(x' =
                                 Fn f (MAP FST (Varpairs n)) ===
                                 Fn f (MAP SND (Varpairs n)))) =
                          (x IN {s === t | MEM (s,t) (Varpairs n)}) [191]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [MEM; TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c")]),3,5,185,184,183,182,190;
                      IMAGE ~~
                      (set_of_list
                       (CONS
                        (Fn f (MAP FST (Varpairs n)) ===
                         Fn f (MAP SND (Varpairs n)))
                       (MAP (\(s,t). Not (s === t)) (Varpairs n))) DELETE
                       (Fn f (MAP FST (Varpairs n)) ===
                        Fn f (MAP SND (Varpairs n)))) =
                      {s === t | MEM (s,t) (Varpairs n)} [192] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXTENSION;
  set_of_list;
  IN_SET_OF_LIST;
  MAP;
  MEM_MAP;
  IN_IMAGE;
  IN_DELETE;
  IN_INSERT;
  NOT_IN_EMPTY]),3,5,185,184,183,182,191;
                      IMAGE ~~
                      (cl DELETE
                       (Fn f (MAP FST (Varpairs n)) ===
                        Fn f (MAP SND (Varpairs n)))) =
                      {s === t | MEM (s,t) (Varpairs n)} [193]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "cl"),3,5,185,184,183,182,192;
                      (!s t.
                           MEM (s,t) (Varpairs n)
                           ==> E |- termsubst i s === termsubst i t)
                      ==> E |-
                          Fn f (MAP (termsubst i o FST) (Varpairs n)) ===
                          Fn f (MAP (termsubst i o SND) (Varpairs n)) [194]
                      proof
                        assume !s t.
                                   MEM (s,t) (Varpairs n)
                                   ==> E |-
                                       termsubst i s === termsubst i t [195];
                        ALL
                        (\x.
                             E |-
                             (termsubst i o FST) x ===
                             (termsubst i o SND) x)
                        (Varpairs n) [196]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM ALL_MEM; FORALL_PAIR_THM; o_THM]),3,5,185,184,183,182,195;
                        ALL2
                        (\x y.
                             E |-
                             (termsubst i o FST) x ===
                             (termsubst i o SND) y)
                        (Varpairs n)
                        (Varpairs n) [197]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL2_ALL]),3,5,185,184,183,182,195,196;
                        ALL2 (\l r. E |- l === r)
                        (MAP (termsubst i o FST) (Varpairs n))
                        (MAP (termsubst i o SND) (Varpairs n)) [198]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL2_MAP2]),3,5,185,184,183,182,195,197;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 4 (CONJUNCTS (SPEC_ALL provable_RULES)))),3,5,185,184,183,182,195,198;
                      (!s t x.
                           x = s === t
                           ==> MEM (s,t) (Varpairs n)
                           ==> E |- termsubst i s === termsubst i t)
                      ==> E |-
                          Fn f (MAP (termsubst i o FST) (Varpairs n)) ===
                          Fn f (MAP (termsubst i o SND) (Varpairs n)) [199]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),3,5,185,184,183,182,194;
                      (!s x t.
                           x = s === t
                           ==> MEM (s,t) (Varpairs n)
                           ==> E |- termsubst i s === termsubst i t)
                      ==> E |-
                          Fn f (MAP (termsubst i o FST) (Varpairs n)) ===
                          Fn f (MAP (termsubst i o SND) (Varpairs n)) [200]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [SWAP_FORALL_THM]),3,5,185,184,183,182,199;
                      (!x s t.
                           x = s === t
                           ==> MEM (s,t) (Varpairs n)
                           ==> E |- termsubst i s === termsubst i t)
                      ==> E |-
                          Fn f (MAP (termsubst i o FST) (Varpairs n)) ===
                          Fn f (MAP (termsubst i o SND) (Varpairs n)) [201]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SWAP_FORALL_THM]),3,5,185,184,183,182,200;
                      (!x s t.
                           MEM (s,t) (Varpairs n) /\ x = s === t
                           ==> E |- termsubst i s === termsubst i t)
                      ==> E |-
                          Fn f (MAP (termsubst i o FST) (Varpairs n)) ===
                          Fn f (MAP (termsubst i o SND) (Varpairs n)) [202]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [IMP_CONJ_ALT]),3,5,185,184,183,182,201;
                      (!x s t.
                           MEM (s,t) (Varpairs n) /\ s === t = x
                           ==> E |- termsubst i s === termsubst i t)
                      ==> E |-
                          Fn f (MAP (termsubst i o FST) (Varpairs n)) ===
                          Fn f (MAP (termsubst i o SND) (Varpairs n)) [203]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),3,5,185,184,183,182,202;
                      (!x s t.
                           MEM (s,t) (Varpairs n) /\ s === t = x
                           ==> E |- termsubst i s === termsubst i t)
                      ==> E |-
                          termsubst i (Fn f (MAP FST (Varpairs n))) ===
                          termsubst i (Fn f (MAP SND (Varpairs n))) [204]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termsubst; GSYM MAP_o]),3,5,185,184,183,182,203;
                      (!x s t.
                           MEM (s,t) (Varpairs n) /\ s === t = x
                           ==> (?s'. s' = termsubst i s) /\
                               (?t'. t' = termsubst i t)
                           ==> E |- termsubst i s === termsubst i t)
                      ==> E |-
                          termsubst i (Fn f (MAP FST (Varpairs n))) ===
                          termsubst i (Fn f (MAP SND (Varpairs n))) [205]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_REFL]),3,5,185,184,183,182,204;
                      (!x s t.
                           MEM (s,t) (Varpairs n) /\ s === t = x
                           ==> (!s' t'.
                                    s' = termsubst i s /\
                                    t' = termsubst i t
                                    ==> E |- s' === t'))
                      ==> E |-
                          termsubst i (Fn f (MAP FST (Varpairs n))) ===
                          termsubst i (Fn f (MAP SND (Varpairs n))) [206]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LEFT_FORALL_IMP_THM; LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM]),3,5,185,184,183,182,205;
                      (!x s t.
                           MEM (s,t) (Varpairs n) /\ x = s === t
                           ==> (!s' t'.
                                    termsubst i s = s' /\
                                    termsubst i t = t'
                                    ==> E |- s' === t'))
                      ==> E |-
                          termsubst i (Fn f (MAP FST (Varpairs n))) ===
                          termsubst i (Fn f (MAP SND (Varpairs n))) [207]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),3,5,185,184,183,182,206;
                      ((!x s t.
                           MEM (s,t) (Varpairs n) /\ x = Atom 0 [s; t]
                           ==> (!s' t'.
                                    termsubst i s = s' /\
                                    termsubst i t = t'
                                    ==> E |- Atom 0 [s'; t']))
                      ==> E |-
                          Atom 0
                          [termsubst i (Fn f (MAP FST (Varpairs n)));
                           termsubst i (Fn f (MAP SND (Varpairs n)))]) [208]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM Equal_DEF]),3,5,185,184,183,182,207;
                      (!x s t.
                           MEM (s,t) (Varpairs n) /\ x = s === t
                           ==> (!s' t'.
                                    termsubst i s === termsubst i t =
                                    s' === t'
                                    ==> E |- s' === t'))
                      ==> E |-
                          termsubst i (Fn f (MAP FST (Varpairs n))) ===
                          termsubst i (Fn f (MAP SND (Varpairs n))) [209]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF; form_INJ; CONS_11]),3,5,185,184,183,182,208;
                      (!x s t.
                           MEM (s,t) (Varpairs n) /\ x = s === t
                           ==> ((\p.
                                     !s t. p = s === t ==> E |- s === t) o
                                formsubst i)
                               (s === t))
                      ==> E |-
                          formsubst i
                          (Fn f (MAP FST (Varpairs n)) ===
                           Fn f (MAP SND (Varpairs n))) [210]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; FORMSUBST_EQ]),3,5,185,184,183,182,209;
                      (!x.
                           x IN {s === t | MEM (s,t) (Varpairs n)}
                           ==> ((\p.
                                     !s t. p = s === t ==> E |- s === t) o
                                formsubst i)
                               x)
                      ==> E |-
                          formsubst i
                          (Fn f (MAP FST (Varpairs n)) ===
                           Fn f (MAP SND (Varpairs n))) [211]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),3,5,185,184,183,182,210;
                      (!x.
                           x IN
                           IMAGE ~~
                           (cl DELETE
                            (Fn f (MAP FST (Varpairs n)) ===
                             Fn f (MAP SND (Varpairs n))))
                           ==> ((\p.
                                     !s t. p = s === t ==> E |- s === t) o
                                formsubst i)
                               x)
                      ==> E |-
                          formsubst i
                          (Fn f (MAP FST (Varpairs n)) ===
                           Fn f (MAP SND (Varpairs n))) [212] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "IMAGE (~~) (cl DELETE\n        (Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))) =\n     {(s === t) | MEM (s,t) (Varpairs n)}")
  SUBST1_TAC),3,5,185,184,183,182,193,211;
                      (!x.
                           x IN set_of_list (hypotheses cl)
                           ==> ((\p.
                                     !s t. p = s === t ==> E |- s === t) o
                                formsubst i)
                               x)
                      ==> E |-
                          formsubst i
                          (Fn f (MAP FST (Varpairs n)) ===
                           Fn f (MAP SND (Varpairs n))) [213]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HYPOTHESES_CONCLUSION]),3,5,185,184,183,182,212;
                      (!x.
                           MEM x (hypotheses cl)
                           ==> ((\p.
                                     !s t. p = s === t ==> E |- s === t) o
                                formsubst i)
                               x)
                      ==> E |-
                          formsubst i
                          (Fn f (MAP FST (Varpairs n)) ===
                           Fn f (MAP SND (Varpairs n))) [214]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IN_SET_OF_LIST]),3,5,185,184,183,182,213;
                      ALL
                      ((\p. !s t. p = s === t ==> E |- s === t) o
                       formsubst i)
                      (hypotheses cl)
                      ==> E |-
                          formsubst i
                          (Fn f (MAP FST (Varpairs n)) ===
                           Fn f (MAP SND (Varpairs n))) [215]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,5,185,184,183,182,214;
                      ALL (\p. !s t. p = s === t ==> E |- s === t)
                      (MAP (formsubst i) (hypotheses cl))
                      ==> E |-
                          formsubst i
                          (Fn f (MAP FST (Varpairs n)) ===
                           Fn f (MAP SND (Varpairs n))) [216]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),3,5,185,184,183,182,215;
                      LENGTH ns =
                      LENGTH (MAP (formsubst i) (hypotheses cl)) /\
                      ALL (\p. !s t. p = s === t ==> E |- s === t)
                      (MAP (formsubst i) (hypotheses cl))
                      ==> E |-
                          formsubst i
                          (Fn f (MAP FST (Varpairs n)) ===
                           Fn f (MAP SND (Varpairs n))) [217]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),3,5,185,184,183,182,216;
                      E |-
                      formsubst i
                      (Fn f (MAP FST (Varpairs n)) ===
                       Fn f (MAP SND (Varpairs n))) [218]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ALL2_TRIV]))),3,5,93,185,184,183,182,217;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th])),3,5,93,186,185,184,183,182,218;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "conclusion cl = (Fn f (MAP FST (Varpairs n)) ===\n                     Fn f (MAP SND (Varpairs n)))")
  (fun th -> then_ (SUBST_ALL_TAC th) (ASSUME_TAC th))),3,5,93,97,127,174,173,180,181;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),3,5,93,97,127,172;
                !p1 p2.
                    p1,p2 IN FST (language ((s === t) INSERT E)) /\
                    cl =
                    set_of_list
                    (CONS
                     (Fn p1 (MAP FST (Varpairs p2)) ===
                      Fn p1 (MAP SND (Varpairs p2)))
                    (MAP (\(s,t). Not (s === t)) (Varpairs p2)))
                    ==> E |- si === ti [219]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "n:num"]),3,5,93,97,127,171;
                (?p1 p2.
                     p1,p2 IN FST (language ((s === t) INSERT E)) /\
                     cl =
                     set_of_list
                     (CONS
                      (Fn p1 (MAP FST (Varpairs p2)) ===
                       Fn p1 (MAP SND (Varpairs p2)))
                     (MAP (\(s,t). Not (s === t)) (Varpairs p2))))
                ==> E |- si === ti [220]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3,5,93,97,127,219;
                cl IN
                {Eqclause_Func fa | fa IN
                                    FST (language ((s === t) INSERT E))}
                ==> E |- si === ti [221]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; EXISTS_PAIR_THM; Eqclause_Func]),3,5,93,97,127,220;
                !p n.
                    p,n IN SND (language ((s === t) INSERT E)) /\
                    cl =
                    set_of_list
                    (CONS (Atom p (MAP SND (Varpairs n)))
                    (CONS (Not (Atom p (MAP FST (Varpairs n))))
                    (MAP (\(s,t). Not (s === t)) (Varpairs n))))
                    ==> E |- si === ti [222]
                proof
                  let p n be num;
                  set_of_list
                  (CONS (Atom p (MAP SND (Varpairs n)))
                  (CONS (Not (Atom p (MAP FST (Varpairs n))))
                  (MAP (\(s,t). Not (s === t)) (Varpairs n)))) =
                  cl
                  ==> p,n IN SND (language ((s === t) INSERT E))
                  ==> E |- si === ti [223]
                  proof
                    assume set_of_list
                           (CONS (Atom p (MAP SND (Varpairs n)))
                           (CONS (Not (Atom p (MAP FST (Varpairs n))))
                           (MAP (\(s,t). Not (s === t)) (Varpairs n)))) =
                           cl [224];
                    assume p,n IN SND (language ((s === t) INSERT E)) [225];
                    Atom p (MAP SND (Varpairs n)) IN
                    set_of_list
                    (CONS (Atom p (MAP SND (Varpairs n)))
                    (CONS (Not (Atom p (MAP FST (Varpairs n))))
                    (MAP (\(s,t). Not (s === t)) (Varpairs n)))) [226]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [IN_SET_OF_LIST; MEM]),3,5,93,97,127,225,224;
                    Atom p (MAP SND (Varpairs n)) IN cl [227]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "cl"),3,5,93,97,127,225,224,226;
                    Atom p (MAP SND (Varpairs n)) IN cl /\
                    positive (Atom p (MAP SND (Varpairs n))) [228]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [positive; negative; form_DISTINCT; Not_DEF]),3,5,93,97,127,225,224,227;
                    definite cl /\
                    Atom p (MAP SND (Varpairs n)) IN cl /\
                    positive (Atom p (MAP SND (Varpairs n))) [229]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,93,97,127,225,224,228;
                    conclusion cl = Atom p (MAP SND (Varpairs n)) [230]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONCLUSION_DEFINITE),3,5,93,97,127,225,224,229;
                    conclusion cl = Atom p (MAP SND (Varpairs n))
                    ==> set_of_list
                        (CONS (Atom p (MAP SND (Varpairs n)))
                        (CONS (Not (Atom p (MAP FST (Varpairs n))))
                        (MAP (\(s,t). Not (s === t)) (Varpairs n)))) =
                        cl
                    ==> p,n IN SND (language ((s === t) INSERT E))
                    ==> definite cl
                    ==> formsubst i (Atom p (MAP SND (Varpairs n))) =
                        si === ti
                    ==> E |- si === ti [231]
                    proof
                      assume conclusion cl =
                             Atom p (MAP SND (Varpairs n)) [232];
                      assume set_of_list
                             (CONS (Atom p (MAP SND (Varpairs n)))
                             (CONS
                              (Not (Atom p (MAP FST (Varpairs n))))
                             (MAP (\(s,t). Not (s === t)) (Varpairs n)))) =
                             cl [233];
                      assume p,n IN SND (language ((s === t) INSERT E)) [234];
                      assume definite cl [235];
                      assume formsubst i
                             (Atom p (MAP SND (Varpairs n))) =
                             si === ti [236];
                      (n = 2
                      ==> p = 0 /\
                          MAP (termsubst i) (MAP SND (Varpairs n)) =
                          [si; ti]
                      ==> E |- Atom 0 [si; ti]) [237]
                      proof
                        assume n = 2 [238];
                        (conclusion cl = Atom p (MAP SND (Varpairs 2))
                        ==> set_of_list
                            (CONS (Atom p (MAP SND (Varpairs 2)))
                            (CONS (Not (Atom p (MAP FST (Varpairs 2))))
                            (MAP (\(s,t). Not (s === t)) (Varpairs 2)))) =
                            cl
                        ==> p,2 IN SND (language ((s === t) INSERT E))
                        ==> definite cl
                        ==> formsubst i (Atom p (MAP SND (Varpairs 2))) =
                            si === ti
                        ==> p = 0 /\
                            MAP (termsubst i) (MAP SND (Varpairs 2)) =
                            [si; ti]
                        ==> E |- Atom 0 [si; ti]) [239]
                        proof
                          assume conclusion cl =
                                 Atom p (MAP SND (Varpairs 2)) [240];
                          assume set_of_list
                                 (CONS (Atom p (MAP SND (Varpairs 2)))
                                 (CONS
                                  (Not (Atom p (MAP FST (Varpairs 2))))
                                 (MAP (\(s,t). Not (s === t))
                                 (Varpairs 2)))) =
                                 cl [241];
                          assume p,2 IN
                                 SND (language ((s === t) INSERT E)) [242];
                          assume definite cl [243];
                          assume formsubst i
                                 (Atom p (MAP SND (Varpairs 2))) =
                                 si === ti [244];
                          (conclusion cl = Atom 0 (MAP SND (Varpairs 2))
                          ==> set_of_list
                              (CONS (Atom 0 (MAP SND (Varpairs 2)))
                              (CONS
                               (Not (Atom 0 (MAP FST (Varpairs 2))))
                              (MAP (\(s,t). Not (s === t))
                              (Varpairs 2)))) =
                              cl
                          ==> 0,2 IN
                              SND (language ((s === t) INSERT E))
                          ==> definite cl
                          ==> formsubst i
                              (Atom 0 (MAP SND (Varpairs 2))) =
                              si === ti
                          ==> MAP (termsubst i) (MAP SND (Varpairs 2)) =
                              [si; ti]
                          ==> E |- Atom 0 [si; ti]) [245]
                          proof
                            assume conclusion cl =
                                   Atom 0 (MAP SND (Varpairs 2)) [246];
                            assume set_of_list
                                   (CONS
                                    (Atom 0 (MAP SND (Varpairs 2)))
                                   (CONS
                                    (Not
                                    (Atom 0 (MAP FST (Varpairs 2))))
                                   (MAP (\(s,t). Not (s === t))
                                   (Varpairs 2)))) =
                                   cl [247];
                            assume 0,2 IN
                                   SND (language ((s === t) INSERT E)) [248];
                            assume definite cl [249];
                            assume formsubst i
                                   (Atom 0 (MAP SND (Varpairs 2))) =
                                   si === ti [250];
                            (conclusion cl =
                            Atom 0 (MAP SND (Varpairs 2))
                            ==> set_of_list
                                (CONS (Atom 0 (MAP SND (Varpairs 2)))
                                (CONS
                                 (Not (Atom 0 (MAP FST (Varpairs 2))))
                                (MAP (\(s,t). Not (s === t))
                                (Varpairs 2)))) =
                                cl
                            ==> 0,2 IN
                                SND (language ((s === t) INSERT E))
                            ==> definite cl
                            ==> formsubst i
                                (Atom 0 (MAP SND (Varpairs 2))) =
                                termsubst i (V 3) === termsubst i (V 1)
                            ==> E |-
                                Atom 0
                                [termsubst i (V 3); termsubst i (V 1)]) [251]
                            proof
                              assume conclusion cl =
                                     Atom 0 (MAP SND (Varpairs 2)) [252];
                              assume set_of_list
                                     (CONS
                                      (Atom 0 (MAP SND (Varpairs 2)))
                                     (CONS
                                      (Not
                                      (Atom 0 (MAP FST (Varpairs 2))))
                                     (MAP (\(s,t). Not (s === t))
                                     (Varpairs 2)))) =
                                     cl [253];
                              assume 0,2 IN
                                     SND
                                     (language ((s === t) INSERT E)) [254];
                              assume definite cl [255];
                              assume formsubst i
                                     (Atom 0 (MAP SND (Varpairs 2))) =
                                     termsubst i (V 3) ===
                                     termsubst i (V 1) [256];
                              !x.
                                  (?x'.
                                       x = ~~ x' /\
                                       (x' = Not (Atom 0 [V 2; V 0]) /\
                                        ~(x' = Atom 0 [V 3; V 1]) \/
                                        x' = Not (Atom 0 [V 2; V 3]) /\
                                        ~(x' = Atom 0 [V 3; V 1]) \/
                                        x' = Not (Atom 0 [V 0; V 1]) /\
                                        ~(x' = Atom 0 [V 3; V 1]))) =
                                  (x = Atom 0 [V 2; V 0] \/
                                   x = Atom 0 [V 2; V 3] \/
                                   x = Atom 0 [V 0; V 1]) [257] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC
  [NEGATE_NEG;
  NEGATE_ATOM;
  atom;
  NEGATE_NEGATE;
  literal;
  Not_DEF;
  form_DISTINCT]),3,5,256,255,254,253,252;
                              !x.
                                  (?x'.
                                       x = ~~ x' /\
                                       (x' = Not (V 2 === V 0) /\
                                        ~(x' = V 3 === V 1) \/
                                        x' = Not (V 2 === V 3) /\
                                        ~(x' = V 3 === V 1) \/
                                        x' = Not (V 0 === V 1) /\
                                        ~(x' = V 3 === V 1))) =
                                  (x = V 2 === V 0 \/
                                   x = V 2 === V 3 \/
                                   x = V 0 === V 1) [258]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF]),3,5,256,255,254,253,252,257;
                              !x.
                                  (?x'.
                                       x = ~~ x' /\
                                       (x' = V 3 === V 1 /\
                                        ~(x' = V 3 === V 1) \/
                                        x' = Not (V 2 === V 0) /\
                                        ~(x' = V 3 === V 1) \/
                                        x' = Not (V 2 === V 3) /\
                                        ~(x' = V 3 === V 1) \/
                                        x' = Not (V 0 === V 1) /\
                                        ~(x' = V 3 === V 1))) =
                                  (x = V 2 === V 0 \/
                                   x = V 2 === V 3 \/
                                   x = V 0 === V 1) [259]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_OR_THM; UNWIND_THM2; TAUT (parse_term "~(p /\\ ~p)")]),3,5,256,255,254,253,252,258;
                              !x.
                                  (?x'.
                                       x = ~~ x' /\
                                       MEM x'
                                       [V 3 === V 1; Not (V 2 === V 0);
                                        Not (V 2 === V 3);
                                        Not (V 0 === V 1)] /\
                                       ~(x' = V 3 === V 1)) =
                                  (x = V 2 === V 0 \/
                                   x = V 2 === V 3 \/
                                   x = V 0 === V 1) [260]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [MEM; TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c")]),3,5,256,255,254,253,252,259;
                              !x.
                                  (?x'.
                                       x = ~~ x' /\
                                       MEM x'
                                       (CONS
                                        (Atom 0
                                        (MAP SND [V 2,V 3; V 0,V 1]))
                                       (CONS
                                        (Not
                                        (Atom 0
                                        (MAP FST [V 2,V 3; V 0,V 1])))
                                       (MAP (\(s,t). Not (s === t))
                                       [V 2,V 3; V 0,V 1]))) /\
                                       ~(x' =
                                         Atom 0
                                         (MAP SND [V 2,V 3; V 0,V 1]))) =
                                  (x = V 2 === V 0 \/
                                   x = V 2 === V 3 \/
                                   x = V 0 === V 1) [261]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP; GSYM Equal_DEF]),3,5,256,255,254,253,252,260;
                              !x.
                                  (?x'.
                                       x = ~~ x' /\
                                       MEM x'
                                       (CONS
                                        (Atom 0
                                        (MAP SND
                                        [V (SUC (SUC 0) * SUC 0),
                                         V
                                         (SUC (SUC 0) * SUC 0 + SUC 0);
                                         V (SUC (SUC 0) * 0),
                                         V (SUC (SUC 0) * 0 + SUC 0)]))
                                       (CONS
                                        (Not
                                        (Atom 0
                                        (MAP FST
                                        [V (SUC (SUC 0) * SUC 0),
                                         V
                                         (SUC (SUC 0) * SUC 0 + SUC 0);
                                         V (SUC (SUC 0) * 0),
                                         V (SUC (SUC 0) * 0 + SUC 0)])))
                                       (MAP (\(s,t). Not (s === t))
                                       [V (SUC (SUC 0) * SUC 0),
                                        V (SUC (SUC 0) * SUC 0 + SUC 0);
                                        V (SUC (SUC 0) * 0),
                                        V (SUC (SUC 0) * 0 + SUC 0)]))) /\
                                       ~(x' =
                                         Atom 0
                                         (MAP SND
                                         [V (SUC (SUC 0) * SUC 0),
                                          V
                                          (SUC (SUC 0) * SUC 0 + SUC 0);
                                          V (SUC (SUC 0) * 0),
                                          V (SUC (SUC 0) * 0 + SUC 0)]))) =
                                  (x = V (SUC (SUC 0)) === V 0 \/
                                   x = V (SUC (SUC 0)) === V 3 \/
                                   x = V 0 === V (SUC 0)) [262]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),3,5,256,255,254,253,252,261;
                              !x.
                                  (?x'.
                                       x = ~~ x' /\
                                       MEM x'
                                       (CONS
                                        (Atom 0 (MAP SND (Varpairs 2)))
                                       (CONS
                                        (Not
                                        (Atom 0 (MAP FST (Varpairs 2))))
                                       (MAP (\(s,t). Not (s === t))
                                       (Varpairs 2)))) /\
                                       ~(x' =
                                         Atom 0 (MAP SND (Varpairs 2)))) =
                                  (x = V 2 === V 0 \/
                                   x = V 2 === V 3 \/
                                   x = V 0 === V 1) [263]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [num_CONV (parse_term "2"); num_CONV (parse_term "1"); Varpairs_DEF]),3,5,256,255,254,253,252,262;
                              IMAGE ~~
                              (set_of_list
                               (CONS (Atom 0 (MAP SND (Varpairs 2)))
                               (CONS
                                (Not (Atom 0 (MAP FST (Varpairs 2))))
                               (MAP (\(s,t). Not (s === t))
                               (Varpairs 2)))) DELETE
                               Atom 0 (MAP SND (Varpairs 2))) =
                              {V 2 === V 0, V 2 === V 3, V 0 === V 1} [264] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXTENSION;
  set_of_list;
  IN_SET_OF_LIST;
  MAP;
  MEM_MAP;
  IN_IMAGE;
  IN_DELETE;
  IN_INSERT;
  NOT_IN_EMPTY]),3,5,256,255,254,253,252,263;
                              IMAGE ~~
                              (cl DELETE Atom 0 (MAP SND (Varpairs 2))) =
                              {V 2 === V 0, V 2 === V 3, V 0 === V 1} [265]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "cl"),3,5,256,255,254,253,252,264;
                              (!s t.
                                   s === t =
                                   termsubst i (V 2) ===
                                   termsubst i (V 0)
                                   ==> E |-
                                       termsubst i (V 2) ===
                                       termsubst i (V 0)) /\
                              (!s t.
                                   s === t =
                                   termsubst i (V 2) ===
                                   termsubst i (V 3)
                                   ==> E |-
                                       termsubst i (V 2) ===
                                       termsubst i (V 3)) /\
                              (!s t.
                                   s === t =
                                   termsubst i (V 0) ===
                                   termsubst i (V 1)
                                   ==> E |-
                                       termsubst i (V 0) ===
                                       termsubst i (V 1))
                              ==> E |-
                                  termsubst i (V 3) ===
                                  termsubst i (V 1) [266]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [provable_RULES; FORMSUBST_EQ]),3,5,256,255,254,253,252;
                              (!s t.
                                   s === t =
                                   termsubst i (V 2) ===
                                   termsubst i (V 0)
                                   ==> E |- s === t) /\
                              (!s t.
                                   s === t =
                                   termsubst i (V 2) ===
                                   termsubst i (V 3)
                                   ==> E |- s === t) /\
                              (!s t.
                                   s === t =
                                   termsubst i (V 0) ===
                                   termsubst i (V 1)
                                   ==> E |- s === t)
                              ==> E |-
                                  termsubst i (V 3) ===
                                  termsubst i (V 1) [267]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM]),3,5,256,255,254,253,252,266;
                              (!s t.
                                   termsubst i (V 2) ===
                                   termsubst i (V 0) =
                                   s === t
                                   ==> E |- s === t) /\
                              (!s t.
                                   termsubst i (V 2) ===
                                   termsubst i (V 3) =
                                   s === t
                                   ==> E |- s === t) /\
                              (!s t.
                                   termsubst i (V 0) ===
                                   termsubst i (V 1) =
                                   s === t
                                   ==> E |- s === t)
                              ==> E |-
                                  termsubst i (V 3) ===
                                  termsubst i (V 1) [268]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),3,5,256,255,254,253,252,267;
                              (!s t.
                                   formsubst i (V 2 === V 0) = s === t
                                   ==> E |- s === t) /\
                              (!s t.
                                   formsubst i (V 2 === V 3) = s === t
                                   ==> E |- s === t) /\
                              (!s t.
                                   formsubst i (V 0 === V 1) = s === t
                                   ==> E |- s === t)
                              ==> E |-
                                  termsubst i (V 3) ===
                                  termsubst i (V 1) [269]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_EQ]),3,5,256,255,254,253,252,268;
                              ((!s t.
                                   formsubst i (V 2 === V 0) = s === t
                                   ==> E |- s === t) /\
                              (!s t.
                                   formsubst i (V 2 === V 3) = s === t
                                   ==> E |- s === t) /\
                              (!s t.
                                   formsubst i (V 0 === V 1) = s === t
                                   ==> E |- s === t)
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [270]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM Equal_DEF]),3,5,256,255,254,253,252,269;
                              ((!x.
                                   (x = V 2 === V 0
                                    ==> (!s t.
                                             formsubst i (V 2 === V 0) =
                                             s === t
                                             ==> E |- s === t)) /\
                                   (x = V 2 === V 3
                                    ==> (!s t.
                                             formsubst i (V 2 === V 3) =
                                             s === t
                                             ==> E |- s === t)) /\
                                   (x = V 0 === V 1
                                    ==> (!s t.
                                             formsubst i (V 0 === V 1) =
                                             s === t
                                             ==> E |- s === t)))
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [271]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM; LEFT_FORALL_IMP_THM; EXISTS_REFL]),3,5,256,255,254,253,252,270;
                              ((!x.
                                   (x = V 2 === V 0
                                    ==> ((\p.
                                              !s t.
                                                  p = s === t
                                                  ==> E |- s === t) o
                                         formsubst i)
                                        x) /\
                                   (x = V 2 === V 3
                                    ==> ((\p.
                                              !s t.
                                                  p = s === t
                                                  ==> E |- s === t) o
                                         formsubst i)
                                        x) /\
                                   (x = V 0 === V 1
                                    ==> ((\p.
                                              !s t.
                                                  p = s === t
                                                  ==> E |- s === t) o
                                         formsubst i)
                                        x))
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [272]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [o_THM]),3,5,256,255,254,253,252,271;
                              ((!x.
                                   x = V 2 === V 0 \/
                                   x = V 2 === V 3 \/
                                   x = V 0 === V 1
                                   ==> ((\p.
                                             !s t.
                                                 p = s === t
                                                 ==> E |- s === t) o
                                        formsubst i)
                                       x)
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [273]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),3,5,256,255,254,253,252,272;
                              ((!x.
                                   x IN
                                   {V 2 === V 0, V 2 === V 3,
                                    V 0 === V 1}
                                   ==> ((\p.
                                             !s t.
                                                 p = s === t
                                                 ==> E |- s === t) o
                                        formsubst i)
                                       x)
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [274]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),3,5,256,255,254,253,252,273;
                              ((!x.
                                   x IN
                                   IMAGE ~~
                                   (cl DELETE
                                    Atom 0 (MAP SND (Varpairs 2)))
                                   ==> ((\p.
                                             !s t.
                                                 p = s === t
                                                 ==> E |- s === t) o
                                        formsubst i)
                                       x)
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [275] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "IMAGE (~~) (cl DELETE (Atom 0 (MAP SND (Varpairs 2)))) =\n       {(V 2 === V 0), (V 2 === V 3), (V 0 === V 1)}")
  SUBST1_TAC),3,5,256,255,254,253,252,265,274;
                              ((!x.
                                   x IN set_of_list (hypotheses cl)
                                   ==> ((\p.
                                             !s t.
                                                 p = s === t
                                                 ==> E |- s === t) o
                                        formsubst i)
                                       x)
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [276]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HYPOTHESES_CONCLUSION]),3,5,256,255,254,253,252,275;
                              ((!x.
                                   MEM x (hypotheses cl)
                                   ==> ((\p.
                                             !s t.
                                                 p = s === t
                                                 ==> E |- s === t) o
                                        formsubst i)
                                       x)
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [277]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IN_SET_OF_LIST]),3,5,256,255,254,253,252,276;
                              (ALL
                              ((\p. !s t. p = s === t ==> E |- s === t) o
                               formsubst i)
                              (hypotheses cl)
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [278]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,5,256,255,254,253,252,277;
                              (ALL
                              (\p. !s t. p = s === t ==> E |- s === t)
                              (MAP (formsubst i) (hypotheses cl))
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [279]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),3,5,256,255,254,253,252,278;
                              (LENGTH ns =
                              LENGTH
                              (MAP (formsubst i) (hypotheses cl)) /\
                              ALL
                              (\p. !s t. p = s === t ==> E |- s === t)
                              (MAP (formsubst i) (hypotheses cl))
                              ==> E |-
                                  Atom 0
                                  [termsubst i (V 3); termsubst i (V 1)]) [280]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),3,5,256,255,254,253,252,279;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ALL2_TRIV]))),3,5,93,256,255,254,253,252,280;
                            (termsubst i (V 3) = si /\
                            termsubst i (V 1) = ti
                            ==> E |- Atom 0 [si; ti]) [281]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) SUBST_ALL_TAC SYM))),3,5,93,250,249,248,247,246,251;
                            (MAP (termsubst i)
                            (MAP SND
                            [V (SUC (SUC 0) * SUC 0),
                             V (SUC (SUC 0) * SUC 0 + SUC 0);
                             V (SUC (SUC 0) * 0),
                             V (SUC (SUC 0) * 0 + SUC 0)]) =
                            [si; ti]
                            ==> E |- Atom 0 [si; ti]) [282]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH; MAP; CONS_11]),3,5,93,250,249,248,247,246,281;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [Varpairs_DEF; num_CONV (parse_term "2"); num_CONV (parse_term "1")]),3,5,93,250,249,248,247,246,282;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC)),3,5,93,244,243,242,241,240,245;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "n = 2") SUBST_ALL_TAC),3,5,93,236,235,234,233,232,238,239;
                      (~(n = 2)
                      ==> p = 0 /\
                          MAP (termsubst i) (MAP SND (Varpairs n)) =
                          [si; ti]
                      ==> E |- Atom 0 [si; ti]) [283]
                      proof
                        assume ~(n = 2) [284];
                        (LENGTH
                        (MAP (termsubst i) (MAP SND (Varpairs n))) =
                        LENGTH [si; ti]
                        ==> E |- Atom 0 [si; ti]) [285]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH; LENGTH_MAP; LENGTH_VARPAIRS; ARITH]),3,5,93,236,235,234,233,232,284;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (AP_TERM (parse_term "LENGTH:(term)list->num"))) CONJUNCT2)),3,5,93,236,235,234,233,232,284,285;
                      (p = 0 /\
                      MAP (termsubst i) (MAP SND (Varpairs n)) =
                      [si; ti]
                      ==> E |- Atom 0 [si; ti]) [286]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 2")),3,5,93,236,235,234,233,232,237,283;
                      formsubst i (Atom p (MAP SND (Varpairs n))) =
                      si === ti
                      ==> E |- si === ti [287]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF; formsubst; form_INJ]),3,5,93,236,235,234,233,232,286;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ASSUME
     (parse_term "formsubst i (Atom p (MAP SND (Varpairs n))) = si === ti"))),3,5,93,236,235,234,233,232,287;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "conclusion cl = Atom p (MAP SND (Varpairs n))")
  (fun th -> then_ (SUBST_ALL_TAC th) (ASSUME_TAC th))),3,5,93,97,127,225,224,230,231;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),3,5,93,97,127,223;
                !p1 p2.
                    p1,p2 IN SND (language ((s === t) INSERT E)) /\
                    cl =
                    set_of_list
                    (CONS (Atom p1 (MAP SND (Varpairs p2)))
                    (CONS (Not (Atom p1 (MAP FST (Varpairs p2))))
                    (MAP (\(s,t). Not (s === t)) (Varpairs p2))))
                    ==> E |- si === ti [288]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "n:num"]),3,5,93,97,127,222;
                (?p1 p2.
                     p1,p2 IN SND (language ((s === t) INSERT E)) /\
                     cl =
                     set_of_list
                     (CONS (Atom p1 (MAP SND (Varpairs p2)))
                     (CONS (Not (Atom p1 (MAP FST (Varpairs p2))))
                     (MAP (\(s,t). Not (s === t)) (Varpairs p2)))))
                ==> E |- si === ti [289]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3,5,93,97,127,288;
                cl IN
                {Eqclause_Pred pa | pa IN
                                    SND (language ((s === t) INSERT E))}
                ==> E |- si === ti [290]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; EXISTS_PAIR_THM; Eqclause_Pred]),3,5,93,97,127,289;
                cl IN
                {Eqclause_Func fa | fa IN
                                    FST (language ((s === t) INSERT E))} \/
                cl IN
                {Eqclause_Pred pa | pa IN
                                    SND (language ((s === t) INSERT E))}
                ==> E |- si === ti [291]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),3,5,93,97,127,221,290;
                cl =
                {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} \/
                cl IN
                {Eqclause_Func fa | fa IN
                                    FST (language ((s === t) INSERT E))} \/
                cl IN
                {Eqclause_Pred pa | pa IN
                                    SND (language ((s === t) INSERT E))}
                ==> E |- si === ti [292]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC)),3,5,93,97,127,139,291;
                cl = {V 0 === V 0} \/
                cl =
                {Not (V 0 === V 1), Not (V 2 === V 1), V 0 === V 2} \/
                cl IN
                {Eqclause_Func fa | fa IN
                                    FST (language ((s === t) INSERT E))} \/
                cl IN
                {Eqclause_Pred pa | pa IN
                                    SND (language ((s === t) INSERT E))}
                ==> E |- si === ti [293]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC)),3,5,93,97,127,128,292;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [Eqclauses_DEF; IN_UNION; IN_INSERT; GSYM DISJ_ASSOC]),3,5,93,97,127,293;
              cl IN Eqclauses (language ((s === t) INSERT E))
              ==> E |- si === ti [294]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (fun th -> then_ (ASSUME_TAC (MATCH_MP EQCLAUSES_DEFINITE th)) (MP_TAC th))),3,5,93,97,126;
              cl IN {{e} | e IN E} \/
              cl IN Eqclauses (language ((s === t) INSERT E))
              ==> E |- si === ti [295]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),3,5,93,97,125,294;
              cl IN
              {{e} | e IN E} UNION
              Eqclauses (language ((s === t) INSERT E))
              ==> E |- si === ti [296]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_INSERT; GSYM DISJ_ASSOC]),3,5,93,97,295;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "cl IN {{e} | e IN E} UNION Eqclauses (language ((s === t) INSERT E))")),3,5,94,93,97,296;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),3,5,94,93,96;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "si:term"; parse_term "ti:term"]),3,5,94,93,95;
        cl IN
        {{e} | e IN E} UNION Eqclauses (language ((s === t) INSERT E)) /\
        ALL2 (\n p. !s t. p = s === t ==> E |- s === t) ns
        (MAP (formsubst i) (hypotheses cl))
        ==> (!s t.
                 formsubst i (conclusion cl) = s === t ==> E |- s === t) [297]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,5,92;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a /\\ c ==> d) ==> a /\\ b /\\ c ==> d"))),3,5,297;
      !cl i ns.
          cl IN
          {{e} | e IN E} UNION
          Eqclauses (language ((s === t) INSERT E)) /\
          (!x.
               i x IN
               terms
               (functions
               (IMAGE interp
               ({{e} | e IN E} UNION
                Eqclauses (language ((s === t) INSERT E)))))) /\
          ALL2 (\(n :num) p. !s t. p = s === t ==> E |- s === t) ns
          (MAP (formsubst i) (hypotheses cl))
          ==> (!s t.
                   formsubst i (conclusion cl) = s === t
                   ==> E |- s === t) [298] by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "cl:form->bool";
  parse_term "i:num->term";
  parse_term "ns:num list"]),3,5,91;
      !n p.
          ibackchain
          ({{e} | e IN E} UNION
           Eqclauses (language ((s === t) INSERT E)))
          n
          p
          ==> (!s t. p = s === t ==> E |- s === t) [299]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ibackchain_INDUCT),3,5,298;
      !n.
          (!p.
               ibackchain
               ({{e} | e IN E} UNION
                Eqclauses (language ((s === t) INSERT E)))
               n
               p
               ==> (!s t. p = s === t ==> E |- s === t))
          ==> ibackchain
              ({{e} | e IN E} UNION
               Eqclauses (language ((s === t) INSERT E)))
              n
              (s === t)
          ==> E |- s === t [300]
      proof
        let n be num;
        ibackchain
        ({{e} | e IN E} UNION
         Eqclauses (language ((s === t) INSERT E)))
        n
        (s === t)
        ==> (ibackchain
             ({{e} | e IN E} UNION
              Eqclauses (language ((s === t) INSERT E)))
             n
             (s === t)
             ==> (!s' t'. s === t = s' === t' ==> E |- s' === t'))
        ==> E |- s === t [301]
        proof
          assume ibackchain
                 ({{e} | e IN E} UNION
                  Eqclauses (language ((s === t) INSERT E)))
                 n
                 (s === t) [302];
          (!s' t'. s === t = s' === t' ==> E |- s' === t')
          ==> E |- s === t [303]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),3,5,302;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,302,303;
        (ibackchain
         ({{e} | e IN E} UNION
          Eqclauses (language ((s === t) INSERT E)))
         n
         (s === t)
         ==> (!s' t'. s === t = s' === t' ==> E |- s' === t'))
        ==> ibackchain
            ({{e} | e IN E} UNION
             Eqclauses (language ((s === t) INSERT E)))
            n
            (s === t)
        ==> E |- s === t [304]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),3,5,301;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s === t")))),3,5,304;
      (!n p.
           ibackchain
           ({{e} | e IN E} UNION
            Eqclauses (language ((s === t) INSERT E)))
           n
           p
           ==> (!s t. p = s === t ==> E |- s === t))
      ==> (!n.
               ibackchain
               ({{e} | e IN E} UNION
                Eqclauses (language ((s === t) INSERT E)))
               n
               (s === t)
               ==> E |- s === t) [305]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_FORALL),3,5,300;
      (!n p.
           ibackchain
           ({{e} | e IN E} UNION
            Eqclauses (language ((s === t) INSERT E)))
           n
           p
           ==> (!s t. p = s === t ==> E |- s === t))
      ==> (?n.
               ibackchain
               ({{e} | e IN E} UNION
                Eqclauses (language ((s === t) INSERT E)))
               n
               (s === t))
      ==> E |- s === t [306]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),3,5,305;
      (?n.
           ibackchain
           ({{e} | e IN E} UNION
            Eqclauses (language ((s === t) INSERT E)))
           n
           (s === t))
      ==> E |- s === t [307] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n p. ibackchain\n                ({{e} | e IN E} UNION Eqclauses (language ((s === t) INSERT E)))\n                n p\n          ==> !s t. (p = (s === t)) ==> E |- s === t")
  MP_TAC),3,5,299,306;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?n. ibackchain ({{e} | e IN E} UNION\n                    Eqclauses(language ((s === t) INSERT E)))\n                   n (s === t)")
  MP_TAC),3,5,90,307;
    (!M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language (Not (uclose (s === t)) INSERT E))
    M /\
    ~(Dom M = {}) /\
    M satisfies E /\
    M satisfies Eqaxioms (language (Not (uclose (s === t)) INSERT E))
    ==> M satisfies {s === t})
    ==> E |- s === t [308]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM FUNCTIONS_INSERT_NOT_UCLOSE; GSYM LANGUAGE_INSERT_NOT_UCLOSE]),3,4;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language (Not (uclose (s === t)) INSERT E))
    M /\
    ~(Dom M = {}) /\
    M satisfies
    E UNION Eqaxioms (language (Not (uclose (s === t)) INSERT E)) /\
    ~(M satisfies {s === t}))
    ==> E |- s === t [309]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SATISFIES_UNION; GSYM CONJ_ASSOC; GSYM lemma1]),3,308;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language (Not (uclose (s === t)) INSERT E))
    M /\
    ~(Dom M = {}) /\
    (~(Dom M = {})
    ==> M satisfies
     E UNION Eqaxioms (language (Not (uclose (s === t)) INSERT E)) /\
     ~(M satisfies {s === t})))
    ==> E |- s === t [310]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ b /\\ (b ==> c) <=> a /\\ b /\\ c")]),3,309;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language (Not (uclose (s === t)) INSERT E))
    M /\
    ~(Dom M = {}) /\
    (~(Dom M = {})
    ==> M satisfies
     Not (uclose (s === t)) INSERT
     (E UNION Eqaxioms (language (Not (uclose (s === t)) INSERT E)))))
    ==> E |- s === t [311]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM SATISFIES_NOT]),3,310;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language (Not (uclose (s === t)) INSERT E))
    M /\
    ~(Dom M = {}) /\
    (~(Dom M = {})
    ==> M satisfies
     Not (uclose (s === t)) INSERT E UNION
     Eqaxioms (language (Not (uclose (s === t)) INSERT E))))
    ==> E |- s === t [312]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [lemma2]),3,311;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language (Not (uclose (s === t)) INSERT E))
    M /\
    ~(Dom M = {}) /\
    M satisfies
    Not (uclose (s === t)) INSERT E UNION
    Eqaxioms (language (Not (uclose (s === t)) INSERT E)))
    ==> E |- s === t [313] by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c <=> a /\\ b /\\ (b ==> c)")]),3,312;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language (Not (uclose (s === t)) INSERT E))
    M /\
    ~(Dom M = {}) /\
    normal (functions (Not (uclose (s === t)) INSERT E)) M /\
    M satisfies Not (uclose (s === t)) INSERT E)
    ==> E |- s === t [314]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NORMAL_THM]),3,313;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language ((s === t) INSERT E))
    M /\
    ~(Dom M = {}) /\
    normal (functions ((s === t) INSERT E)) M /\
    M satisfies Not (uclose (s === t)) INSERT E)
    ==> E |- s === t [315]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [FUNCTIONS_INSERT_NOT_UCLOSE; LANGUAGE_INSERT_NOT_UCLOSE]),3,314;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language ((s === t) INSERT E))
    M /\
    ~(Dom M = {}) /\
    normal (functions ((s === t) INSERT E)) M /\
    (~(Dom M = {}) ==> M satisfies Not (uclose (s === t)) INSERT E))
    ==> E |- s === t [316]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ (b ==> d) <=> a /\\ b /\\ c /\\ d")]),3,315;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language ((s === t) INSERT E))
    M /\
    ~(Dom M = {}) /\
    normal (functions ((s === t) INSERT E)) M /\
    (~(Dom M = {}) ==> M satisfies E /\ ~(M satisfies {s === t})))
    ==> E |- s === t [317]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SATISFIES_NOT]),3,316;
    ~(?M.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language ((s === t) INSERT E))
    M /\
    ~(Dom M = {}) /\
    normal (functions ((s === t) INSERT E)) M /\
    M satisfies E /\
    ~(M satisfies {s === t}))
    ==> E |- s === t [318]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> a /\\ b /\\ c /\\ (b ==> d)")]),3,317;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [lemma1]),3,318;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let EQLOGIC_SOUND = Miz3_inline.prove
 (`!E s t. E |- s === t
           ==> !M:(A->bool)#(num->((A)list->A))#(num->((A)list->bool)).
                        normal UNIV (M) /\ interpretation (UNIV,UNIV) (M) /\
                        M satisfies E
                        ==> M satisfies {(s === t)}`,
  ("@binding:Logic/birkhoff.ml:1146:4:EQLOGIC_SOUND:0", {miz|!E s t.
    E |- s === t
    ==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         normal (:num#num) M /\
         interpretation ((:num#num),(:num#num)) M /\
         M satisfies E
         ==> M satisfies {s === t}) [1]
proof
  let E be form->bool;
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   normal (:num#num) M /\
   interpretation ((:num#num),(:num#num)) M /\
   (!v p. valuation M v /\ p IN E ==> holds M v p)
   ==> (!a.
            E |- a
            ==> (!s t.
                     a = s === t
                     ==> (!v. valuation M v ==> holds M v (s === t))))) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    (!v p. valuation M v /\ p IN E ==> holds M v p)
    ==> interpretation ((:num#num),(:num#num)) M
    ==> (!s t v.
    valuation M v
    ==> holds M v (s === t) = termval M v s = termval M v t)
    ==> (!a.
    E |- a
    ==> (!s t.
            a = s === t ==> (!v. valuation M v ==> holds M v (s === t)))) [3]
    proof
      assume !v p. valuation M v /\ p IN E ==> holds M v p [4];
      assume interpretation ((:num#num),(:num#num)) M [5];
      assume !s t v.
                 valuation M v
                 ==> holds M v (s === t) =
                     termval M v s =
                     termval M v t [6];
      !s t.
          s === t IN E
          ==> (!v. valuation M v ==> termval M v s = termval M v t) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),6,5,4;
      !a b v f.
          valuation M v
          ==> ALL2
              (\l r.
                   !v. valuation M v ==> termval M v l = termval M v r)
              a
              b
          ==> termval M v (Fn f a) = termval M v (Fn f b) [8]
      proof
        let a b be (term)list;
        let v be num->A;
        let f be num;
        assume valuation M v [9];
        assume ALL2
               (\l r.
                    !v. valuation M v ==> termval M v l = termval M v r)
               a
               b [10];
        !x y.
            (\l r. !v. valuation M v ==> termval M v l = termval M v r)
            x
            y
            ==> (\x y. termval M v x = termval M v y) x y [11]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [])),6,5,4,9;
        ALL2
        (\l r. !v. valuation M v ==> termval M v l = termval M v r)
        a
        b
        ==> ALL2 (\x y. termval M v x = termval M v y) a b [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_ALL2),6,5,4,9,11;
        ALL2 (\x y. termval M v x = termval M v y) a b [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "ALL2 (\\l r. !v:num->A. valuation M v\n                             ==> (termval M v l = termval M v r)) a b")),6,5,4,10,9,12;
        MAP (termval M v) a = MAP (termval M v) b [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ_ALL2),6,5,4,10,9,13;
        Fun M f (MAP (termval M v) a) = Fun M f (MAP (termval M v) b) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,10,9,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),6,5,4,10,9,15;
      !f a b.
          ALL2
          (\l r. !v. valuation M v ==> termval M v l = termval M v r)
          a
          b
          ==> (!v.
                   valuation M v
                   ==> termval M v (Fn f a) = termval M v (Fn f b)) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,8;
      !i s t.
          (!v. valuation M v ==> termval M v s = termval M v t)
          ==> (!s' t'.
                   formsubst i (s === t) = s' === t'
                   ==> (!v.
                            valuation M v
                            ==> termval M v s' = termval M v t')) [17]
      proof
        let i be num->term;
        let s t be term;
        (!v. valuation M v ==> termval M v s = termval M v t)
        ==> (!s' t'.
                 formsubst i (s === t) = s' === t'
                 ==> (!v.
                          valuation M v
                          ==> termval M v s' = termval M v t')) [18]
        proof
          assume !v. valuation M v ==> termval M v s = termval M v t [19];
          !s' t'.
              termsubst i s = s' /\ termsubst i t = t'
              ==> (!v.
                       valuation M v
                       ==> termval M v s' = termval M v t') [20]
          proof
            let s' t' be term;
            !v.
                valuation M v
                ==> termval M (termval M v o i) s =
                    termval M (termval M v o i) t [21]
            proof
              let v be num->A;
              valuation M v
              ==> termval M (termval M v o i) s =
                  termval M (termval M v o i) t [22]
              proof
                assume valuation M v [23];
                !x. termval M v (i x) IN Dom M [24]
                proof
                  let x be num;
                  functions_term (i x) SUBSET (:num#num) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [SUBSET_UNIV]),6,5,4,19,23;
                  interpretation (functions_term (i x),(:num#num)) M [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th -> then_ (MP_TAC th) (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE))),6,5,4,19,23,25;
                  interpretation (functions_term (i x),(:num#num)) M /\
                  valuation M v [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,19,23,26;
                  ?any.
                      interpretation (functions_term (i x),any) M /\
                      valuation M v [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "UNIV:(num#num)->bool")),6,5,4,19,23,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),6,5,4,19,23,28;
                valuation M (termval M v o i) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; valuation]),6,5,4,19,23,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),6,5,4,19,23,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,19,22;
            !v.
                valuation M v
                ==> termval M v (termsubst i s) =
                    termval M v (termsubst i t) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TERMVAL_TERMSUBST]),6,5,4,19,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) SUBST_ALL_TAC SYM))),6,5,4,19,30;
          !s' t'.
              termsubst i s === termsubst i t = s' === t'
              ==> (!v.
                       valuation M v
                       ==> termval M v s' = termval M v t') [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF; form_INJ; CONS_11]),6,5,4,19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_EQ]),6,5,4,19,31;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),6,5,4,18;
      !s t i.
          (!v. valuation M v ==> termval M v s = termval M v t)
          ==> (!s' t'.
                   formsubst i (s === t) = s' === t'
                   ==> (!v.
                            valuation M v
                            ==> termval M v s' = termval M v t')) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),6,5,4,17;
      (!s t.
           s === t IN E
           ==> (!v. valuation M v ==> termval M v s = termval M v t)) /\
      (!f a b.
           ALL2
           (\l r. !v. valuation M v ==> termval M v l = termval M v r)
           a
           b
           ==> (!v.
                    valuation M v
                    ==> termval M v (Fn f a) = termval M v (Fn f b))) /\
      (!s t i.
           (!v. valuation M v ==> termval M v s = termval M v t)
           ==> (!s' t'.
                    formsubst i (s === t) = s' === t'
                    ==> (!v.
                             valuation M v
                             ==> termval M v s' = termval M v t'))) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),6,5,4,7,16,32;
      (!s t.
           s === t IN E ==> (!v. valuation M v ==> holds M v (s === t))) /\
      (!t v. valuation M v ==> holds M v (t === t)) /\
      (!s t.
           (!v. valuation M v ==> holds M v (s === t))
           ==> (!v. valuation M v ==> holds M v (t === s))) /\
      (!s t u.
           (!v. valuation M v ==> holds M v (s === t)) /\
           (!v. valuation M v ==> holds M v (t === u))
           ==> (!v. valuation M v ==> holds M v (s === u))) /\
      (!f a b.
           ALL2 (\l r. !v. valuation M v ==> holds M v (l === r)) a b
           ==> (!v. valuation M v ==> holds M v (Fn f a === Fn f b))) /\
      (!s t i.
           (!v. valuation M v ==> holds M v (s === t))
           ==> (!s' t'.
                    formsubst i (s === t) = s' === t'
                    ==> (!v. valuation M v ==> holds M v (s' === t')))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC []),6,5,4,33;
      (!s t.
           s === t IN E
           ==> (!s' t'.
                    s === t = s' === t'
                    ==> (!v. valuation M v ==> holds M v (s' === t')))) /\
      (!t s t'.
           t === t = s === t'
           ==> (!v. valuation M v ==> holds M v (s === t'))) /\
      (!s t.
           (!s' t'.
                s === t = s' === t'
                ==> (!v. valuation M v ==> holds M v (s' === t')))
           ==> (!s' t'.
                    t === s = s' === t'
                    ==> (!v. valuation M v ==> holds M v (s' === t')))) /\
      (!s t u.
           (!s' t'.
                s === t = s' === t'
                ==> (!v. valuation M v ==> holds M v (s' === t'))) /\
           (!s t'.
                t === u = s === t'
                ==> (!v. valuation M v ==> holds M v (s === t')))
           ==> (!s' t.
                    s === u = s' === t
                    ==> (!v. valuation M v ==> holds M v (s' === t)))) /\
      (!f a b.
           ALL2
           (\l r.
                !s t.
                    l === r = s === t
                    ==> (!v. valuation M v ==> holds M v (s === t)))
           a
           b
           ==> (!s t.
                    Fn f a === Fn f b = s === t
                    ==> (!v. valuation M v ==> holds M v (s === t)))) /\
      (!s t i.
           (!s' t'.
                s === t = s' === t'
                ==> (!v. valuation M v ==> holds M v (s' === t')))
           ==> (!s' t'.
                    formsubst i (s === t) = s' === t'
                    ==> (!v. valuation M v ==> holds M v (s' === t')))) [35] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [EQUAL_INJ_ALT;
  LEFT_FORALL_IMP_THM;
  RIGHT_EXISTS_AND_THM;
  LEFT_EXISTS_AND_THM;
  EXISTS_REFL]),6,5,4,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC provable_INDUCT),6,5,4,35;
    (!s t v.
    valuation M v ==> holds M v (s === t) = termval M v s = termval M v t) /\
    interpretation ((:num#num),(:num#num)) M /\
    (!v p. valuation M v /\ p IN E ==> holds M v p)
    ==> (!a.
    E |- a
    ==> (!s t.
            a = s === t ==> (!v. valuation M v ==> holds M v (s === t)))) [36]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [normal; satisfies; TERMS_UNIV; IN_UNIV]),36;
  !s t.
      E |- s === t
      ==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           normal (:num#num) M /\
           interpretation ((:num#num),(:num#num)) M /\
           (!v p. valuation M v /\ p IN E ==> holds M v p)
           ==> (!v. valuation M v ==> holds M v (s === t))) [37] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!M:(A->bool)#(num->((A)list->A))#(num->((A)list->bool)).\n        normal UNIV (M) /\\ interpretation (UNIV,UNIV) (M) /\\\n        (!v p. valuation M v /\\ p IN E ==> holds M v p)\n        ==> !a. E |- a\n                ==> !s t. (a = (s === t))\n                          ==> !v. valuation M v ==> holds M v (s === t)")
  (fun th -> MESON_TAC [th])),2;
  !s t.
      E |- s === t
      ==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           normal (:num#num) M /\
           interpretation ((:num#num),(:num#num)) M /\
           (!v p. valuation M v /\ p IN E ==> holds M v p)
           ==> (!v p.
                    valuation M v /\ p = s === t
                    ==> holds M v (s === t))) [38]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM; EXISTS_REFL]),37;
  !s t.
      E |- s === t
      ==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           normal (:num#num) M /\
           interpretation ((:num#num),(:num#num)) M /\
           (!v p. valuation M v /\ p IN E ==> holds M v p)
           ==> (!v p. valuation M v /\ p IN {s === t} ==> holds M v p)) [39]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [IN_INSERT; NOT_IN_EMPTY]),38;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies]),39;
|miz}));;

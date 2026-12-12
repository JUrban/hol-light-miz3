(* ========================================================================= *)
(* Conversion to prenex form.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Quantifier-free formulas.                                                 *)
(* ------------------------------------------------------------------------- *)

let qfree = new_recursive_definition form_RECURSION
  `(qfree False <=> T) /\
   (qfree (Atom n l) <=> T) /\
   (qfree (p --> q) <=> qfree p /\ qfree q) /\
   (qfree (!!x p) <=> F)`;;

let QFREE = Miz3_inline.prove
 (`(qfree False <=> T) /\
   (qfree True <=> T) /\
   (!a l. qfree (Atom a l) <=> T) /\
   (!p. qfree (Not p) <=> qfree p) /\
   (!p q. qfree (p || q) <=> qfree p /\ qfree q) /\
   (!p q. qfree (p && q) <=> qfree p /\ qfree q) /\
   (!p q. qfree (p --> q) <=> qfree p /\ qfree q) /\
   (!p q. qfree (p <-> q) <=> qfree p /\ qfree q) /\
   (!x p. qfree (!! x p) <=> F) /\
   (!x p. qfree (?? x p) <=> F)`,
  ("@binding:Logic/prenex.ml:15:4:QFREE:0", {miz|(qfree False <=> true) /\
(qfree True <=> true) /\
(forall a l. qfree (Atom a l) <=> true) /\
(forall p. qfree (Not p) <=> qfree p) /\
(forall p q. qfree (p || q) <=> qfree p /\ qfree q) /\
(forall p q. qfree (p && q) <=> qfree p /\ qfree q) /\
(forall p q. qfree (p --> q) <=> qfree p /\ qfree q) /\
(forall p q. qfree (p <-> q) <=> qfree p /\ qfree q) /\
(forall x p. qfree (!! x p) <=> false) /\
(forall x p. qfree (?? x p) <=> false) by REWRITE_TAC
  [Not_DEF; True_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; qfree; CONJ_ACI];
|miz}));;

let QFREE_FORMSUBST = Miz3_inline.prove
 (`!p v. qfree (formsubst v p) <=> qfree p`,
  ("@binding:Logic/prenex.ml:29:4:QFREE_FORMSUBST:0", {miz|forall p v. qfree (formsubst v p) <=> qfree p
proof
  forall a0 a1.
      (forall v. qfree (formsubst v a0) <=> qfree a0) /\
      (forall v. qfree (formsubst v a1) <=> qfree a1)
      ==> (forall v.
               qfree (formsubst v a0) /\ qfree (formsubst v a1) <=>
               qfree a0 /\ qfree a1) [sufficient2]
  proof
    let a0 a1 be form;
    assume (forall v. qfree (formsubst v a0) <=> qfree a0) /\
    (forall v. qfree (formsubst v a1) <=> qfree a1) [hyp];
    let v be num->term;
  qed by ASM_REWRITE_TAC [], hyp;
  (forall v. qfree (formsubst v False) <=> qfree False) /\
  (forall a0 a1 v.
       qfree (formsubst v (Atom a0 a1)) <=> qfree (Atom a0 a1)) /\
  (forall a0 a1.
       (forall v. qfree (formsubst v a0) <=> qfree a0) /\
       (forall v. qfree (formsubst v a1) <=> qfree a1)
       ==> (forall v.
                qfree (formsubst v (a0 --> a1)) <=> qfree (a0 --> a1))) /\
  (forall a0 a1.
       (forall v. qfree (formsubst v a1) <=> qfree a1)
       ==> (forall v.
                qfree (formsubst v (!! a0 a1)) <=> qfree (!! a0 a1))) [sufficient] by ASM_REWRITE_TAC [formsubst; qfree; LET_DEF; LET_END_DEF], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let QFREE_BV_EMPTY = Miz3_inline.prove
 (`!p. qfree(p) <=> (BV(p) = EMPTY)`,
  ("@binding:Logic/prenex.ml:35:4:QFREE_BV_EMPTY:0", {miz|!p. qfree p = BV p = {} [1]
proof
  !a0 a1.
      qfree a1 = BV a1 = {}
      ==> qfree a0 = BV a0 = {}
      ==> (qfree a0 /\ qfree a1) = BV a0 UNION BV a1 = {} [2]
  proof
    let a0 a1 be form;
    assume qfree a1 = BV a1 = {} [3];
    assume qfree a0 = BV a0 = {} [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EMPTY_UNION]),4,3;
  !a0 a1. a0 INSERT BV a1 = {} ==> qfree a1 = BV a1 = {} ==> F [5]
  proof
    let a0 be num;
    let a1 be form;
    assume a0 INSERT BV a1 = {} [6];
    assume qfree a1 = BV a1 = {} [7];
    (!x. ~(x = a0 \/ x IN BV a1)) ==> qfree a1 = (!x. ~(x IN BV a1)) ==> F [8]
    proof
      assume !x. ~(x = a0 \/ x IN BV a1) [9];
      assume qfree a1 = (!x. ~(x IN BV a1)) [10];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),10,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_INSERT; NOT_IN_EMPTY])),7,6,8;
  (!a0 a1.
       qfree a0 = BV a0 = {} /\ qfree a1 = BV a1 = {}
       ==> (qfree a0 /\ qfree a1) = BV a0 UNION BV a1 = {}) /\
  (!a0 a1. qfree a1 = BV a1 = {} ==> ~(a0 INSERT BV a1 = {})) [11]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
  qfree False = BV False = {} /\
  (!a0 a1. qfree (Atom a0 a1) = BV (Atom a0 a1) = {}) /\
  (!a0 a1.
       qfree a0 = BV a0 = {} /\ qfree a1 = BV a1 = {}
       ==> qfree (a0 --> a1) = BV (a0 --> a1) = {}) /\
  (!a0 a1.
       qfree a1 = BV a1 = {} ==> qfree (!! a0 a1) = BV (!! a0 a1) = {}) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [qfree; BV]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),12;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Prenex and prenex universal formulas.                                     *)
(* ------------------------------------------------------------------------- *)

let prenex_RULES,prenex_INDUCT,prenex_CASES = new_inductive_definition
  `(!p. qfree p ==> prenex p) /\
   (!x p. prenex p ==> prenex (!!x p)) /\
   (!x p. prenex p ==> prenex (??x p))`;;

let universal_RULES,universal_INDUCT,universal_CASES =
  new_inductive_definition
  `(!p. qfree p ==> universal p) /\
   (!x p. universal p ==> universal (!!x p))`;;

let prenex_INDUCT_NOT = Miz3_inline.prove
 (`!P. (!p. qfree p ==> P p) /\
       (!x p. P p ==> P (!! x p)) /\
       (!x p. P p ==> P (Not p))
       ==> !a. prenex a ==> P a`,
  ("@binding:Logic/prenex.ml:56:4:prenex_INDUCT_NOT:0", {miz|!P. ((forall p. qfree p ==> P p) /\
(forall x p. P p ==> P (!! x p)) /\
(forall (x :?190030) p. P p ==> P (Not p))
==> (forall a. prenex a ==> P a))
proof
  let P be form->bool;
  assume (forall p. qfree p ==> P p) /\
  (forall x p. P p ==> P (!! x p)) /\
  (forall (x :?190030) p. P p ==> P (Not p)) [hyp];
  (forall p. qfree p ==> P p) /\
  (forall x p. P p ==> P (!! x p)) /\
  (forall x p. P p ==> P (?? x p)) [sufficient] by (REWRITE_TAC [Exists_DEF] THEN ASM_MESON_TAC []), hyp;
qed by MATCH_MP_TAC prenex_INDUCT, sufficient;
|miz}));;

let PRENEX = Miz3_inline.prove
 (`(prenex False <=> T) /\
   (prenex True <=> T) /\
   (!a l. prenex (Atom a l) <=> T) /\
   (!p. prenex (Not p) <=> qfree p \/ (?q x. (Not p = ??x q) /\ prenex q)) /\
   (!p q. prenex (p || q) <=> qfree p /\ qfree q) /\
   (!p q. prenex (p && q) <=> qfree p /\ qfree q) /\
   (!p q. prenex (p --> q) <=> qfree p /\ qfree q \/
                             (?r x. (p --> q = ??x r) /\ prenex r)) /\
   (!p q. prenex (p <-> q) <=> qfree p /\ qfree q) /\
   (!x p. prenex (!! x p) <=> prenex p) /\
   (!x p. prenex (?? x p) <=> prenex p)`,
  ("@binding:Logic/prenex.ml:64:4:PRENEX:0", {miz|(prenex False <=> true) /\
(prenex True <=> true) /\
(forall a l. prenex (Atom a l) <=> true) /\
(forall p.
     prenex (Not p) <=>
     qfree p \/ (exists q x. Not p = ?? x q /\ prenex q)) /\
(forall p q. prenex (p || q) <=> qfree p /\ qfree q) /\
(forall p q. prenex (p && q) <=> qfree p /\ qfree q) /\
(forall p q.
     prenex (p --> q) <=>
     qfree p /\ qfree q \/ (exists r x. p --> q = ?? x r /\ prenex r)) /\
(forall p q. prenex (p <-> q) <=> qfree p /\ qfree q) /\
(forall x p. prenex (!! x p) <=> prenex p) /\
(forall x p. prenex (?? x p) <=> prenex p)
proof
  prenex False <=> true [branch]
  proof
    qfree False \/
    (exists x p. False = !! x p /\ prenex p) \/
    (exists x p. False = ?? x p /\ prenex p) <=>
    true [sufficient] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
  qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient;
  prenex True <=> true [branch2]
  proof
    qfree True \/
    (exists x p. True = !! x p /\ prenex p) \/
    (exists x p. True = ?? x p /\ prenex p) <=>
    true [sufficient2] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
  qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient2;
  now [branch3]
    let a be num;
    let l be (term)list;
    thus prenex (Atom a l) <=> true
    proof
      qfree (Atom a l) \/
      (exists x p. Atom a l = !! x p /\ prenex p) \/
      (exists x p. Atom a l = ?? x p /\ prenex p) <=>
      true [sufficient3] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
    qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient3;
  end;
  now [branch4]
    let p be form;
    thus prenex (Not p) <=> qfree p \/ (exists q x. Not p = ?? x q /\ prenex q)
    proof
      qfree (p --> False) \/
      (exists x p'. p --> False = !! x p' /\ prenex p') \/
      (exists x p'. p --> False = !! x (p' --> False) --> False /\ prenex p') <=>
      qfree p \/
      (exists q x. p --> False = !! x (q --> False) --> False /\ prenex q) [sufficient5] by (REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI] THEN MESON_TAC []);
      qfree (Not p) \/
      (exists x p'. Not p = !! x p' /\ prenex p') \/
      (exists x p'. Not p = ?? x p' /\ prenex p') <=>
      qfree p \/ (exists q x. Not p = ?? x q /\ prenex q) [sufficient4] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF], sufficient5;
    qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient4;
  end;
  now [branch5]
    let p q be form;
    thus prenex (p || q) <=> qfree p /\ qfree q
    proof
      qfree (p || q) \/
      (exists x p'. p || q = !! x p' /\ prenex p') \/
      (exists x p'. p || q = ?? x p' /\ prenex p') <=>
      qfree p /\ qfree q [sufficient6] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
    qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient6;
  end;
  now [branch6]
    let p q be form;
    thus prenex (p && q) <=> qfree p /\ qfree q
    proof
      qfree (p && q) \/
      (exists x p'. p && q = !! x p' /\ prenex p') \/
      (exists x p'. p && q = ?? x p' /\ prenex p') <=>
      qfree p /\ qfree q [sufficient7] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
    qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient7;
  end;
  now [branch7]
    let p q be form;
    thus prenex (p --> q) <=>
    qfree p /\ qfree q \/ (exists r x. p --> q = ?? x r /\ prenex r)
    proof
      qfree (p --> q) \/
      (exists x p'. p --> q = !! x p' /\ prenex p') \/
      (exists x p'. p --> q = !! x (p' --> False) --> False /\ prenex p') <=>
      qfree p /\ qfree q \/
      (exists r x. p --> q = !! x (r --> False) --> False /\ prenex r) [sufficient9] by (REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI] THEN MESON_TAC []);
      qfree (p --> q) \/
      (exists x p'. p --> q = !! x p' /\ prenex p') \/
      (exists x p'. p --> q = ?? x p' /\ prenex p') <=>
      qfree p /\ qfree q \/ (exists r x. p --> q = ?? x r /\ prenex r) [sufficient8] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF], sufficient9;
    qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient8;
  end;
  now [branch8]
    let p q be form;
    thus prenex (p <-> q) <=> qfree p /\ qfree q
    proof
      qfree (p <-> q) \/
      (exists x p'. (p <-> q) = !! x p' /\ prenex p') \/
      (exists x p'. (p <-> q) = ?? x p' /\ prenex p') <=>
      qfree p /\ qfree q [sufficient10] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
    qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient10;
  end;
  now [branch9]
    let x be num;
    let p be form;
    thus prenex (!! x p) <=> prenex p
    proof
      qfree (!! x p) \/
      (exists x' p'. !! x p = !! x' p' /\ prenex p') \/
      (exists x' p'. !! x p = !! x' (p' --> False) --> False /\ prenex p') <=>
      prenex p [sufficient12] by (REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI] THEN MESON_TAC []);
      qfree (!! x p) \/
      (exists x' p'. !! x p = !! x' p' /\ prenex p') \/
      (exists x' p'. !! x p = ?? x' p' /\ prenex p') <=>
      prenex p [sufficient11] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF], sufficient12;
    qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient11;
  end;
  now [branch10]
    let x be num;
    let p be form;
    thus prenex (?? x p) <=> prenex p
    proof
      qfree (!! x (p --> False) --> False) \/
      (exists x' p'. !! x (p --> False) --> False = !! x' p' /\ prenex p') \/
      (exists x' p'.
           !! x (p --> False) --> False = !! x' (p' --> False) --> False /\
           prenex p') <=>
      prenex p [sufficient14] by (REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI] THEN MESON_TAC []);
      qfree (?? x p) \/
      (exists x' p'. ?? x p = !! x' p' /\ prenex p') \/
      (exists x' p'. ?? x p = ?? x' p' /\ prenex p') <=>
      prenex p [sufficient13] by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF], sufficient14;
    qed by GEN_REWRITE_TAC LAND_CONV [prenex_CASES], sufficient13;
  end;
qed by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10;
|miz}));;

let FORMSUBST_STRUCTURE_LEMMA = Miz3_inline.prove
 (`!p i. ((formsubst i p = False) <=> (p = False)) /\
         ((?a l. formsubst i p = Atom a l) <=> (?a l. p = Atom a l)) /\
         ((?q r. formsubst i p = q --> r) <=> (?q r. p = q --> r)) /\
         ((?x q. formsubst i p = !!x q) <=> (?x q. p = !!x q))`,
  ("@binding:Logic/prenex.ml:81:4:FORMSUBST_STRUCTURE_LEMMA:0", {miz|!p i. ((formsubst i p = False <=> p = False) /\
((exists a l. formsubst i p = Atom a l) <=> (exists a l. p = Atom a l)) /\
((exists q r. formsubst i p = q --> r) <=> (exists q r. p = q --> r)) /\
((exists x q. formsubst i p = !! x q) <=> (exists x q. p = !! x q)))
proof
  now [branch]
    let i be num->term;
    let a0 be num;
    let a1 be (term)list;
    thus (exists a l. a0 = a /\ MAP (termsubst i) a1 = l) <=>
    (exists a l. a0 = a /\ a1 = l) by MESON_TAC [];
  end;
  now [branch2]
    let i be num->term;
    let a0 a1 be form;
    assume forall i.
        (formsubst i a0 = False <=> a0 = False) /\
        ((exists a l. formsubst i a0 = Atom a l) <=>
         (exists a l. a0 = Atom a l)) /\
        ((exists q r. formsubst i a0 = q --> r) <=>
         (exists q r. a0 = q --> r)) /\
        ((exists x q. formsubst i a0 = !! x q) <=>
         (exists x q. a0 = !! x q)) [hyp];
    assume forall i.
        (formsubst i a1 = False <=> a1 = False) /\
        ((exists a l. formsubst i a1 = Atom a l) <=>
         (exists a l. a1 = Atom a l)) /\
        ((exists q r. formsubst i a1 = q --> r) <=>
         (exists q r. a1 = q --> r)) /\
        ((exists x q. formsubst i a1 = !! x q) <=>
         (exists x q. a1 = !! x q)) [hyp2];
    thus (exists q r. formsubst i a0 = q /\ formsubst i a1 = r) <=>
    (exists q r. a0 = q /\ a1 = r) by MESON_TAC [], hyp, hyp2;
  end;
  now [branch3]
    let i be num->term;
    let a0 be num;
    let a1 be form;
    assume forall i.
        (formsubst i a1 = False <=> a1 = False) /\
        ((exists a l. formsubst i a1 = Atom a l) <=>
         (exists a l. a1 = Atom a l)) /\
        ((exists q r. formsubst i a1 = q --> r) <=>
         (exists q r. a1 = q --> r)) /\
        ((exists x q. formsubst i a1 = !! x q) <=>
         (exists x q. a1 = !! x q)) [hyp3];
    thus (exists x q.
         (if exists y.
                 y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
          then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
          else a0) =
         x /\
         formsubst
         (valmod
          (a0,
           V
           (if exists y.
                   y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
            then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
            else a0))
         i)
         a1 =
         q) <=>
    (exists x q. a0 = x /\ a1 = q) by MESON_TAC [], hyp3;
  end;
  (forall a0 a1 i.
       (exists (a :num) l. a0 = (a :num) /\ MAP (termsubst i) a1 = l) <=>
       (exists (a :num) l. a0 = (a :num) /\ a1 = l)) /\
  (forall a0 a1.
       (forall i.
            (formsubst i a0 = False <=> a0 = False) /\
            ((exists (a :num) l. formsubst i a0 = Atom (a :num) l) <=>
             (exists (a :num) l. a0 = Atom (a :num) l)) /\
            ((exists q r. formsubst i a0 = q --> r) <=>
             (exists q r. a0 = q --> r)) /\
            ((exists x q. formsubst i a0 = !! x q) <=>
             (exists x q. a0 = !! x q))) /\
       (forall i.
            (formsubst i a1 = False <=> a1 = False) /\
            ((exists (a :num) l. formsubst i a1 = Atom (a :num) l) <=>
             (exists (a :num) l. a1 = Atom (a :num) l)) /\
            ((exists q r. formsubst i a1 = q --> r) <=>
             (exists q r. a1 = q --> r)) /\
            ((exists x q. formsubst i a1 = !! x q) <=>
             (exists x q. a1 = !! x q)))
       ==> (forall i.
                (exists q r. formsubst i a0 = q /\ formsubst i a1 = r) <=>
                (exists q r. a0 = q /\ a1 = r))) /\
  (forall a0 a1.
       (forall i.
            (formsubst i a1 = False <=> a1 = False) /\
            ((exists (a :num) l. formsubst i a1 = Atom (a :num) l) <=>
             (exists (a :num) l. a1 = Atom (a :num) l)) /\
            ((exists q r. formsubst i a1 = q --> r) <=>
             (exists q r. a1 = q --> r)) /\
            ((exists x q. formsubst i a1 = !! x q) <=>
             (exists x q. a1 = !! x q)))
       ==> (forall i.
                (exists x q.
                     (if exists y.
                             y IN FV (!! a0 a1) /\
                             a0 IN FVT (valmod (a0,V a0) i y)
                      then VARIANT
                           (FV (formsubst (valmod (a0,V a0) i) a1))
                      else a0) =
                     x /\
                     formsubst
                     (valmod
                      (a0,
                       V
                       (if exists y.
                               y IN FV (!! a0 a1) /\
                               a0 IN FVT (valmod (a0,V a0) i y)
                        then VARIANT
                             (FV (formsubst (valmod (a0,V a0) i) a1))
                        else a0))
                     i)
                     a1 =
                     q) <=>
                (exists x q. a0 = x /\ a1 = q))) [sufficient3] by REPEAT STRIP_TAC, branch, branch2, branch3;
  (forall a0 a1 i.
       (Atom a0 (MAP (termsubst i) a1) = False <=> Atom a0 a1 = False) /\
       ((exists a l. Atom a0 (MAP (termsubst i) a1) = Atom a l) <=>
        (exists a l. Atom a0 a1 = Atom a l)) /\
       ((exists q r. Atom a0 (MAP (termsubst i) a1) = q --> r) <=>
        (exists q r. Atom a0 a1 = q --> r)) /\
       ((exists x q. Atom a0 (MAP (termsubst i) a1) = !! x q) <=>
        (exists x q. Atom a0 a1 = !! x q))) /\
  (forall a0 a1.
       (forall i.
            (formsubst i a0 = False <=> a0 = False) /\
            ((exists a l. formsubst i a0 = Atom a l) <=>
             (exists a l. a0 = Atom a l)) /\
            ((exists q r. formsubst i a0 = q --> r) <=>
             (exists q r. a0 = q --> r)) /\
            ((exists x q. formsubst i a0 = !! x q) <=>
             (exists x q. a0 = !! x q))) /\
       (forall i.
            (formsubst i a1 = False <=> a1 = False) /\
            ((exists a l. formsubst i a1 = Atom a l) <=>
             (exists a l. a1 = Atom a l)) /\
            ((exists q r. formsubst i a1 = q --> r) <=>
             (exists q r. a1 = q --> r)) /\
            ((exists x q. formsubst i a1 = !! x q) <=>
             (exists x q. a1 = !! x q)))
       ==> (forall i.
                (formsubst i a0 --> formsubst i a1 = False <=>
                 a0 --> a1 = False) /\
                ((exists a l.
                      formsubst i a0 --> formsubst i a1 = Atom a l) <=>
                 (exists a l. a0 --> a1 = Atom a l)) /\
                ((exists q r.
                      formsubst i a0 --> formsubst i a1 = q --> r) <=>
                 (exists q r. a0 --> a1 = q --> r)) /\
                ((exists x q. formsubst i a0 --> formsubst i a1 = !! x q) <=>
                 (exists x q. a0 --> a1 = !! x q)))) /\
  (forall a0 a1.
       (forall i.
            (formsubst i a1 = False <=> a1 = False) /\
            ((exists a l. formsubst i a1 = Atom a l) <=>
             (exists a l. a1 = Atom a l)) /\
            ((exists q r. formsubst i a1 = q --> r) <=>
             (exists q r. a1 = q --> r)) /\
            ((exists x q. formsubst i a1 = !! x q) <=>
             (exists x q. a1 = !! x q)))
       ==> (forall i.
                (!!
                 (if exists y.
                         y IN FV (!! a0 a1) /\
                         a0 IN FVT (valmod (a0,V a0) i y)
                  then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
                  else a0)
                 (formsubst
                  (valmod
                   (a0,
                    V
                    (if exists y.
                            y IN FV (!! a0 a1) /\
                            a0 IN FVT (valmod (a0,V a0) i y)
                     then VARIANT
                          (FV (formsubst (valmod (a0,V a0) i) a1))
                     else a0))
                  i)
                 a1) =
                 False <=>
                 !! a0 a1 = False) /\
                ((exists a l.
                      !!
                      (if exists y.
                              y IN FV (!! a0 a1) /\
                              a0 IN FVT (valmod (a0,V a0) i y)
                       then VARIANT
                            (FV (formsubst (valmod (a0,V a0) i) a1))
                       else a0)
                      (formsubst
                       (valmod
                        (a0,
                         V
                         (if exists y.
                                 y IN FV (!! a0 a1) /\
                                 a0 IN FVT (valmod (a0,V a0) i y)
                          then VARIANT
                               (FV (formsubst (valmod (a0,V a0) i) a1))
                          else a0))
                       i)
                      a1) =
                      Atom a l) <=>
                 (exists a l. !! a0 a1 = Atom a l)) /\
                ((exists q r.
                      !!
                      (if exists y.
                              y IN FV (!! a0 a1) /\
                              a0 IN FVT (valmod (a0,V a0) i y)
                       then VARIANT
                            (FV (formsubst (valmod (a0,V a0) i) a1))
                       else a0)
                      (formsubst
                       (valmod
                        (a0,
                         V
                         (if exists y.
                                 y IN FV (!! a0 a1) /\
                                 a0 IN FVT (valmod (a0,V a0) i y)
                          then VARIANT
                               (FV (formsubst (valmod (a0,V a0) i) a1))
                          else a0))
                       i)
                      a1) =
                      q --> r) <=>
                 (exists q r. !! a0 a1 = q --> r)) /\
                ((exists x q.
                      !!
                      (if exists y.
                              y IN FV (!! a0 a1) /\
                              a0 IN FVT (valmod (a0,V a0) i y)
                       then VARIANT
                            (FV (formsubst (valmod (a0,V a0) i) a1))
                       else a0)
                      (formsubst
                       (valmod
                        (a0,
                         V
                         (if exists y.
                                 y IN FV (!! a0 a1) /\
                                 a0 IN FVT (valmod (a0,V a0) i y)
                          then VARIANT
                               (FV (formsubst (valmod (a0,V a0) i) a1))
                          else a0))
                       i)
                      a1) =
                      !! x q) <=>
                 (exists x q. !! a0 a1 = !! x q)))) [sufficient2] by REWRITE_TAC [form_DISTINCT; form_INJ], sufficient3;
  (forall i.
       (formsubst i False = False <=> False = False) /\
       ((exists a l. formsubst i False = Atom a l) <=>
        (exists a l. False = Atom a l)) /\
       ((exists q r. formsubst i False = q --> r) <=>
        (exists q r. False = q --> r)) /\
       ((exists x q. formsubst i False = !! x q) <=>
        (exists x q. False = !! x q))) /\
  (forall a0 a1 i.
       (formsubst i (Atom a0 a1) = False <=> Atom a0 a1 = False) /\
       ((exists a l. formsubst i (Atom a0 a1) = Atom a l) <=>
        (exists a l. Atom a0 a1 = Atom a l)) /\
       ((exists q r. formsubst i (Atom a0 a1) = q --> r) <=>
        (exists q r. Atom a0 a1 = q --> r)) /\
       ((exists x q. formsubst i (Atom a0 a1) = !! x q) <=>
        (exists x q. Atom a0 a1 = !! x q))) /\
  (forall a0 a1.
       (forall i.
            (formsubst i a0 = False <=> a0 = False) /\
            ((exists a l. formsubst i a0 = Atom a l) <=>
             (exists a l. a0 = Atom a l)) /\
            ((exists q r. formsubst i a0 = q --> r) <=>
             (exists q r. a0 = q --> r)) /\
            ((exists x q. formsubst i a0 = !! x q) <=>
             (exists x q. a0 = !! x q))) /\
       (forall i.
            (formsubst i a1 = False <=> a1 = False) /\
            ((exists a l. formsubst i a1 = Atom a l) <=>
             (exists a l. a1 = Atom a l)) /\
            ((exists q r. formsubst i a1 = q --> r) <=>
             (exists q r. a1 = q --> r)) /\
            ((exists x q. formsubst i a1 = !! x q) <=>
             (exists x q. a1 = !! x q)))
       ==> (forall i.
                (formsubst i (a0 --> a1) = False <=> a0 --> a1 = False) /\
                ((exists a l. formsubst i (a0 --> a1) = Atom a l) <=>
                 (exists a l. a0 --> a1 = Atom a l)) /\
                ((exists q r. formsubst i (a0 --> a1) = q --> r) <=>
                 (exists q r. a0 --> a1 = q --> r)) /\
                ((exists x q. formsubst i (a0 --> a1) = !! x q) <=>
                 (exists x q. a0 --> a1 = !! x q)))) /\
  (forall a0 a1.
       (forall i.
            (formsubst i a1 = False <=> a1 = False) /\
            ((exists a l. formsubst i a1 = Atom a l) <=>
             (exists a l. a1 = Atom a l)) /\
            ((exists q r. formsubst i a1 = q --> r) <=>
             (exists q r. a1 = q --> r)) /\
            ((exists x q. formsubst i a1 = !! x q) <=>
             (exists x q. a1 = !! x q)))
       ==> (forall i.
                (formsubst i (!! a0 a1) = False <=> !! a0 a1 = False) /\
                ((exists a l. formsubst i (!! a0 a1) = Atom a l) <=>
                 (exists a l. !! a0 a1 = Atom a l)) /\
                ((exists q r. formsubst i (!! a0 a1) = q --> r) <=>
                 (exists q r. !! a0 a1 = q --> r)) /\
                ((exists x q. formsubst i (!! a0 a1) = !! x q) <=>
                 (exists x q. !! a0 a1 = !! x q)))) [sufficient] by REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let FORMSUBST_STRUCTURE_NOT = Miz3_inline.prove
 (`!p i. (?q. formsubst i p = Not q) <=> (?q. p = Not q)`,
  ("@binding:Logic/prenex.ml:91:4:FORMSUBST_STRUCTURE_NOT:0", {miz|forall p i. (exists q. formsubst i p = Not q) <=> (exists q. p = Not q)
proof
  forall p i.
      (exists q. formsubst i p = q --> False) <=>
      (exists q. p = q --> False) [sufficient]
  proof
    let p be form;
    let i be num->term;
    (exists q. formsubst i p = q --> False) ==> (exists q. p = q --> False) [forward]
    proof
      assume exists q. formsubst i p = q --> False [given];
      consider q such that formsubst i p = q --> False [given_fact] by MESON_TAC, given;
      now [sufficient7]
        let q' r be form;
        assume formsubst i (q' --> r) = q --> False [hyp];
        thus exists q. q' --> r = q --> False
        proof
          formsubst i (q' --> r) = q --> False
          ==> (exists q. q' --> r = q --> False) [sufficient8] by (REWRITE_TAC [formsubst; FORMSUBST_STRUCTURE_LEMMA; form_INJ] THEN MESON_TAC []);
        qed by MATCH_MP_TAC, sufficient8, hyp;
      end;
      (exists q r. p = q --> r) ==> (exists q. p = q --> False) [sufficient6] by DISCH_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC), given_fact, sufficient7;
      (formsubst i p = q --> False ==> (exists q r. p = q --> r))
      ==> (exists q. p = q --> False) [sufficient5] by ASM_REWRITE_TAC [], given_fact, sufficient6;
      (forall q r. formsubst i p = q --> r ==> (exists q r. p = q --> r))
      ==> (exists q. p = q --> False) [sufficient4] by DISCH_THEN ((o) MP_TAC (SPECL [`q:form`; `False`])), given_fact, sufficient5;
      ((exists q r. formsubst i p = q --> r) ==> (exists q r. p = q --> r))
      ==> (exists q. p = q --> False) [sufficient3] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient4;
      ((exists q r. formsubst i p = q --> r) <=> (exists q r. p = q --> r))
      ==> (exists q. p = q --> False) [sufficient2] by DISCH_THEN ((o) ((o) MP_TAC fst) EQ_IMP_RULE), given_fact, sufficient3;
    qed by MP_TAC (el 2 (CONJUNCTS (SPEC_ALL FORMSUBST_STRUCTURE_LEMMA))), given_fact, sufficient2;
    (exists q. p = q --> False) ==> (exists q. formsubst i p = q --> False) [backward]
    proof
      assume exists q. p = q --> False [given2];
      consider q such that p = q --> False [given_fact2] by MESON_TAC, given2;
    qed by (ASM_REWRITE_TAC [formsubst] THEN MESON_TAC []), given_fact2;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [Not_DEF; FORMSUBST_STRUCTURE_LEMMA], sufficient;
|miz}));;

let FORMSUBST_STRUCTURE_EXISTS = Miz3_inline.prove
 (`!p i. (?x q. formsubst i p = ??x q) <=> (?x q. p = ??x q)`,
  ("@binding:Logic/prenex.ml:106:4:FORMSUBST_STRUCTURE_EXISTS:0", {miz|!p i. (?x q. formsubst i p = ?? x q) = (?x q. p = ?? x q) [1]
proof
  !i p. (?x q. formsubst i p = ?? x q) = (?x q. p = ?? x q) [2]
  proof
    let i be num->term;
    let p be form;
    !x q. formsubst i p = Not (!! x (Not q)) ==> (?x q. p = Not (!! x (Not q))) [3]
    proof
      let x be num;
      let q be form;
      assume formsubst i p = Not (!! x (Not q)) [4];
      !r.
          formsubst i (Not r) = Not (!! x (Not q))
          ==> (?x q. Not r = Not (!! x (Not q))) [5]
      proof
        let r be form;
        assume formsubst i (Not r) = Not (!! x (Not q)) [6];
        formsubst i r = !! x (Not q) ==> (?x q. r = !! x (Not q)) [7]
        proof
          assume formsubst i r = !! x (Not q) [8];
          !y s.
              formsubst i (!! y s) = !! x (Not q)
              ==> (?x q. !! y s = !! x (Not q)) [9]
          proof
            let y be num;
            let s be form;
            assume formsubst i (!! y s) = !! x (Not q) [10];
            (?y'. y' IN FV (!! y s) /\ y IN FVT (valmod (y,V y) i y'))
            ==> VARIANT (FV (formsubst (valmod (y,V y) i) s)) = x /\
                formsubst
                (valmod
                 (y,V (VARIANT (FV (formsubst (valmod (y,V y) i) s))))
                i)
                s =
                q --> False
            ==> (?x q. y = x /\ s = q --> False) [11]
            proof
              assume ?y'.
                         y' IN FV (!! y s) /\
                         y IN FVT (valmod (y,V y) i y') [12];
              VARIANT (FV (formsubst (valmod (y,V y) i) s)) = x /\
              formsubst
              (valmod
               (y,V (VARIANT (FV (formsubst (valmod (y,V y) i) s))))
              i)
              s =
              Not q
              ==> (?x q. y = x /\ s = Not q) [13]
                by MIZ3_HOL_CONTEXT [""] (MESON_TAC [FORMSUBST_STRUCTURE_NOT]),12;
            qed
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM Not_DEF]),12,13;
            ~(?y'. y' IN FV (!! y s) /\ y IN FVT (valmod (y,V y) i y'))
            ==> y = x /\ formsubst (valmod (y,V y) i) s = q --> False
            ==> (?x q. y = x /\ s = q --> False) [14]
            proof
              assume ~(?y'.
                           y' IN FV (!! y s) /\
                           y IN FVT (valmod (y,V y) i y')) [15];
              y = x /\ formsubst (valmod (y,V y) i) s = Not q
              ==> (?x q. y = x /\ s = Not q) [16]
                by MIZ3_HOL_CONTEXT [""] (MESON_TAC [FORMSUBST_STRUCTURE_NOT]),15;
            qed
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM Not_DEF]),15,16;
            (if ?y'.
                    y' IN FV (!! y s) /\ y IN FVT (valmod (y,V y) i y')
             then VARIANT (FV (formsubst (valmod (y,V y) i) s))
             else y) =
            x /\
            formsubst
            (valmod
             (y,
              V
              (if ?y'.
                      y' IN FV (!! y s) /\
                      y IN FVT (valmod (y,V y) i y')
               then VARIANT (FV (formsubst (valmod (y,V y) i) s))
               else y))
            i)
            s =
            q --> False
            ==> (?x q. y = x /\ s = q --> False) [17]
              by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),11,14;
            formsubst i (!! y s) = !! x (Not q)
            ==> (?x q. !! y s = !! x (Not q)) [18]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; Not_DEF; form_INJ; LET_DEF; LET_END_DEF]),17;
          qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),10,18;
          (?x q. r = !! x q) ==> (?x q. r = !! x (Not q)) [19] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "y:num")
     (X_CHOOSE_THEN (parse_term "s:form") SUBST_ALL_TAC))),8,9;
          (formsubst i r = !! x (Not q) ==> (?x q. r = !! x q))
          ==> (?x q. r = !! x (Not q)) [20]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),8,19;
          (!x q. formsubst i r = !! x q ==> (?x q. r = !! x q))
          ==> (?x q. r = !! x (Not q)) [21]
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:num"; parse_term "Not q"]))),8,20;
          ((?x q. formsubst i r = !! x q) ==> (?x q. r = !! x q))
          ==> (?x q. r = !! x (Not q)) [22]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),8,21;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (fst
     (EQ_IMP_RULE
        (last
           (CONJUNCTS
              (SPEC_ALL
                 (SPEC (parse_term "r:form") FORMSUBST_STRUCTURE_LEMMA))))))),8,22;
        formsubst i r = !! x (q --> False)
        ==> (?x q. r = !! x (q --> False)) [23]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM Not_DEF]),7;
        formsubst i (Not r) = Not (!! x (Not q))
        ==> (?x q. Not r = Not (!! x (Not q))) [24]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; Not_DEF; form_INJ; LET_DEF; LET_END_DEF]),23;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,24;
      (?q. p = Not q) ==> (?x q. p = Not (!! x (Not q))) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:form") SUBST_ALL_TAC)),4,5;
      (formsubst i p = Not (!! x (Not q)) ==> (?q. p = Not q))
      ==> (?x q. p = Not (!! x (Not q))) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,25;
      (!q. formsubst i p = Not q ==> (?q. p = Not q))
      ==> (?x q. p = Not (!! x (Not q))) [27]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "!! x (Not q)")))),4,26;
      ((?q. formsubst i p = Not q) ==> (?q. p = Not q))
      ==> (?x q. p = Not (!! x (Not q))) [28]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,27;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (fst (EQ_IMP_RULE (SPEC_ALL FORMSUBST_STRUCTURE_NOT)))),4,28;
    (?x q. formsubst i p = Not (!! x (Not q))) ==> (?x q. p = Not (!! x (Not q))) [29]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    !x q. p = Not (!! x (Not q)) ==> (?x q. formsubst i p = Not (!! x (Not q))) [30]
    proof
      let x be num;
      let q be form;
      assume p = Not (!! x (Not q)) [31];
      ?x' q'.
          !!
          (if ?y.
                  y IN FV (!! x (q --> False)) /\
                  x IN FVT (valmod (x,V x) i y)
           then VARIANT (FV (formsubst (valmod (x,V x) i) q --> False))
           else x)
          (formsubst
           (valmod
            (x,
             V
             (if ?y.
                     y IN FV (!! x (q --> False)) /\
                     x IN FVT (valmod (x,V x) i y)
              then VARIANT
                   (FV (formsubst (valmod (x,V x) i) q --> False))
              else x))
           i)
           q -->
           False) -->
          False =
          !! x' (q' --> False) --> False [32]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),31;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [Not_DEF; formsubst; LET_DEF; LET_END_DEF]),31,32;
    (?x q. p = Not (!! x (Not q))) ==> (?x q. formsubst i p = Not (!! x (Not q))) [33]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),30;
    (?x q. formsubst i p = Not (!! x (Not q))) = (?x q. p = Not (!! x (Not q))) [34]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),29,33;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Exists_DEF]),34;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PRENEX_FORMSUBST_LEMMA = Miz3_inline.prove
 (`!p. prenex p ==> !i q. (p = formsubst i q) ==> prenex q`,
  ("@binding:Logic/prenex.ml:130:4:PRENEX_FORMSUBST_LEMMA:0", {miz|!p. prenex p ==> (!i q. p = formsubst i q ==> prenex q) [1]
proof
  !p. qfree p ==> (!i q. p = formsubst i q ==> prenex q) [2]
    by MESON_TAC [QFREE_FORMSUBST; prenex_RULES];
  !x i p q.
      !! x p = formsubst i q
      ==> (!i q. p = formsubst i q ==> prenex q)
      ==> prenex q [3]
  proof
    let x be num;
    let i be num->term;
    let p q be form;
    assume !! x p = formsubst i q [4];
    assume !i q. p = formsubst i q ==> prenex q [5];
    !y r. !! x p = formsubst i (!! y r) ==> prenex (!! y r) [6]
    proof
      let y be num;
      let r be form;
      assume !! x p = formsubst i (!! y r) [7];
      x =
      (if ?y'. y' IN FV (!! y r) /\ y IN FVT (valmod (y,V y) i y')
       then VARIANT (FV (formsubst (valmod (y,V y) i) r))
       else y) /\
      p =
      formsubst
      (valmod
       (y,
        V
        (if ?y'. y' IN FV (!! y r) /\ y IN FVT (valmod (y,V y) i y')
         then VARIANT (FV (formsubst (valmod (y,V y) i) r))
         else y))
      i)
      r
      ==> prenex r [8] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),5;
      !! x p = formsubst i (!! y r) ==> prenex (!! y r) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [formsubst; form_INJ; PRENEX; LET_DEF; LET_END_DEF]),5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "!! x p = formsubst i (!! y r)")),5,7,9;
    (?x q'. q = !! x q') ==> prenex q [10] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "y:num")
     (X_CHOOSE_THEN (parse_term "r:form") SUBST_ALL_TAC))),5,4,6;
    (formsubst i q = !! x p ==> (?x q'. q = !! x q')) ==> prenex q [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,4,10;
    (!x q'. formsubst i q = !! x q' ==> (?x q'. q = !! x q')) ==> prenex q [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:num"; parse_term "p:form"]))),5,4,11;
    ((?x q'. formsubst i q = !! x q') ==> (?x q'. q = !! x q')) ==> prenex q [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,12;
    (formsubst i q = False) = q = False /\
    (?a l. formsubst i q = Atom a l) = (?a l. q = Atom a l) /\
    (?q' r. formsubst i q = q' --> r) = (?q' r. q = q' --> r) /\
    (?x q'. formsubst i q = !! x q') = (?x q'. q = !! x q')
    ==> prenex q [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) ((o) ((o) MP_TAC fst) EQ_IMP_RULE) last) CONJUNCTS)),5,4,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "q:form"; parse_term "i:num->term"]
     FORMSUBST_STRUCTURE_LEMMA)),5,4,14;
  !x p.
      (!i q. p = formsubst i q ==> prenex q)
      ==> (!i q. !! x p = formsubst i q ==> prenex q) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  !x i p q.
      ?? x p = formsubst i q
      ==> (!i q. p = formsubst i q ==> prenex q)
      ==> prenex q [16]
  proof
    let x be num;
    let i be num->term;
    let p q be form;
    assume ?? x p = formsubst i q [17];
    assume !i q. p = formsubst i q ==> prenex q [18];
    !y r. ?? x p = formsubst i (?? y r) ==> prenex (?? y r) [19]
    proof
      let y be num;
      let r be form;
      assume ?? x p = formsubst i (?? y r) [20];
      x =
      (if ?y'.
              y' IN FV (!! y (r --> False)) /\
              y IN FVT (valmod (y,V y) i y')
       then VARIANT (FV (formsubst (valmod (y,V y) i) r --> False))
       else y) /\
      p =
      formsubst
      (valmod
       (y,
        V
        (if ?y'.
                y' IN FV (!! y (r --> False)) /\
                y IN FVT (valmod (y,V y) i y')
         then VARIANT (FV (formsubst (valmod (y,V y) i) r --> False))
         else y))
      i)
      r
      ==> prenex r [21] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),18;
      ?? x p = formsubst i (?? y r) ==> prenex r [22]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Exists_DEF; Not_DEF; formsubst; form_INJ; LET_DEF; LET_END_DEF]),18,21;
      ?? x p = formsubst i (?? y r) ==> prenex (?? y r) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PRENEX]),18,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "?? x p = formsubst i (?? y r)")),18,20,23;
    (?x q'. q = ?? x q') ==> prenex q [24] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "y:num")
     (X_CHOOSE_THEN (parse_term "r:form") SUBST_ALL_TAC))),18,17,19;
    (formsubst i q = ?? x p ==> (?x q'. q = ?? x q')) ==> prenex q [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),18,17,24;
    (!x q'. formsubst i q = ?? x q' ==> (?x q'. q = ?? x q')) ==> prenex q [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:num"; parse_term "p:form"]))),18,17,25;
    ((?x q'. formsubst i q = ?? x q') ==> (?x q'. q = ?? x q')) ==> prenex q [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),18,17,26;
    (?x q'. formsubst i q = ?? x q') = (?x q'. q = ?? x q') ==> prenex q [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) ((o) ((o) MP_TAC fst) EQ_IMP_RULE) last) CONJUNCTS)),18,17,27;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "q:form"; parse_term "i:num->term"]
     FORMSUBST_STRUCTURE_EXISTS)),18,17,28;
  !x p.
      (!i q. p = formsubst i q ==> prenex q)
      ==> (!i q. ?? x p = formsubst i q ==> prenex q) [29]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),16;
  (!p. qfree p ==> (!i q. p = formsubst i q ==> prenex q)) /\
  (!x p.
       (!i q. p = formsubst i q ==> prenex q)
       ==> (!i q. !! x p = formsubst i q ==> prenex q)) /\
  (!x p.
       (!i q. p = formsubst i q ==> prenex q)
       ==> (!i q. ?? x p = formsubst i q ==> prenex q)) [30]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,15,29;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC prenex_INDUCT),30;
|miz}));;

let PRENEX_FORMSUBST = Miz3_inline.prove
 (`!p i. prenex(formsubst i p) = prenex p`,
  ("@binding:Logic/prenex.ml:156:4:PRENEX_FORMSUBST:0", {miz|forall p i. prenex (formsubst i p) <=> prenex p
proof
  let p be form;
  let i be num->term;
  prenex (formsubst i p) ==> prenex p [forward] by MESON_TAC [PRENEX_FORMSUBST_LEMMA];
  prenex p ==> prenex (formsubst i p) [backward]
  proof
    now [branch]
      let i be num->term;
      let p be form;
      assume qfree p [hyp];
      thus prenex (formsubst i p) by ASM_MESON_TAC [QFREE_FORMSUBST; prenex_RULES], hyp;
    end;
    now [branch2]
      let i be num->term;
      let x be num;
      let p be form;
      assume forall i. prenex (formsubst i p) [hyp2];
      thus prenex (formsubst i (!! x p)) by ASM_REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF; PRENEX], hyp2;
    end;
    now [branch3]
      let i be num->term;
      let x be num;
      let p be form;
      assume forall i. prenex (formsubst i p) [hyp3];
      thus prenex (formsubst i (?? x p))
      proof
        prenex
        (!!
         (if exists y.
                 y IN FV (!! x (p --> False)) /\ x IN FVT (valmod (x,V x) i y)
          then VARIANT (FV (formsubst (valmod (x,V x) i) p --> False))
          else x)
         (formsubst
          (valmod
           (x,
            V
            (if exists y.
                    y IN FV (!! x (p --> False)) /\
                    x IN FVT (valmod (x,V x) i y)
             then VARIANT (FV (formsubst (valmod (x,V x) i) p --> False))
             else x))
          i)
          p -->
          False) -->
         False) [sufficient5] by (REWRITE_TAC [GSYM Not_DEF; GSYM Exists_DEF] THEN ASM_REWRITE_TAC [PRENEX]), hyp3;
      qed by REWRITE_TAC [formsubst; Not_DEF; Exists_DEF; LET_DEF; LET_END_DEF], sufficient5;
    end;
    (forall p. qfree p ==> (forall i. prenex (formsubst i p))) /\
    (forall x p.
         (forall i. prenex (formsubst i p))
         ==> (forall i. prenex (formsubst i (!! x p)))) /\
    (forall x p.
         (forall i. prenex (formsubst i p))
         ==> (forall i. prenex (formsubst i (?? x p)))) [sufficient4] by REPEAT STRIP_TAC, branch, branch2, branch3;
    forall p. prenex p ==> (forall i. prenex (formsubst i p)) [sufficient3] by MATCH_MP_TAC prenex_INDUCT, sufficient4;
    prenex p ==> (forall i. prenex (formsubst i p)) [sufficient2] by SPEC_TAC (`p:form`, `p:form`), sufficient3;
    forall i. prenex p ==> prenex (formsubst i p) [sufficient] by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
  qed by SPEC_TAC (`i:num->term`, `i:num->term`), sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* It's more convenient to argue by non-structural induction here.           *)
(* ------------------------------------------------------------------------- *)

let size = new_recursive_definition form_RECURSION
  `(size False = 1) /\
   (size (Atom p l) = 1) /\
   (size (q --> r) = size q + size r) /\
   (size (!!x q) = 1 + size q)`;;

let SIZE = Miz3_inline.prove
 (`(size False = 1) /\
   (size True = 2) /\
   (!a l. size (Atom a l) = 1) /\
   (!p. size (Not p) = 1 + size p) /\
   (!p q. size (p || q) = size p + 2 * size q) /\
   (!p q. size (p && q) = size p + 2 * size q + 4) /\
   (!p q. size (p --> q) = size p + size q) /\
   (!p q. size (p <-> q) = 3 * size p + 3 * size q + 4) /\
   (!x p.size (!! x p) = 1 + size p) /\
   (!x p. size (?? x p) = 3 + size p)`,
  ("@binding:Logic/prenex.ml:182:4:SIZE:0", {miz|size False = 1 /\
size True = 2 /\
(forall a l. size (Atom a l) = 1) /\
(forall p. size (Not p) = 1 + size p) /\
(forall p q. size (p || q) = size p + 2 * size q) /\
(forall p q. size (p && q) = size p + 2 * size q + 4) /\
(forall p q. size (p --> q) = size p + size q) /\
(forall p q. size (p <-> q) = 3 * size p + 3 * size q + 4) /\
(forall x p. size (!! x p) = 1 + size p) /\
(forall x p. size (?? x p) = 3 + size p)
proof
  1 + 1 = 2 [branch] by ARITH_TAC;
  now [branch2]
    let p be form;
    thus size p + 1 = 1 + size p by ARITH_TAC;
  end;
  now [branch3]
    let p q be form;
    thus (size p + size q) + size q = size p + 2 * size q by ARITH_TAC;
  end;
  now [branch4]
    let p q be form;
    thus (((size p + 1) + size q + 1) + size q + 1) + 1 =
    size p + 2 * size q + 4 by ARITH_TAC;
  end;
  now [branch5]
    let p q be form;
    thus ((((size p + size q) + 1) + (size q + size p) + 1) +
     (size q + size p) +
     1) +
    1 =
    3 * size p + 3 * size q + 4 by ARITH_TAC;
  end;
  now [branch6]
    let p be form;
    thus (1 + size p + 1) + 1 = 3 + size p by ARITH_TAC;
  end;
  1 + 1 = 2 /\
  (forall p. size p + 1 = 1 + size p) /\
  (forall p q. (size p + size q) + size q = size p + 2 * size q) /\
  (forall p q.
       (((size p + 1) + size q + 1) + size q + 1) + 1 =
       size p + 2 * size q + 4) /\
  (forall p q.
       ((((size p + size q) + 1) + (size q + size p) + 1) +
        (size q + size p) +
        1) +
       1 =
       3 * size p + 3 * size q + 4) /\
  (forall p. (1 + size p + 1) + 1 = 3 + size p) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4, branch5, branch6;
qed by REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; size], sufficient;
|miz}));;

let SIZE_FORMSUBST = Miz3_inline.prove
 (`!p i. size (formsubst i p) = size p`,
  ("@binding:Logic/prenex.ml:196:4:SIZE_FORMSUBST:0", {miz|forall p i. size (formsubst i p) = size p
proof
  now [first]
    let i be num->term;
    let a0 a1 be form;
    assume forall i. size (formsubst i a0) = size a0 [hyp];
    assume forall i. size (formsubst i a1) = size a1 [hyp2];
    thus size (formsubst i a0) + size (formsubst i a1) = size a0 + size a1 by ASM_REWRITE_TAC [], hyp, hyp2;
  end;
  now [second]
    let a0 be num;
    let i be num->term;
    let a1 be form;
    assume forall i. size (formsubst i a1) = size a1 [hyp3];
    thus 1 +
    size
    (formsubst
     (valmod
      (a0,
       V
       (if exists y. y IN FV (!! a0 a1) /\ a0 IN FVT (valmod (a0,V a0) i y)
        then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
        else a0))
     i)
    a1) =
    1 + size a1 by ASM_REWRITE_TAC [], hyp3;
  end;
  (forall a0 a1.
       (forall i. size (formsubst i a0) = size a0) /\
       (forall i. size (formsubst i a1) = size a1)
       ==> (forall i.
                size (formsubst i a0) + size (formsubst i a1) =
                size a0 + size a1)) /\
  (forall a0 a1.
       (forall i. size (formsubst i a1) = size a1)
       ==> (forall i.
                1 +
                size
                (formsubst
                 (valmod
                  (a0,
                   V
                   (if exists y.
                           y IN FV (!! a0 a1) /\
                           a0 IN FVT (valmod (a0,V a0) i y)
                    then VARIANT (FV (formsubst (valmod (a0,V a0) i) a1))
                    else a0))
                 i)
                a1) =
                1 + size a1)) [sufficient2] by REPEAT STRIP_TAC, first, second;
  (forall i. size (formsubst i False) = size False) /\
  (forall a0 a1 i. size (formsubst i (Atom a0 a1)) = size (Atom a0 a1)) /\
  (forall a0 a1.
       (forall i. size (formsubst i a0) = size a0) /\
       (forall i. size (formsubst i a1) = size a1)
       ==> (forall i. size (formsubst i (a0 --> a1)) = size (a0 --> a1))) /\
  (forall a0 a1.
       (forall i. size (formsubst i a1) = size a1)
       ==> (forall i. size (formsubst i (!! a0 a1)) = size (!! a0 a1))) [sufficient] by ASM_REWRITE_TAC [formsubst; size; LET_END_DEF; LET_DEF], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Constructive prenexing procedure.                                         *)
(* ------------------------------------------------------------------------- *)

let PPAT_DEF = new_definition
  `PPAT A B C r =
     if ?x p. r = !!x p then
                    A (@x. ?p. r = !!x p)
                      (@p. r = !!(@x. ?p. r = !!x p) p)
                  else if ?x p. r = ??x p then
                    B (@x. ?p. r = ??x p)
                      (@p. r = ??(@x. ?p. r = ??x p) p)
                  else C r`;;

let PRENEX_DISTINCT = Miz3_inline.prove
 (`!x y p q. ((!!x p = !!y q) <=> (x = y) /\ (p = q)) /\
             ((??x p = ??y q) <=> (x = y) /\ (p = q)) /\
             ~(!!x p = ??y q)`,
  ("@binding:Logic/prenex.ml:216:4:PRENEX_DISTINCT:0", {miz|forall x y p q.
    (!! x p = !! y q <=> x = y /\ p = q) /\
    (?? x p = ?? y q <=> x = y /\ p = q) /\
    ~(!! x p = ?? y q) by REWRITE_TAC [Exists_DEF; Not_DEF; form_DISTINCT; form_INJ];
|miz}));;

let PPAT = Miz3_inline.prove
 (`!A B C. (!x p. PPAT A B C (!!x p) = A x p :A) /\
           (!x p. PPAT A B C (??x p) = B x p) /\
           !r. ~(?x p. r = !!x p) /\ ~(?x p. r = ??x p)
               ==> (PPAT A B C  r = C r)`,
  ("@binding:Logic/prenex.ml:222:4:PPAT:0", {miz|!(A:num->form->A) B C. ((forall x p. PPAT A B C (!! x p) = A x p) /\
(forall x p. PPAT A B C (?? x p) = B x p) /\
(forall r.
     ~(exists x p. r = !! x p) /\ ~(exists x p. r = ?? x p)
     ==> PPAT A B C r = C r))
proof
  let A B be num->form->A;
  let C be form->A;
  now [branch]
    let x be num;
    let p be form;
    thus (if exists x' p'. !! x p = !! x' p'
     then A (@x'. exists p'. !! x p = !! x' p')
          (@p'. !! x p = !! (@x'. exists p'. !! x p = !! x' p') p')
     else if exists x' p'. !! x p = ?? x' p'
          then B (@x'. exists p'. !! x p = ?? x' p')
               (@p'. !! x p = ?? (@x'. exists p'. !! x p = ?? x' p') p')
          else C (!! x p)) =
    A x p
    proof
      A (@x'. exists p'. x = x' /\ p = p')
      (@p'. x = (@x'. exists p'. x = x' /\ p = p') /\ p = p') =
      A x p [sufficient3] by REWRITE_TAC
        [RIGHT_EXISTS_AND_THM;
        EXISTS_REFL;
        GSYM EXISTS_REFL;
        SELECT_REFL;
        CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)];
      (if exists x' p'. x = x' /\ p = p'
       then A (@x'. exists p'. x = x' /\ p = p')
            (@p'. x = (@x'. exists p'. x = x' /\ p = p') /\ p = p')
       else C (!! x p)) =
      A x p [sufficient2] by thenl_ COND_CASES_TAC [ALL_TAC; ASM_MESON_TAC []], sufficient3;
    qed by ASM_REWRITE_TAC [PRENEX_DISTINCT], sufficient2;
  end;
  now [branch2]
    let x be num;
    let p be form;
    thus (if exists x' p'. ?? x p = !! x' p'
     then A (@x'. exists p'. ?? x p = !! x' p')
          (@p'. ?? x p = !! (@x'. exists p'. ?? x p = !! x' p') p')
     else if exists x' p'. ?? x p = ?? x' p'
          then B (@x'. exists p'. ?? x p = ?? x' p')
               (@p'. ?? x p = ?? (@x'. exists p'. ?? x p = ?? x' p') p')
          else C (?? x p)) =
    B x p
    proof
      B (@x'. exists p'. x = x' /\ p = p')
      (@p'. x = (@x'. exists p'. x = x' /\ p = p') /\ p = p') =
      B x p [sufficient5] by REWRITE_TAC
        [RIGHT_EXISTS_AND_THM;
        EXISTS_REFL;
        GSYM EXISTS_REFL;
        SELECT_REFL;
        CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)];
      (if exists x' p'. x = x' /\ p = p'
       then B (@x'. exists p'. x = x' /\ p = p')
            (@p'. x = (@x'. exists p'. x = x' /\ p = p') /\ p = p')
       else C (?? x p)) =
      B x p [sufficient4] by thenl_ COND_CASES_TAC [ALL_TAC; ASM_MESON_TAC []], sufficient5;
    qed by ASM_REWRITE_TAC [PRENEX_DISTINCT], sufficient4;
  end;
  now [branch3]
    let r be form;
    assume ~(exists x p. r = !! x p) [hyp3];
    assume ~(exists x p. r = ?? x p) [hyp4];
    thus (if exists x p. r = !! x p
     then A (@x. exists p. r = !! x p)
          (@p. r = !! (@x. exists p. r = !! x p) p)
     else if exists x p. r = ?? x p
          then B (@x. exists p. r = ?? x p)
               (@p. r = ?? (@x. exists p. r = ?? x p) p)
          else C r) =
    C r by ASM_REWRITE_TAC [PRENEX_DISTINCT], hyp3, hyp4;
  end;
  (forall x p.
       (if exists x' p'. !! x p = !! x' p'
        then A (@x'. exists p'. !! x p = !! x' p')
             (@p'. !! x p = !! (@x'. exists p'. !! x p = !! x' p') p')
        else if exists x' p'. !! x p = ?? x' p'
             then B (@x'. exists p'. !! x p = ?? x' p')
                  (@p'.
                       !! x p = ?? (@x'. exists p'. !! x p = ?? x' p') p')
             else C (!! x p)) =
       A x p) /\
  (forall x p.
       (if exists x' p'. ?? x p = !! x' p'
        then A (@x'. exists p'. ?? x p = !! x' p')
             (@p'. ?? x p = !! (@x'. exists p'. ?? x p = !! x' p') p')
        else if exists x' p'. ?? x p = ?? x' p'
             then B (@x'. exists p'. ?? x p = ?? x' p')
                  (@p'.
                       ?? x p = ?? (@x'. exists p'. ?? x p = ?? x' p') p')
             else C (?? x p)) =
       B x p) /\
  (forall r.
       ~(exists x p. r = !! x p) /\ ~(exists x p. r = ?? x p)
       ==> (if exists x p. r = !! x p
            then A (@x. exists p. r = !! x p)
                 (@p. r = !! (@x. exists p. r = !! x p) p)
            else if exists x p. r = ?? x p
                 then B (@x. exists p. r = ?? x p)
                      (@p. r = ?? (@x. exists p. r = ?? x p) p)
                 else C r) =
           C r) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [PPAT_DEF], sufficient;
|miz}));;

let SIZE_REC = Miz3_inline.prove
 (`!H. (!f g x. (!z. size z < size x ==> (f z = g z)) ==> (H f x = H g x))
       ==> (?f. !x. f x = H f x)`,
  ("@binding:Logic/prenex.ml:234:4:SIZE_REC:0", {miz|!(H:(form->?191075)->form->?191075). ((forall f g x.
     (forall z. size z < size x ==> f z = g z) ==> H f x = H g x)
==> (exists f. forall x. f x = H f x))
proof
  WF (\z x. size z < size x) [sufficient] by REWRITE_TAC [REWRITE_RULE [MEASURE] WF_MEASURE];
qed by MATCH_MP_TAC WF_REC, sufficient;
|miz}));;

let PRENEX_RIGHT_EXISTENCE = Miz3_inline.prove
 (`?Prenex_right.
        (!p x q. Prenex_right p (!!x q) =
                   let y = VARIANT(FV(p) UNION FV(!!x q)) in
                   !!y (Prenex_right p (formsubst (valmod (x,V y) V) q))) /\
        (!p x q. Prenex_right p (??x q) =
                   let y = VARIANT(FV(p) UNION FV(??x q)) in
                   ??y (Prenex_right p (formsubst (valmod (x,V y) V) q))) /\
        (!p q. qfree q ==> (Prenex_right p q = p --> q))`,
  ("@binding:Logic/prenex.ml:240:4:PRENEX_RIGHT_EXISTENCE:0", {miz|?(Prenex_right:form->form->form).
    (!(p:form) (x:num) (q:form).
         (Prenex_right:form->form->form) (p:form)
         ((!! :num->form->form) (x:num) (q:form)) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) UNION
               (FV:form->num->bool)
               ((!! :num->form->form) (x:num) (q:form))) in
          (!! :num->form->form) (y:num)
          ((Prenex_right:form->form->form) (p:form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
          (q:form))))) /\
    (!(p:form) (x:num) (q:form).
         (Prenex_right:form->form->form) (p:form)
         ((?? :num->form->form) (x:num) (q:form)) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) UNION
               (FV:form->num->bool)
               ((?? :num->form->form) (x:num) (q:form))) in
          (?? :num->form->form) (y:num)
          ((Prenex_right:form->form->form) (p:form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
          (q:form))))) /\
    (!(p:form) (q:form).
         (qfree:form->bool) (q:form)
         ==> (Prenex_right:form->form->form) (p:form) (q:form) =
             (p:form) --> (q:form)) [1]
proof
  !(p:form).
      ?(Prenex_right:form->form).
          !(r:form).
              (Prenex_right:form->form) (r:form) =
              (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
              (\(x:num) (q:form).
                   let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((!! :num->form->form) (x:num) (q:form))) in
                   (!! :num->form->form) (y:num)
                   ((Prenex_right:form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                    (V:num->term))
                   (q:form))))
              (\(x:num) (q:form).
                   let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((?? :num->form->form) (x:num) (q:form))) in
                   (?? :num->form->form) (y:num)
                   ((Prenex_right:form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                    (V:num->term))
                   (q:form))))
              (\(q:form). (p:form) --> (q:form))
              (r:form) [2]
  proof
    let p be form;
    !(Prenex_right:form->form) (g:form->form) (r:form).
        (!(z:form).
             (size:form->num) (z:form) < (size:form->num) (r:form)
             ==> (Prenex_right:form->form) (z:form) =
                 (g:form->form) (z:form))
        ==> (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form))) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_right:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form))) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_right:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(q:form). (p:form) --> (q:form))
            (r:form) =
            (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form))) in
                 (!! :num->form->form) (y:num)
                 ((g:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form))) in
                 (?? :num->form->form) (y:num)
                 ((g:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(q:form). (p:form) --> (q:form))
            (r:form) [3]
    proof
      let Prenex_right g be form->form;
      let r be form;
      assume !(z:form).
                 (size:form->num) (z:form) < (size:form->num) (r:form)
                 ==> (Prenex_right:form->form) (z:form) =
                     (g:form->form) (z:form) [4];
      (?(x:num) (p:form).
           (r:form) = (!! :num->form->form) (x:num) (p:form))
      ==> (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                     (@(p:form).
                          (r:form) =
                          (!! :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (!! :num->form->form) (x:num)
                                   (p:form))
                          (p:form)))) in
                (!! :num->form->form) (y:num)
                ((Prenex_right:form->form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form)),
                   (V:num->term) (y:num))
                 (V:num->term))
                (@(p:form).
                     (r:form) =
                     (!! :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (!! :num->form->form) (x:num) (p:form))
                     (p:form))))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (r:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (r:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form)))) in
                     (?? :num->form->form) (y:num)
                     ((Prenex_right:form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (r:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))
                else (p:form) --> (r:form)) =
          (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                     (@(p:form).
                          (r:form) =
                          (!! :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (!! :num->form->form) (x:num)
                                   (p:form))
                          (p:form)))) in
                (!! :num->form->form) (y:num)
                ((g:form->form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form)),
                   (V:num->term) (y:num))
                 (V:num->term))
                (@(p:form).
                     (r:form) =
                     (!! :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (!! :num->form->form) (x:num) (p:form))
                     (p:form))))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (r:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (r:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form)))) in
                     (?? :num->form->form) (y:num)
                     ((g:form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (r:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))
                else (p:form) --> (r:form)) [5]
      proof
        assume ?(x:num) (p:form).
                   (r:form) = (!! :num->form->form) (x:num) (p:form) [6];
        !(x:num) (p':form).
            (!(z:form).
                 (size:form->num) (z:form) <
                 (size:form->num)
                 ((!! :num->form->form) (x:num) (p':form))
                 ==> (Prenex_right:form->form) (z:form) =
                     (g:form->form) (z:form))
            ==> (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form)
                       (@(x':num).
                            ?(p:form).
                                (!! :num->form->form) (x:num) (p':form) =
                                (!! :num->form->form) (x':num) (p:form))
                      (@(p:form).
                           (!! :num->form->form) (x:num) (p':form) =
                           (!! :num->form->form)
                           (@(x':num).
                                ?(p:form).
                                    (!! :num->form->form) (x:num)
                                    (p':form) =
                                    (!! :num->form->form) (x':num)
                                    (p:form))
                           (p:form)))) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_right:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((@(x':num).
                         ?(p:form).
                             (!! :num->form->form) (x:num) (p':form) =
                             (!! :num->form->form) (x':num) (p:form)),
                    (V:num->term) (y:num))
                  (V:num->term))
                 (@(p:form).
                      (!! :num->form->form) (x:num) (p':form) =
                      (!! :num->form->form)
                      (@(x':num).
                           ?(p:form).
                               (!! :num->form->form) (x:num) (p':form) =
                               (!! :num->form->form) (x':num) (p:form))
                      (p:form))))) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form)
                       (@(x':num).
                            ?(p:form).
                                (!! :num->form->form) (x:num) (p':form) =
                                (!! :num->form->form) (x':num) (p:form))
                      (@(p:form).
                           (!! :num->form->form) (x:num) (p':form) =
                           (!! :num->form->form)
                           (@(x':num).
                                ?(p:form).
                                    (!! :num->form->form) (x:num)
                                    (p':form) =
                                    (!! :num->form->form) (x':num)
                                    (p:form))
                           (p:form)))) in
                 (!! :num->form->form) (y:num)
                 ((g:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((@(x':num).
                         ?(p:form).
                             (!! :num->form->form) (x:num) (p':form) =
                             (!! :num->form->form) (x':num) (p:form)),
                    (V:num->term) (y:num))
                  (V:num->term))
                 (@(p:form).
                      (!! :num->form->form) (x:num) (p':form) =
                      (!! :num->form->form)
                      (@(x':num).
                           ?(p:form).
                               (!! :num->form->form) (x:num) (p':form) =
                               (!! :num->form->form) (x':num) (p:form))
                      (p:form))))) [7]
        proof
          let x be num;
          let p' be form;
          assume !(z:form).
                     (size:form->num) (z:form) <
                     (size:form->num)
                     ((!! :num->form->form) (x:num) (p':form))
                     ==> (Prenex_right:form->form) (z:form) =
                         (g:form->form) (z:form) [8];
          (size:form->num) (p':form) < 1 + (size:form->num) (p':form) [9]
            by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),8;
          (size:form->num)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)))))
           (V:num->term))
          (p':form)) <
          (size:form->num) ((!! :num->form->form) (x:num) (p':form)) [10]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SIZE_FORMSUBST; SIZE]),8,9;
          (Prenex_right:form->form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)))))
           (V:num->term))
          (p':form)) =
          (g:form->form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)))))
           (V:num->term))
          (p':form)) [11]
            by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM MATCH_MP_TAC),8,10;
          (!! :num->form->form)
          ((VARIANT:(num->bool)->num)
          ((FV:form->num->bool) (p:form) UNION
           (FV:form->num->bool)
           ((!! :num->form->form) (x:num) (p':form))))
          ((Prenex_right:form->form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)))))
           (V:num->term))
          (p':form))) =
          (!! :num->form->form)
          ((VARIANT:(num->bool)->num)
          ((FV:form->num->bool) (p:form) UNION
           (FV:form->num->bool)
           ((!! :num->form->form) (x:num) (p':form))))
          ((g:form->form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)))))
           (V:num->term))
          (p':form))) [12]
            by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),8,11;
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((!! :num->form->form) (x:num) (p':form))) in
           (!! :num->form->form) (y:num)
           ((Prenex_right:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (p':form)))) =
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((!! :num->form->form) (x:num) (p':form))) in
           (!! :num->form->form) (y:num)
           ((g:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (p':form)))) [13]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),8,12;
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((!! :num->form->form)
                 (@(x':num).
                      ?(p:form).
                          (x:num) = (x':num) /\ (p':form) = (p:form))
                (@(p:form).
                     (x:num) =
                     (@(x':num).
                          ?(p:form).
                              (x:num) = (x':num) /\
                              (p':form) = (p:form)) /\
                     (p':form) = (p:form)))) in
           (!! :num->form->form) (y:num)
           ((Prenex_right:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((@(x':num).
                   ?(p:form).
                       (x:num) = (x':num) /\ (p':form) = (p:form)),
              (V:num->term) (y:num))
            (V:num->term))
           (@(p:form).
                (x:num) =
                (@(x':num).
                     ?(p:form).
                         (x:num) = (x':num) /\ (p':form) = (p:form)) /\
                (p':form) = (p:form))))) =
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((!! :num->form->form)
                 (@(x':num).
                      ?(p:form).
                          (x:num) = (x':num) /\ (p':form) = (p:form))
                (@(p:form).
                     (x:num) =
                     (@(x':num).
                          ?(p:form).
                              (x:num) = (x':num) /\
                              (p':form) = (p:form)) /\
                     (p':form) = (p:form)))) in
           (!! :num->form->form) (y:num)
           ((g:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((@(x':num).
                   ?(p:form).
                       (x:num) = (x':num) /\ (p':form) = (p:form)),
              (V:num->term) (y:num))
            (V:num->term))
           (@(p:form).
                (x:num) =
                (@(x':num).
                     ?(p:form).
                         (x:num) = (x':num) /\ (p':form) = (p:form)) /\
                (p':form) = (p:form))))) [14]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [RIGHT_EXISTS_AND_THM;
  EXISTS_REFL;
  GSYM EXISTS_REFL;
  SELECT_REFL;
  CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)]),8,13;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),8,14;
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form)
               (@(x:num).
                    ?(p:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (p:form))
              (@(p:form).
                   (r:form) =
                   (!! :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form))
                   (p:form)))) in
         (!! :num->form->form) (y:num)
         ((Prenex_right:form->form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((@(x:num).
                 ?(p:form).
                     (r:form) = (!! :num->form->form) (x:num) (p:form)),
            (V:num->term) (y:num))
          (V:num->term))
         (@(p:form).
              (r:form) =
              (!! :num->form->form)
              (@(x:num).
                   ?(p:form).
                       (r:form) =
                       (!! :num->form->form) (x:num) (p:form))
              (p:form))))) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form)
               (@(x:num).
                    ?(p:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (p:form))
              (@(p:form).
                   (r:form) =
                   (!! :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form))
                   (p:form)))) in
         (!! :num->form->form) (y:num)
         ((g:form->form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((@(x:num).
                 ?(p:form).
                     (r:form) = (!! :num->form->form) (x:num) (p:form)),
            (V:num->term) (y:num))
          (V:num->term))
         (@(p:form).
              (r:form) =
              (!! :num->form->form)
              (@(x:num).
                   ?(p:form).
                       (r:form) =
                       (!! :num->form->form) (x:num) (p:form))
              (p:form))))) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC))),4,6,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,15;
      ~(?(x:num) (p:form).
            (r:form) = (!! :num->form->form) (x:num) (p:form))
      ==> (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                     (@(p:form).
                          (r:form) =
                          (!! :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (!! :num->form->form) (x:num)
                                   (p:form))
                          (p:form)))) in
                (!! :num->form->form) (y:num)
                ((Prenex_right:form->form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form)),
                   (V:num->term) (y:num))
                 (V:num->term))
                (@(p:form).
                     (r:form) =
                     (!! :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (!! :num->form->form) (x:num) (p:form))
                     (p:form))))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (r:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (r:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form)))) in
                     (?? :num->form->form) (y:num)
                     ((Prenex_right:form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (r:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))
                else (p:form) --> (r:form)) =
          (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                     (@(p:form).
                          (r:form) =
                          (!! :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (!! :num->form->form) (x:num)
                                   (p:form))
                          (p:form)))) in
                (!! :num->form->form) (y:num)
                ((g:form->form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form)),
                   (V:num->term) (y:num))
                 (V:num->term))
                (@(p:form).
                     (r:form) =
                     (!! :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (!! :num->form->form) (x:num) (p:form))
                     (p:form))))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (r:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (r:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form)))) in
                     (?? :num->form->form) (y:num)
                     ((g:form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (r:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))
                else (p:form) --> (r:form)) [16]
      proof
        assume ~(?(x:num) (p:form).
                     (r:form) = (!! :num->form->form) (x:num) (p:form)) [17];
        (?(x:num) (p:form).
             (r:form) = (?? :num->form->form) (x:num) (p:form))
        ==> (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (?? :num->form->form) (x:num) (p:form))
                  (@(p:form).
                       (r:form) =
                       (?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                       (p:form)))) in
             (?? :num->form->form) (y:num)
             ((Prenex_right:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((@(x:num).
                     ?(p:form).
                         (r:form) =
                         (?? :num->form->form) (x:num) (p:form)),
                (V:num->term) (y:num))
              (V:num->term))
             (@(p:form).
                  (r:form) =
                  (?? :num->form->form)
                  (@(x:num).
                       ?(p:form).
                           (r:form) =
                           (?? :num->form->form) (x:num) (p:form))
                  (p:form))))) =
            (if (T:bool)
             then let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool) (p:form) UNION
                       (FV:form->num->bool)
                       ((?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                       (@(p:form).
                            (r:form) =
                            (?? :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (r:form) =
                                     (?? :num->form->form) (x:num)
                                     (p:form))
                            (p:form)))) in
                  (?? :num->form->form) (y:num)
                  ((g:form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((@(x:num).
                          ?(p:form).
                              (r:form) =
                              (?? :num->form->form) (x:num) (p:form)),
                     (V:num->term) (y:num))
                   (V:num->term))
                  (@(p:form).
                       (r:form) =
                       (?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                       (p:form))))
             else (p:form) --> (r:form)) [18]
        proof
          assume ?(x:num) (p:form).
                     (r:form) = (?? :num->form->form) (x:num) (p:form) [19];
          !(x:num) (p':form).
              ~(?(x':num) (p:form).
                    (?? :num->form->form) (x:num) (p':form) =
                    (!! :num->form->form) (x':num) (p:form))
              ==> (!(z:form).
                       (size:form->num) (z:form) <
                       (size:form->num)
                       ((?? :num->form->form) (x:num) (p':form))
                       ==> (Prenex_right:form->form) (z:form) =
                           (g:form->form) (z:form))
              ==> (let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((?? :num->form->form)
                         (@(x':num).
                              ?(p:form).
                                  (?? :num->form->form) (x:num)
                                  (p':form) =
                                  (?? :num->form->form) (x':num)
                                  (p:form))
                        (@(p:form).
                             (?? :num->form->form) (x:num) (p':form) =
                             (?? :num->form->form)
                             (@(x':num).
                                  ?(p:form).
                                      (?? :num->form->form) (x:num)
                                      (p':form) =
                                      (?? :num->form->form) (x':num)
                                      (p:form))
                             (p:form)))) in
                   (?? :num->form->form) (y:num)
                   ((Prenex_right:form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((@(x':num).
                           ?(p:form).
                               (?? :num->form->form) (x:num) (p':form) =
                               (?? :num->form->form) (x':num) (p:form)),
                      (V:num->term) (y:num))
                    (V:num->term))
                   (@(p:form).
                        (?? :num->form->form) (x:num) (p':form) =
                        (?? :num->form->form)
                        (@(x':num).
                             ?(p:form).
                                 (?? :num->form->form) (x:num)
                                 (p':form) =
                                 (?? :num->form->form) (x':num)
                                 (p:form))
                        (p:form))))) =
                  (let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((?? :num->form->form)
                         (@(x':num).
                              ?(p:form).
                                  (?? :num->form->form) (x:num)
                                  (p':form) =
                                  (?? :num->form->form) (x':num)
                                  (p:form))
                        (@(p:form).
                             (?? :num->form->form) (x:num) (p':form) =
                             (?? :num->form->form)
                             (@(x':num).
                                  ?(p:form).
                                      (?? :num->form->form) (x:num)
                                      (p':form) =
                                      (?? :num->form->form) (x':num)
                                      (p:form))
                             (p:form)))) in
                   (?? :num->form->form) (y:num)
                   ((g:form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((@(x':num).
                           ?(p:form).
                               (?? :num->form->form) (x:num) (p':form) =
                               (?? :num->form->form) (x':num) (p:form)),
                      (V:num->term) (y:num))
                    (V:num->term))
                   (@(p:form).
                        (?? :num->form->form) (x:num) (p':form) =
                        (?? :num->form->form)
                        (@(x':num).
                             ?(p:form).
                                 (?? :num->form->form) (x:num)
                                 (p':form) =
                                 (?? :num->form->form) (x':num)
                                 (p:form))
                        (p:form))))) [20]
          proof
            let x be num;
            let p' be form;
            assume ~(?(x':num) (p:form).
                         (?? :num->form->form) (x:num) (p':form) =
                         (!! :num->form->form) (x':num) (p:form)) [21];
            assume !(z:form).
                     (size:form->num) (z:form) <
                     (size:form->num)
                     ((?? :num->form->form) (x:num) (p':form))
                     ==> (Prenex_right:form->form) (z:form) =
                         (g:form->form) (z:form) [22];
            (size:form->num) (p':form) < 3 + (size:form->num) (p':form) [23]
              by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),22,21;
            (size:form->num)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)))))
             (V:num->term))
            (p':form)) <
            (size:form->num) ((?? :num->form->form) (x:num) (p':form)) [24]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SIZE_FORMSUBST; SIZE]),22,21,23;
            (Prenex_right:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)))))
             (V:num->term))
            (p':form)) =
            (g:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)))))
             (V:num->term))
            (p':form)) [25]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),22,21,24;
            (?? :num->form->form)
            ((VARIANT:(num->bool)->num)
            ((FV:form->num->bool) (p:form) UNION
             (FV:form->num->bool)
             ((?? :num->form->form) (x:num) (p':form))))
            ((Prenex_right:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)))))
             (V:num->term))
            (p':form))) =
            (?? :num->form->form)
            ((VARIANT:(num->bool)->num)
            ((FV:form->num->bool) (p:form) UNION
             (FV:form->num->bool)
             ((?? :num->form->form) (x:num) (p':form))))
            ((g:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)))))
             (V:num->term))
            (p':form))) [26]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),22,21,25;
            (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))) in
             (?? :num->form->form) (y:num)
             ((Prenex_right:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (p':form)))) =
            (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))) in
             (?? :num->form->form) (y:num)
             ((g:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (p':form)))) [27]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),22,21,26;
            (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form)
                   (@(x':num).
                        ?(p:form).
                            (x:num) = (x':num) /\ (p':form) = (p:form))
                  (@(p:form).
                       (x:num) =
                       (@(x':num).
                            ?(p:form).
                                (x:num) = (x':num) /\
                                (p':form) = (p:form)) /\
                       (p':form) = (p:form)))) in
             (?? :num->form->form) (y:num)
             ((Prenex_right:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((@(x':num).
                     ?(p:form).
                         (x:num) = (x':num) /\ (p':form) = (p:form)),
                (V:num->term) (y:num))
              (V:num->term))
             (@(p:form).
                  (x:num) =
                  (@(x':num).
                       ?(p:form).
                           (x:num) = (x':num) /\ (p':form) = (p:form)) /\
                  (p':form) = (p:form))))) =
            (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form)
                   (@(x':num).
                        ?(p:form).
                            (x:num) = (x':num) /\ (p':form) = (p:form))
                  (@(p:form).
                       (x:num) =
                       (@(x':num).
                            ?(p:form).
                                (x:num) = (x':num) /\
                                (p':form) = (p:form)) /\
                       (p':form) = (p:form)))) in
             (?? :num->form->form) (y:num)
             ((g:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((@(x':num).
                     ?(p:form).
                         (x:num) = (x':num) /\ (p':form) = (p:form)),
                (V:num->term) (y:num))
              (V:num->term))
             (@(p:form).
                  (x:num) =
                  (@(x':num).
                       ?(p:form).
                           (x:num) = (x':num) /\ (p':form) = (p:form)) /\
                  (p':form) = (p:form))))) [28]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [RIGHT_EXISTS_AND_THM;
  EXISTS_REFL;
  GSYM EXISTS_REFL;
  SELECT_REFL;
  CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)]),22,21,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PRENEX_DISTINCT]),22,21,28;
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form)
                 (@(x:num).
                      ?(p:form).
                          (r:form) =
                          (?? :num->form->form) (x:num) (p:form))
                (@(p:form).
                     (r:form) =
                     (?? :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (?? :num->form->form) (x:num) (p:form))
                     (p:form)))) in
           (?? :num->form->form) (y:num)
           ((Prenex_right:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((@(x:num).
                   ?(p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)),
              (V:num->term) (y:num))
            (V:num->term))
           (@(p:form).
                (r:form) =
                (?? :num->form->form)
                (@(x:num).
                     ?(p:form).
                         (r:form) =
                         (?? :num->form->form) (x:num) (p:form))
                (p:form))))) =
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form)
                 (@(x:num).
                      ?(p:form).
                          (r:form) =
                          (?? :num->form->form) (x:num) (p:form))
                (@(p:form).
                     (r:form) =
                     (?? :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (?? :num->form->form) (x:num) (p:form))
                     (p:form)))) in
           (?? :num->form->form) (y:num)
           ((g:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((@(x:num).
                   ?(p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)),
              (V:num->term) (y:num))
            (V:num->term))
           (@(p:form).
                (r:form) =
                (?? :num->form->form)
                (@(x:num).
                     ?(p:form).
                         (r:form) =
                         (?? :num->form->form) (x:num) (p:form))
                (p:form))))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC))),4,17,19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,17,19,29;
        ~(?(x:num) (p:form).
              (r:form) = (?? :num->form->form) (x:num) (p:form))
        ==> (p:form) --> (r:form) =
            (if (F:bool)
             then let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool) (p:form) UNION
                       (FV:form->num->bool)
                       ((?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                       (@(p:form).
                            (r:form) =
                            (?? :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (r:form) =
                                     (?? :num->form->form) (x:num)
                                     (p:form))
                            (p:form)))) in
                  (?? :num->form->form) (y:num)
                  ((g:form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((@(x:num).
                          ?(p:form).
                              (r:form) =
                              (?? :num->form->form) (x:num) (p:form)),
                     (V:num->term) (y:num))
                   (V:num->term))
                  (@(p:form).
                       (r:form) =
                       (?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                       (p:form))))
             else (p:form) --> (r:form)) [30]
        proof
          assume ~(?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)) [31];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,17,31;
        (if ?(x:num) (p:form).
                (r:form) = (?? :num->form->form) (x:num) (p:form)
         then let (y:num) =
                  (VARIANT:(num->bool)->num)
                  ((FV:form->num->bool) (p:form) UNION
                   (FV:form->num->bool)
                   ((?? :num->form->form)
                    (@(x:num).
                         ?(p:form).
                             (r:form) =
                             (?? :num->form->form) (x:num) (p:form))
                   (@(p:form).
                        (r:form) =
                        (?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                        (p:form)))) in
              (?? :num->form->form) (y:num)
              ((Prenex_right:form->form)
              ((formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((@(x:num).
                      ?(p:form).
                          (r:form) =
                          (?? :num->form->form) (x:num) (p:form)),
                 (V:num->term) (y:num))
               (V:num->term))
              (@(p:form).
                   (r:form) =
                   (?? :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (?? :num->form->form) (x:num) (p:form))
                   (p:form))))
         else (p:form) --> (r:form)) =
        (if ?(x:num) (p:form).
                (r:form) = (?? :num->form->form) (x:num) (p:form)
         then let (y:num) =
                  (VARIANT:(num->bool)->num)
                  ((FV:form->num->bool) (p:form) UNION
                   (FV:form->num->bool)
                   ((?? :num->form->form)
                    (@(x:num).
                         ?(p:form).
                             (r:form) =
                             (?? :num->form->form) (x:num) (p:form))
                   (@(p:form).
                        (r:form) =
                        (?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                        (p:form)))) in
              (?? :num->form->form) (y:num)
              ((g:form->form)
              ((formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((@(x:num).
                      ?(p:form).
                          (r:form) =
                          (?? :num->form->form) (x:num) (p:form)),
                 (V:num->term) (y:num))
               (V:num->term))
              (@(p:form).
                   (r:form) =
                   (?? :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (?? :num->form->form) (x:num) (p:form))
                   (p:form))))
         else (p:form) --> (r:form)) [32]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,17,18,30;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,17,32;
      (if ?(x:num) (p:form).
              (r:form) = (!! :num->form->form) (x:num) (p:form)
       then let (y:num) =
                (VARIANT:(num->bool)->num)
                ((FV:form->num->bool) (p:form) UNION
                 (FV:form->num->bool)
                 ((!! :num->form->form)
                  (@(x:num).
                       ?(p:form).
                           (r:form) =
                           (!! :num->form->form) (x:num) (p:form))
                 (@(p:form).
                      (r:form) =
                      (!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                      (p:form)))) in
            (!! :num->form->form) (y:num)
            ((Prenex_right:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((@(x:num).
                    ?(p:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (p:form)),
               (V:num->term) (y:num))
             (V:num->term))
            (@(p:form).
                 (r:form) =
                 (!! :num->form->form)
                 (@(x:num).
                      ?(p:form).
                          (r:form) =
                          (!! :num->form->form) (x:num) (p:form))
                 (p:form))))
       else if ?(x:num) (p:form).
                   (r:form) = (?? :num->form->form) (x:num) (p:form)
            then let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                      (@(p:form).
                           (r:form) =
                           (?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                           (p:form)))) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_right:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((@(x:num).
                         ?(p:form).
                             (r:form) =
                             (?? :num->form->form) (x:num) (p:form)),
                    (V:num->term) (y:num))
                  (V:num->term))
                 (@(p:form).
                      (r:form) =
                      (?? :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (?? :num->form->form) (x:num) (p:form))
                      (p:form))))
            else (p:form) --> (r:form)) =
      (if ?(x:num) (p:form).
              (r:form) = (!! :num->form->form) (x:num) (p:form)
       then let (y:num) =
                (VARIANT:(num->bool)->num)
                ((FV:form->num->bool) (p:form) UNION
                 (FV:form->num->bool)
                 ((!! :num->form->form)
                  (@(x:num).
                       ?(p:form).
                           (r:form) =
                           (!! :num->form->form) (x:num) (p:form))
                 (@(p:form).
                      (r:form) =
                      (!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                      (p:form)))) in
            (!! :num->form->form) (y:num)
            ((g:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((@(x:num).
                    ?(p:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (p:form)),
               (V:num->term) (y:num))
             (V:num->term))
            (@(p:form).
                 (r:form) =
                 (!! :num->form->form)
                 (@(x:num).
                      ?(p:form).
                          (r:form) =
                          (!! :num->form->form) (x:num) (p:form))
                 (p:form))))
       else if ?(x:num) (p:form).
                   (r:form) = (?? :num->form->form) (x:num) (p:form)
            then let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                      (@(p:form).
                           (r:form) =
                           (?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                           (p:form)))) in
                 (?? :num->form->form) (y:num)
                 ((g:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((@(x:num).
                         ?(p:form).
                             (r:form) =
                             (?? :num->form->form) (x:num) (p:form)),
                    (V:num->term) (y:num))
                  (V:num->term))
                 (@(p:form).
                      (r:form) =
                      (?? :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (?? :num->form->form) (x:num) (p:form))
                      (p:form))))
            else (p:form) --> (r:form)) [33]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "?x p. r = !!x p")),4,5,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PPAT_DEF]),4,33;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SIZE_REC),3;
  !(Prenex_right:form->form->form).
      (!(p:form) (r:form).
           (Prenex_right:form->form->form) (p:form) (r:form) =
           (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
           (\(x:num) (q:form).
                let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (q:form))) in
                (!! :num->form->form) (y:num)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form))))
           (\(x:num) (q:form).
                let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (q:form))) in
                (?? :num->form->form) (y:num)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form))))
           (\(q:form). (p:form) --> (q:form))
           (r:form))
      ==> (?(Prenex_right:form->form->form).
               (!(p:form) (x:num) (q:form).
                    (Prenex_right:form->form->form) (p:form)
                    ((!! :num->form->form) (x:num) (q:form)) =
                    (let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((!! :num->form->form) (x:num) (q:form))) in
                     (!! :num->form->form) (y:num)
                     ((Prenex_right:form->form->form) (p:form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),(V:num->term) (y:num))
                      (V:num->term))
                     (q:form))))) /\
               (!(p:form) (x:num) (q:form).
                    (Prenex_right:form->form->form) (p:form)
                    ((?? :num->form->form) (x:num) (q:form)) =
                    (let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((?? :num->form->form) (x:num) (q:form))) in
                     (?? :num->form->form) (y:num)
                     ((Prenex_right:form->form->form) (p:form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),(V:num->term) (y:num))
                      (V:num->term))
                     (q:form))))) /\
               (!(p:form) (q:form).
                    (qfree:form->bool) (q:form)
                    ==> (Prenex_right:form->form->form) (p:form)
                        (q:form) =
                        (p:form) --> (q:form))) [34]
  proof
    let Prenex_right be form->form->form;
    assume !(p:form) (r:form).
               (Prenex_right:form->form->form) (p:form) (r:form) =
               (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
               (\(x:num) (q:form).
                    let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (q:form))) in
                    (!! :num->form->form) (y:num)
                    ((Prenex_right:form->form->form) (p:form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form))))
               (\(x:num) (q:form).
                    let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (q:form))) in
                    (?? :num->form->form) (y:num)
                    ((Prenex_right:form->form->form) (p:form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form))))
               (\(q:form). (p:form) --> (q:form))
               (r:form) [35];
    !(p:form) (q:form) (x:num).
        (Prenex_right:form->form->form) (p:form)
        ((!! :num->form->form) (x:num) (q:form)) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form) (x:num) (q:form))) in
         (!! :num->form->form) (y:num)
         ((Prenex_right:form->form->form) (p:form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form)))) [36]
    proof
      let p q be form;
      let x be num;
      (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
      (\(x:num) (q:form).
           let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((!! :num->form->form) (x:num) (q:form))) in
           (!! :num->form->form) (y:num)
           ((Prenex_right:form->form->form) (p:form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))))
      (\(x:num) (q:form).
           let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (q:form))) in
           (?? :num->form->form) (y:num)
           ((Prenex_right:form->form->form) (p:form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))))
      (\(q:form). (p:form) --> (q:form))
      ((!! :num->form->form) (x:num) (q:form)) =
      (let (y:num) =
           (VARIANT:(num->bool)->num)
           ((FV:form->num->bool) (p:form) UNION
            (FV:form->num->bool)
            ((!! :num->form->form) (x:num) (q:form))) in
       (!! :num->form->form) (y:num)
       ((Prenex_right:form->form->form) (p:form)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form)))) [37] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PPAT]),35;
      (Prenex_right:form->form->form) (p:form)
      ((!! :num->form->form) (x:num) (q:form)) =
      (let (y:num) =
           (VARIANT:(num->bool)->num)
           ((FV:form->num->bool) (p:form) UNION
            (FV:form->num->bool)
            ((!! :num->form->form) (x:num) (q:form))) in
       (!! :num->form->form) (y:num)
       ((Prenex_right:form->form->form) (p:form)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form)))) [38]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th])),35,37;
    qed by MIZ3_HOL_BRANCHES [""] 1 (TRY DISCH_TAC),35,38;
    !(p:form) (x:num) (q:form).
        (Prenex_right:form->form->form) (p:form)
        ((!! :num->form->form) (x:num) (q:form)) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((!! :num->form->form) (x:num) (q:form))) in
         (!! :num->form->form) (y:num)
         ((Prenex_right:form->form->form) (p:form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form)))) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),35,36;
    !(p:form) (q:form) (x:num).
        (Prenex_right:form->form->form) (p:form)
        ((?? :num->form->form) (x:num) (q:form)) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((?? :num->form->form) (x:num) (q:form))) in
         (?? :num->form->form) (y:num)
         ((Prenex_right:form->form->form) (p:form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form)))) [40]
    proof
      let p q be form;
      let x be num;
      (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
      (\(x:num) (q:form).
           let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((!! :num->form->form) (x:num) (q:form))) in
           (!! :num->form->form) (y:num)
           ((Prenex_right:form->form->form) (p:form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))))
      (\(x:num) (q:form).
           let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool) (p:form) UNION
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (q:form))) in
           (?? :num->form->form) (y:num)
           ((Prenex_right:form->form->form) (p:form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))))
      (\(q:form). (p:form) --> (q:form))
      ((?? :num->form->form) (x:num) (q:form)) =
      (let (y:num) =
           (VARIANT:(num->bool)->num)
           ((FV:form->num->bool) (p:form) UNION
            (FV:form->num->bool)
            ((?? :num->form->form) (x:num) (q:form))) in
       (?? :num->form->form) (y:num)
       ((Prenex_right:form->form->form) (p:form)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form)))) [41] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PPAT]),35;
      (Prenex_right:form->form->form) (p:form)
      ((?? :num->form->form) (x:num) (q:form)) =
      (let (y:num) =
           (VARIANT:(num->bool)->num)
           ((FV:form->num->bool) (p:form) UNION
            (FV:form->num->bool)
            ((?? :num->form->form) (x:num) (q:form))) in
       (?? :num->form->form) (y:num)
       ((Prenex_right:form->form->form) (p:form)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form)))) [42]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th])),35,41;
    qed by MIZ3_HOL_BRANCHES [""] 1 (TRY DISCH_TAC),35,42;
    !(p:form) (x:num) (q:form).
        (Prenex_right:form->form->form) (p:form)
        ((?? :num->form->form) (x:num) (q:form)) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool) (p:form) UNION
              (FV:form->num->bool)
              ((?? :num->form->form) (x:num) (q:form))) in
         (?? :num->form->form) (y:num)
         ((Prenex_right:form->form->form) (p:form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form)))) [43]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),35,40;
    !(p:form) (q:form).
        (qfree:form->bool) (q:form)
        ==> (Prenex_right:form->form->form) (p:form) (q:form) =
            (p:form) --> (q:form) [44]
    proof
      let p q be form;
      (qfree:form->bool) (q:form)
      ==> (Prenex_right:form->form->form) (p:form) (q:form) =
          (p:form) --> (q:form) [45]
      proof
        assume (qfree:form->bool) (q:form) [46];
        (?(x:num) (p:form).
             (q:form) = (!! :num->form->form) (x:num) (p:form))
        ==> (qfree:form->bool) (q:form)
        ==> (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (q:form) =
                            (!! :num->form->form) (x:num) (p:form))
                  (@(p:form).
                       (q:form) =
                       (!! :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (q:form) =
                                (!! :num->form->form) (x:num) (p:form))
                       (p:form)))) in
             (!! :num->form->form) (y:num)
             ((Prenex_right:form->form->form) (p:form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((@(x:num).
                     ?(p:form).
                         (q:form) =
                         (!! :num->form->form) (x:num) (p:form)),
                (V:num->term) (y:num))
              (V:num->term))
             (@(p:form).
                  (q:form) =
                  (!! :num->form->form)
                  (@(x:num).
                       ?(p:form).
                           (q:form) =
                           (!! :num->form->form) (x:num) (p:form))
                  (p:form))))) =
            (p:form) --> (q:form) [47]
        proof
          assume ?(x:num) (p:form).
                     (q:form) = (!! :num->form->form) (x:num) (p:form) [48];
          !(x:num) (p':form).
              (q:form) = (!! :num->form->form) (x:num) (p':form)
              ==> (qfree:form->bool) (q:form)
              ==> (let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((!! :num->form->form)
                         (@(x:num).
                              ?(p:form).
                                  (q:form) =
                                  (!! :num->form->form) (x:num)
                                  (p:form))
                        (@(p:form).
                             (q:form) =
                             (!! :num->form->form)
                             (@(x:num).
                                  ?(p:form).
                                      (q:form) =
                                      (!! :num->form->form) (x:num)
                                      (p:form))
                             (p:form)))) in
                   (!! :num->form->form) (y:num)
                   ((Prenex_right:form->form->form) (p:form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((@(x:num).
                           ?(p:form).
                               (q:form) =
                               (!! :num->form->form) (x:num) (p:form)),
                      (V:num->term) (y:num))
                    (V:num->term))
                   (@(p:form).
                        (q:form) =
                        (!! :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (q:form) =
                                 (!! :num->form->form) (x:num) (p:form))
                        (p:form))))) =
                  (p:form) --> (q:form) [49]
          proof
            let x be num;
            let p' be form;
            assume (q:form) = (!! :num->form->form) (x:num) (p':form) [50];
          qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [QFREE]),50;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM STRIP_ASSUME_TAC),48,49;
        ~(?(x:num) (p:form).
              (q:form) = (!! :num->form->form) (x:num) (p:form))
        ==> (qfree:form->bool) (q:form)
        ==> (if ?(x:num) (p:form).
                    (q:form) = (?? :num->form->form) (x:num) (p:form)
             then let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool) (p:form) UNION
                       (FV:form->num->bool)
                       ((?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (q:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                       (@(p:form).
                            (q:form) =
                            (?? :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (q:form) =
                                     (?? :num->form->form) (x:num)
                                     (p:form))
                            (p:form)))) in
                  (?? :num->form->form) (y:num)
                  ((Prenex_right:form->form->form) (p:form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((@(x:num).
                          ?(p:form).
                              (q:form) =
                              (?? :num->form->form) (x:num) (p:form)),
                     (V:num->term) (y:num))
                   (V:num->term))
                  (@(p:form).
                       (q:form) =
                       (?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (q:form) =
                                (?? :num->form->form) (x:num) (p:form))
                       (p:form))))
             else (p:form) --> (q:form)) =
            (p:form) --> (q:form) [51]
        proof
          assume ~(?(x:num) (p:form).
                       (q:form) =
                       (!! :num->form->form) (x:num) (p:form)) [52];
          (?(x:num) (p:form).
               (q:form) = (?? :num->form->form) (x:num) (p:form))
          ==> (qfree:form->bool) (q:form)
          ==> (let (y:num) =
                   (VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (q:form) =
                              (?? :num->form->form) (x:num) (p:form))
                    (@(p:form).
                         (q:form) =
                         (?? :num->form->form)
                         (@(x:num).
                              ?(p:form).
                                  (q:form) =
                                  (?? :num->form->form) (x:num)
                                  (p:form))
                         (p:form)))) in
               (?? :num->form->form) (y:num)
               ((Prenex_right:form->form->form) (p:form)
               ((formsubst:(num->term)->form->form)
                ((valmod:num#term->(num->term)->num->term)
                 ((@(x:num).
                       ?(p:form).
                           (q:form) =
                           (?? :num->form->form) (x:num) (p:form)),
                  (V:num->term) (y:num))
                (V:num->term))
               (@(p:form).
                    (q:form) =
                    (?? :num->form->form)
                    (@(x:num).
                         ?(p:form).
                             (q:form) =
                             (?? :num->form->form) (x:num) (p:form))
                    (p:form))))) =
              (p:form) --> (q:form) [53]
          proof
            assume ?(x:num) (p:form).
                     (q:form) = (?? :num->form->form) (x:num) (p:form) [54];
            !(x:num) (p':form).
                (q:form) = (?? :num->form->form) (x:num) (p':form)
                ==> (qfree:form->bool) (q:form)
                ==> (let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (q:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (q:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (q:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form)))) in
                     (?? :num->form->form) (y:num)
                     ((Prenex_right:form->form->form) (p:form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (q:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (q:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (q:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))) =
                    (p:form) --> (q:form) [55]
            proof
              let x be num;
              let p' be form;
              assume (q:form) = (?? :num->form->form) (x:num) (p':form) [56];
            qed
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [QFREE]),52,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM STRIP_ASSUME_TAC),52,54,55;
          ~(?(x:num) (p:form).
                (q:form) = (?? :num->form->form) (x:num) (p:form))
          ==> (qfree:form->bool) (q:form)
          ==> (p:form) --> (q:form) = (p:form) --> (q:form) [57]
          proof
            assume ~(?(x:num) (p:form).
                         (q:form) =
                         (?? :num->form->form) (x:num) (p:form)) [58];
            (qfree:form->bool) (q:form)
            ==> (p:form) --> (q:form) = (p:form) --> (q:form) [59]
              by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC []),52,58;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),52,58,59;
          (qfree:form->bool) (q:form)
          ==> (if ?(x:num) (p:form).
                      (q:form) = (?? :num->form->form) (x:num) (p:form)
               then let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (q:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                         (@(p:form).
                              (q:form) =
                              (?? :num->form->form)
                              (@(x:num).
                                   ?(p:form).
                                       (q:form) =
                                       (?? :num->form->form) (x:num)
                                       (p:form))
                              (p:form)))) in
                    (?? :num->form->form) (y:num)
                    ((Prenex_right:form->form->form) (p:form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((@(x:num).
                            ?(p:form).
                                (q:form) =
                                (?? :num->form->form) (x:num) (p:form)),
                       (V:num->term) (y:num))
                     (V:num->term))
                    (@(p:form).
                         (q:form) =
                         (?? :num->form->form)
                         (@(x:num).
                              ?(p:form).
                                  (q:form) =
                                  (?? :num->form->form) (x:num)
                                  (p:form))
                         (p:form))))
               else (p:form) --> (q:form)) =
              (p:form) --> (q:form) [60]
            by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),52,53,57;
        qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),52,60;
        (qfree:form->bool) (q:form)
        ==> (if ?(x:num) (p:form).
                    (q:form) = (!! :num->form->form) (x:num) (p:form)
             then let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool) (p:form) UNION
                       (FV:form->num->bool)
                       ((!! :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (q:form) =
                                 (!! :num->form->form) (x:num) (p:form))
                       (@(p:form).
                            (q:form) =
                            (!! :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (q:form) =
                                     (!! :num->form->form) (x:num)
                                     (p:form))
                            (p:form)))) in
                  (!! :num->form->form) (y:num)
                  ((Prenex_right:form->form->form) (p:form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((@(x:num).
                          ?(p:form).
                              (q:form) =
                              (!! :num->form->form) (x:num) (p:form)),
                     (V:num->term) (y:num))
                   (V:num->term))
                  (@(p:form).
                       (q:form) =
                       (!! :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (q:form) =
                                (!! :num->form->form) (x:num) (p:form))
                       (p:form))))
             else if ?(x:num) (p:form).
                         (q:form) =
                         (?? :num->form->form) (x:num) (p:form)
                  then let (y:num) =
                           (VARIANT:(num->bool)->num)
                           ((FV:form->num->bool) (p:form) UNION
                            (FV:form->num->bool)
                            ((?? :num->form->form)
                             (@(x:num).
                                  ?(p:form).
                                      (q:form) =
                                      (?? :num->form->form) (x:num)
                                      (p:form))
                            (@(p:form).
                                 (q:form) =
                                 (?? :num->form->form)
                                 (@(x:num).
                                      ?(p:form).
                                          (q:form) =
                                          (?? :num->form->form) (x:num)
                                          (p:form))
                                 (p:form)))) in
                       (?? :num->form->form) (y:num)
                       ((Prenex_right:form->form->form) (p:form)
                       ((formsubst:(num->term)->form->form)
                        ((valmod:num#term->(num->term)->num->term)
                         ((@(x:num).
                               ?(p:form).
                                   (q:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form)),
                          (V:num->term) (y:num))
                        (V:num->term))
                       (@(p:form).
                            (q:form) =
                            (?? :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (q:form) =
                                     (?? :num->form->form) (x:num)
                                     (p:form))
                            (p:form))))
                  else (p:form) --> (q:form)) =
            (p:form) --> (q:form) [61]
          by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),47,51;
        (qfree:form->bool) (q:form)
        ==> (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form))) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form))) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(q:form). (p:form) --> (q:form))
            (q:form) =
            (p:form) --> (q:form) [62]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PPAT_DEF]),35,61;
        (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
        (\(x:num) (q:form).
             let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (q:form))) in
             (!! :num->form->form) (y:num)
             ((Prenex_right:form->form->form) (p:form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (q:form))))
        (\(x:num) (q:form).
             let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (q:form))) in
             (?? :num->form->form) (y:num)
             ((Prenex_right:form->form->form) (p:form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (q:form))))
        (\(q:form). (p:form) --> (q:form))
        (q:form) =
        (p:form) --> (q:form) [63]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "qfree q")),35,46,62;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th])),35,46,63;
    qed by MIZ3_HOL_BRANCHES [""] 1 (TRY DISCH_TAC),35,45;
    (!(p:form) (x:num) (q:form).
         (Prenex_right:form->form->form) (p:form)
         ((!! :num->form->form) (x:num) (q:form)) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) UNION
               (FV:form->num->bool)
               ((!! :num->form->form) (x:num) (q:form))) in
          (!! :num->form->form) (y:num)
          ((Prenex_right:form->form->form) (p:form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
          (q:form))))) /\
    (!(p:form) (x:num) (q:form).
         (Prenex_right:form->form->form) (p:form)
         ((?? :num->form->form) (x:num) (q:form)) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) UNION
               (FV:form->num->bool)
               ((?? :num->form->form) (x:num) (q:form))) in
          (?? :num->form->form) (y:num)
          ((Prenex_right:form->form->form) (p:form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
          (q:form))))) /\
    (!(p:form) (q:form).
         (qfree:form->bool) (q:form)
         ==> (Prenex_right:form->form->form) (p:form) (q:form) =
             (p:form) --> (q:form)) [64]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),35,39,43,44;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "Prenex_right:form->form->form")),35,64;
  (?(Prenex_right:form->form->form).
       !(p:form) (r:form).
           (Prenex_right:form->form->form) (p:form) (r:form) =
           (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
           (\(x:num) (q:form).
                let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (q:form))) in
                (!! :num->form->form) (y:num)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form))))
           (\(x:num) (q:form).
                let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (q:form))) in
                (?? :num->form->form) (y:num)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form))))
           (\(q:form). (p:form) --> (q:form))
           (r:form))
  ==> (?(Prenex_right:form->form->form).
           (!(p:form) (x:num) (q:form).
                (Prenex_right:form->form->form) (p:form)
                ((!! :num->form->form) (x:num) (q:form)) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form))) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))) /\
           (!(p:form) (x:num) (q:form).
                (Prenex_right:form->form->form) (p:form)
                ((?? :num->form->form) (x:num) (q:form)) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form))) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))) /\
           (!(p:form) (q:form).
                (qfree:form->bool) (q:form)
                ==> (Prenex_right:form->form->form) (p:form) (q:form) =
                    (p:form) --> (q:form))) [65]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "Prenex_right:form->form->form"))),34;
  (!(p:form).
       ?(Prenex_right:form->form).
           !(r:form).
               (Prenex_right:form->form) (r:form) =
               (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
               (\(x:num) (q:form).
                    let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (q:form))) in
                    (!! :num->form->form) (y:num)
                    ((Prenex_right:form->form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form))))
               (\(x:num) (q:form).
                    let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (q:form))) in
                    (?? :num->form->form) (y:num)
                    ((Prenex_right:form->form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form))))
               (\(q:form). (p:form) --> (q:form))
               (r:form))
  ==> (?(Prenex_right:form->form->form).
           (!(p:form) (x:num) (q:form).
                (Prenex_right:form->form->form) (p:form)
                ((!! :num->form->form) (x:num) (q:form)) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form))) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))) /\
           (!(p:form) (x:num) (q:form).
                (Prenex_right:form->form->form) (p:form)
                ((?? :num->form->form) (x:num) (q:form)) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form))) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))) /\
           (!(p:form) (q:form).
                (qfree:form->bool) (q:form)
                ==> (Prenex_right:form->form->form) (p:form) (q:form) =
                    (p:form) --> (q:form))) [66]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (GEN_REWRITE_RULE I [SKOLEM_THM]))),65;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!p. ?Prenex_right. !r. Prenex_right r =\n           PPAT (\\x q. let y = VARIANT(FV(p) UNION FV(!!x q)) in\n                 !!y (Prenex_right (formsubst (valmod (x,V y) V) q)))\n                (\\x q. let y = VARIANT(FV(p) UNION FV(??x q)) in\n                 ??y (Prenex_right (formsubst (valmod (x,V y) V) q)))\n                (\\q. p --> q) r")
  MP_TAC),2,66;
|miz}));;

let PRENEX_RIGHT = new_specification ["Prenex_right"] PRENEX_RIGHT_EXISTENCE;;

let PRENEX_LEFT_EXISTENCE = Miz3_inline.prove
 (`?Prenex_left.
        (!p x q. Prenex_left (!!x q) p =
                   let y = VARIANT(FV(!!x q) UNION FV(p)) in
                   ??y (Prenex_left (formsubst (valmod (x,V y) V) q) p)) /\
        (!p x q. Prenex_left (??x q) p =
                   let y = VARIANT(FV(??x q) UNION FV(p)) in
                   !!y (Prenex_left (formsubst (valmod (x,V y) V) q) p)) /\
        (!p q. qfree q ==> (Prenex_left q p = Prenex_right q p))`,
  ("@binding:Logic/prenex.ml:293:4:PRENEX_LEFT_EXISTENCE:0", {miz|?(Prenex_left:form->form->form).
    (!(p:form) (x:num) (q:form).
         (Prenex_left:form->form->form)
         ((!! :num->form->form) (x:num) (q:form))
         (p:form) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
               ((!! :num->form->form) (x:num) (q:form)) UNION
               (FV:form->num->bool) (p:form)) in
          (?? :num->form->form) (y:num)
          ((Prenex_left:form->form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))
          (p:form)))) /\
    (!(p:form) (x:num) (q:form).
         (Prenex_left:form->form->form)
         ((?? :num->form->form) (x:num) (q:form))
         (p:form) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
               ((?? :num->form->form) (x:num) (q:form)) UNION
               (FV:form->num->bool) (p:form)) in
          (!! :num->form->form) (y:num)
          ((Prenex_left:form->form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))
          (p:form)))) /\
    (!(p:form) (q:form).
         (qfree:form->bool) (q:form)
         ==> (Prenex_left:form->form->form) (q:form) (p:form) =
             (Prenex_right:form->form->form) (q:form) (p:form)) [1]
proof
  !(p:form).
      ?(Prenex_left:form->form).
          !(r:form).
              (Prenex_left:form->form) (r:form) =
              (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
              (\(x:num) (q:form).
                   let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                        ((!! :num->form->form) (x:num) (q:form)) UNION
                        (FV:form->num->bool) (p:form)) in
                   (?? :num->form->form) (y:num)
                   ((Prenex_left:form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                    (V:num->term))
                   (q:form))))
              (\(x:num) (q:form).
                   let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                        ((?? :num->form->form) (x:num) (q:form)) UNION
                        (FV:form->num->bool) (p:form)) in
                   (!! :num->form->form) (y:num)
                   ((Prenex_left:form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                    (V:num->term))
                   (q:form))))
              (\(q:form).
                   (Prenex_right:form->form->form) (q:form) (p:form))
              (r:form) [2]
  proof
    let p be form;
    !(Prenex_left:form->form) (g:form->form) (r:form).
        (!(z:form).
             (size:form->num) (z:form) < (size:form->num) (r:form)
             ==> (Prenex_left:form->form) (z:form) =
                 (g:form->form) (z:form))
        ==> (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_left:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_left:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(q:form).
                 (Prenex_right:form->form->form) (q:form) (p:form))
            (r:form) =
            (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (?? :num->form->form) (y:num)
                 ((g:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (!! :num->form->form) (y:num)
                 ((g:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(q:form).
                 (Prenex_right:form->form->form) (q:form) (p:form))
            (r:form) [3]
    proof
      let Prenex_left g be form->form;
      let r be form;
      assume !(z:form).
                 (size:form->num) (z:form) < (size:form->num) (r:form)
                 ==> (Prenex_left:form->form) (z:form) =
                     (g:form->form) (z:form) [4];
      (?(x:num) (p:form).
           (r:form) = (!! :num->form->form) (x:num) (p:form))
      ==> (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                     (@(p:form).
                          (r:form) =
                          (!! :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (!! :num->form->form) (x:num)
                                   (p:form))
                          (p:form))) UNION
                     (FV:form->num->bool) (p:form)) in
                (?? :num->form->form) (y:num)
                ((Prenex_left:form->form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form)),
                   (V:num->term) (y:num))
                 (V:num->term))
                (@(p:form).
                     (r:form) =
                     (!! :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (!! :num->form->form) (x:num) (p:form))
                     (p:form))))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (r:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (r:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form))) UNION
                          (FV:form->num->bool) (p:form)) in
                     (!! :num->form->form) (y:num)
                     ((Prenex_left:form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (r:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))
                else (Prenex_right:form->form->form) (r:form) (p:form)) =
          (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                     (@(p:form).
                          (r:form) =
                          (!! :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (!! :num->form->form) (x:num)
                                   (p:form))
                          (p:form))) UNION
                     (FV:form->num->bool) (p:form)) in
                (?? :num->form->form) (y:num)
                ((g:form->form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form)),
                   (V:num->term) (y:num))
                 (V:num->term))
                (@(p:form).
                     (r:form) =
                     (!! :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (!! :num->form->form) (x:num) (p:form))
                     (p:form))))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (r:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (r:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form))) UNION
                          (FV:form->num->bool) (p:form)) in
                     (!! :num->form->form) (y:num)
                     ((g:form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (r:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))
                else (Prenex_right:form->form->form) (r:form) (p:form)) [5]
      proof
        assume ?(x:num) (p:form).
                   (r:form) = (!! :num->form->form) (x:num) (p:form) [6];
        !(x:num) (p':form).
            (!(z:form).
                 (size:form->num) (z:form) <
                 (size:form->num)
                 ((!! :num->form->form) (x:num) (p':form))
                 ==> (Prenex_left:form->form) (z:form) =
                     (g:form->form) (z:form))
            ==> (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form)
                       (@(x':num).
                            ?(p:form).
                                (!! :num->form->form) (x:num) (p':form) =
                                (!! :num->form->form) (x':num) (p:form))
                      (@(p:form).
                           (!! :num->form->form) (x:num) (p':form) =
                           (!! :num->form->form)
                           (@(x':num).
                                ?(p:form).
                                    (!! :num->form->form) (x:num)
                                    (p':form) =
                                    (!! :num->form->form) (x':num)
                                    (p:form))
                           (p:form))) UNION
                      (FV:form->num->bool) (p:form)) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_left:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((@(x':num).
                         ?(p:form).
                             (!! :num->form->form) (x:num) (p':form) =
                             (!! :num->form->form) (x':num) (p:form)),
                    (V:num->term) (y:num))
                  (V:num->term))
                 (@(p:form).
                      (!! :num->form->form) (x:num) (p':form) =
                      (!! :num->form->form)
                      (@(x':num).
                           ?(p:form).
                               (!! :num->form->form) (x:num) (p':form) =
                               (!! :num->form->form) (x':num) (p:form))
                      (p:form))))) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form)
                       (@(x':num).
                            ?(p:form).
                                (!! :num->form->form) (x:num) (p':form) =
                                (!! :num->form->form) (x':num) (p:form))
                      (@(p:form).
                           (!! :num->form->form) (x:num) (p':form) =
                           (!! :num->form->form)
                           (@(x':num).
                                ?(p:form).
                                    (!! :num->form->form) (x:num)
                                    (p':form) =
                                    (!! :num->form->form) (x':num)
                                    (p:form))
                           (p:form))) UNION
                      (FV:form->num->bool) (p:form)) in
                 (?? :num->form->form) (y:num)
                 ((g:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((@(x':num).
                         ?(p:form).
                             (!! :num->form->form) (x:num) (p':form) =
                             (!! :num->form->form) (x':num) (p:form)),
                    (V:num->term) (y:num))
                  (V:num->term))
                 (@(p:form).
                      (!! :num->form->form) (x:num) (p':form) =
                      (!! :num->form->form)
                      (@(x':num).
                           ?(p:form).
                               (!! :num->form->form) (x:num) (p':form) =
                               (!! :num->form->form) (x':num) (p:form))
                      (p:form))))) [7]
        proof
          let x be num;
          let p' be form;
          assume !(z:form).
                     (size:form->num) (z:form) <
                     (size:form->num)
                     ((!! :num->form->form) (x:num) (p':form))
                     ==> (Prenex_left:form->form) (z:form) =
                         (g:form->form) (z:form) [8];
          (size:form->num) (p':form) < 1 + (size:form->num) (p':form) [9]
            by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),8;
          (size:form->num)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)) UNION
              (FV:form->num->bool) (p:form))))
           (V:num->term))
          (p':form)) <
          (size:form->num) ((!! :num->form->form) (x:num) (p':form)) [10]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SIZE_FORMSUBST; SIZE]),8,9;
          (Prenex_left:form->form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)) UNION
              (FV:form->num->bool) (p:form))))
           (V:num->term))
          (p':form)) =
          (g:form->form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)) UNION
              (FV:form->num->bool) (p:form))))
           (V:num->term))
          (p':form)) [11]
            by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM MATCH_MP_TAC),8,10;
          (?? :num->form->form)
          ((VARIANT:(num->bool)->num)
          ((FV:form->num->bool)
           ((!! :num->form->form) (x:num) (p':form)) UNION
           (FV:form->num->bool) (p:form)))
          ((Prenex_left:form->form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)) UNION
              (FV:form->num->bool) (p:form))))
           (V:num->term))
          (p':form))) =
          (?? :num->form->form)
          ((VARIANT:(num->bool)->num)
          ((FV:form->num->bool)
           ((!! :num->form->form) (x:num) (p':form)) UNION
           (FV:form->num->bool) (p:form)))
          ((g:form->form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             ((VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form) (x:num) (p':form)) UNION
              (FV:form->num->bool) (p:form))))
           (V:num->term))
          (p':form))) [12]
            by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),8,11;
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((!! :num->form->form) (x:num) (p':form)) UNION
                (FV:form->num->bool) (p:form)) in
           (?? :num->form->form) (y:num)
           ((Prenex_left:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (p':form)))) =
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((!! :num->form->form) (x:num) (p':form)) UNION
                (FV:form->num->bool) (p:form)) in
           (?? :num->form->form) (y:num)
           ((g:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (p':form)))) [13]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),8,12;
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((!! :num->form->form)
                 (@(x':num).
                      ?(p:form).
                          (x:num) = (x':num) /\ (p':form) = (p:form))
                (@(p:form).
                     (x:num) =
                     (@(x':num).
                          ?(p:form).
                              (x:num) = (x':num) /\
                              (p':form) = (p:form)) /\
                     (p':form) = (p:form))) UNION
                (FV:form->num->bool) (p:form)) in
           (?? :num->form->form) (y:num)
           ((Prenex_left:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((@(x':num).
                   ?(p:form).
                       (x:num) = (x':num) /\ (p':form) = (p:form)),
              (V:num->term) (y:num))
            (V:num->term))
           (@(p:form).
                (x:num) =
                (@(x':num).
                     ?(p:form).
                         (x:num) = (x':num) /\ (p':form) = (p:form)) /\
                (p':form) = (p:form))))) =
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((!! :num->form->form)
                 (@(x':num).
                      ?(p:form).
                          (x:num) = (x':num) /\ (p':form) = (p:form))
                (@(p:form).
                     (x:num) =
                     (@(x':num).
                          ?(p:form).
                              (x:num) = (x':num) /\
                              (p':form) = (p:form)) /\
                     (p':form) = (p:form))) UNION
                (FV:form->num->bool) (p:form)) in
           (?? :num->form->form) (y:num)
           ((g:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((@(x':num).
                   ?(p:form).
                       (x:num) = (x':num) /\ (p':form) = (p:form)),
              (V:num->term) (y:num))
            (V:num->term))
           (@(p:form).
                (x:num) =
                (@(x':num).
                     ?(p:form).
                         (x:num) = (x':num) /\ (p':form) = (p:form)) /\
                (p':form) = (p:form))))) [14]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [RIGHT_EXISTS_AND_THM;
  EXISTS_REFL;
  GSYM EXISTS_REFL;
  SELECT_REFL;
  CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)]),8,13;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),8,14;
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form)
               (@(x:num).
                    ?(p:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (p:form))
              (@(p:form).
                   (r:form) =
                   (!! :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form))
                   (p:form))) UNION
              (FV:form->num->bool) (p:form)) in
         (?? :num->form->form) (y:num)
         ((Prenex_left:form->form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((@(x:num).
                 ?(p:form).
                     (r:form) = (!! :num->form->form) (x:num) (p:form)),
            (V:num->term) (y:num))
          (V:num->term))
         (@(p:form).
              (r:form) =
              (!! :num->form->form)
              (@(x:num).
                   ?(p:form).
                       (r:form) =
                       (!! :num->form->form) (x:num) (p:form))
              (p:form))))) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form)
               (@(x:num).
                    ?(p:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (p:form))
              (@(p:form).
                   (r:form) =
                   (!! :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form))
                   (p:form))) UNION
              (FV:form->num->bool) (p:form)) in
         (?? :num->form->form) (y:num)
         ((g:form->form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((@(x:num).
                 ?(p:form).
                     (r:form) = (!! :num->form->form) (x:num) (p:form)),
            (V:num->term) (y:num))
          (V:num->term))
         (@(p:form).
              (r:form) =
              (!! :num->form->form)
              (@(x:num).
                   ?(p:form).
                       (r:form) =
                       (!! :num->form->form) (x:num) (p:form))
              (p:form))))) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC))),4,6,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,15;
      ~(?(x:num) (p:form).
            (r:form) = (!! :num->form->form) (x:num) (p:form))
      ==> (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                     (@(p:form).
                          (r:form) =
                          (!! :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (!! :num->form->form) (x:num)
                                   (p:form))
                          (p:form))) UNION
                     (FV:form->num->bool) (p:form)) in
                (?? :num->form->form) (y:num)
                ((Prenex_left:form->form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form)),
                   (V:num->term) (y:num))
                 (V:num->term))
                (@(p:form).
                     (r:form) =
                     (!! :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (!! :num->form->form) (x:num) (p:form))
                     (p:form))))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (r:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (r:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form))) UNION
                          (FV:form->num->bool) (p:form)) in
                     (!! :num->form->form) (y:num)
                     ((Prenex_left:form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (r:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))
                else (Prenex_right:form->form->form) (r:form) (p:form)) =
          (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                     (@(p:form).
                          (r:form) =
                          (!! :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (!! :num->form->form) (x:num)
                                   (p:form))
                          (p:form))) UNION
                     (FV:form->num->bool) (p:form)) in
                (?? :num->form->form) (y:num)
                ((g:form->form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((@(x:num).
                        ?(p:form).
                            (r:form) =
                            (!! :num->form->form) (x:num) (p:form)),
                   (V:num->term) (y:num))
                 (V:num->term))
                (@(p:form).
                     (r:form) =
                     (!! :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (!! :num->form->form) (x:num) (p:form))
                     (p:form))))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (r:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (r:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form))) UNION
                          (FV:form->num->bool) (p:form)) in
                     (!! :num->form->form) (y:num)
                     ((g:form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (r:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (r:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))
                else (Prenex_right:form->form->form) (r:form) (p:form)) [16]
      proof
        assume ~(?(x:num) (p:form).
                     (r:form) = (!! :num->form->form) (x:num) (p:form)) [17];
        (?(x:num) (p:form).
             (r:form) = (?? :num->form->form) (x:num) (p:form))
        ==> (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (?? :num->form->form) (x:num) (p:form))
                  (@(p:form).
                       (r:form) =
                       (?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                       (p:form))) UNION
                  (FV:form->num->bool) (p:form)) in
             (!! :num->form->form) (y:num)
             ((Prenex_left:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((@(x:num).
                     ?(p:form).
                         (r:form) =
                         (?? :num->form->form) (x:num) (p:form)),
                (V:num->term) (y:num))
              (V:num->term))
             (@(p:form).
                  (r:form) =
                  (?? :num->form->form)
                  (@(x:num).
                       ?(p:form).
                           (r:form) =
                           (?? :num->form->form) (x:num) (p:form))
                  (p:form))))) =
            (if (T:bool)
             then let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool)
                       ((?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                       (@(p:form).
                            (r:form) =
                            (?? :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (r:form) =
                                     (?? :num->form->form) (x:num)
                                     (p:form))
                            (p:form))) UNION
                       (FV:form->num->bool) (p:form)) in
                  (!! :num->form->form) (y:num)
                  ((g:form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((@(x:num).
                          ?(p:form).
                              (r:form) =
                              (?? :num->form->form) (x:num) (p:form)),
                     (V:num->term) (y:num))
                   (V:num->term))
                  (@(p:form).
                       (r:form) =
                       (?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                       (p:form))))
             else (Prenex_right:form->form->form) (r:form) (p:form)) [18]
        proof
          assume ?(x:num) (p:form).
                     (r:form) = (?? :num->form->form) (x:num) (p:form) [19];
          !(x:num) (p':form).
              ~(?(x':num) (p:form).
                    (?? :num->form->form) (x:num) (p':form) =
                    (!! :num->form->form) (x':num) (p:form))
              ==> (!(z:form).
                       (size:form->num) (z:form) <
                       (size:form->num)
                       ((?? :num->form->form) (x:num) (p':form))
                       ==> (Prenex_left:form->form) (z:form) =
                           (g:form->form) (z:form))
              ==> (let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                        ((?? :num->form->form)
                         (@(x':num).
                              ?(p:form).
                                  (?? :num->form->form) (x:num)
                                  (p':form) =
                                  (?? :num->form->form) (x':num)
                                  (p:form))
                        (@(p:form).
                             (?? :num->form->form) (x:num) (p':form) =
                             (?? :num->form->form)
                             (@(x':num).
                                  ?(p:form).
                                      (?? :num->form->form) (x:num)
                                      (p':form) =
                                      (?? :num->form->form) (x':num)
                                      (p:form))
                             (p:form))) UNION
                        (FV:form->num->bool) (p:form)) in
                   (!! :num->form->form) (y:num)
                   ((Prenex_left:form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((@(x':num).
                           ?(p:form).
                               (?? :num->form->form) (x:num) (p':form) =
                               (?? :num->form->form) (x':num) (p:form)),
                      (V:num->term) (y:num))
                    (V:num->term))
                   (@(p:form).
                        (?? :num->form->form) (x:num) (p':form) =
                        (?? :num->form->form)
                        (@(x':num).
                             ?(p:form).
                                 (?? :num->form->form) (x:num)
                                 (p':form) =
                                 (?? :num->form->form) (x':num)
                                 (p:form))
                        (p:form))))) =
                  (let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                        ((?? :num->form->form)
                         (@(x':num).
                              ?(p:form).
                                  (?? :num->form->form) (x:num)
                                  (p':form) =
                                  (?? :num->form->form) (x':num)
                                  (p:form))
                        (@(p:form).
                             (?? :num->form->form) (x:num) (p':form) =
                             (?? :num->form->form)
                             (@(x':num).
                                  ?(p:form).
                                      (?? :num->form->form) (x:num)
                                      (p':form) =
                                      (?? :num->form->form) (x':num)
                                      (p:form))
                             (p:form))) UNION
                        (FV:form->num->bool) (p:form)) in
                   (!! :num->form->form) (y:num)
                   ((g:form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((@(x':num).
                           ?(p:form).
                               (?? :num->form->form) (x:num) (p':form) =
                               (?? :num->form->form) (x':num) (p:form)),
                      (V:num->term) (y:num))
                    (V:num->term))
                   (@(p:form).
                        (?? :num->form->form) (x:num) (p':form) =
                        (?? :num->form->form)
                        (@(x':num).
                             ?(p:form).
                                 (?? :num->form->form) (x:num)
                                 (p':form) =
                                 (?? :num->form->form) (x':num)
                                 (p:form))
                        (p:form))))) [20]
          proof
            let x be num;
            let p' be form;
            assume ~(?(x':num) (p:form).
                         (?? :num->form->form) (x:num) (p':form) =
                         (!! :num->form->form) (x':num) (p:form)) [21];
            assume !(z:form).
                     (size:form->num) (z:form) <
                     (size:form->num)
                     ((?? :num->form->form) (x:num) (p':form))
                     ==> (Prenex_left:form->form) (z:form) =
                         (g:form->form) (z:form) [22];
            (size:form->num) (p':form) < 3 + (size:form->num) (p':form) [23]
              by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),22,21;
            (size:form->num)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)) UNION
                (FV:form->num->bool) (p:form))))
             (V:num->term))
            (p':form)) <
            (size:form->num) ((?? :num->form->form) (x:num) (p':form)) [24]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SIZE_FORMSUBST; SIZE]),22,21,23;
            (Prenex_left:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)) UNION
                (FV:form->num->bool) (p:form))))
             (V:num->term))
            (p':form)) =
            (g:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)) UNION
                (FV:form->num->bool) (p:form))))
             (V:num->term))
            (p':form)) [25]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),22,21,24;
            (!! :num->form->form)
            ((VARIANT:(num->bool)->num)
            ((FV:form->num->bool)
             ((?? :num->form->form) (x:num) (p':form)) UNION
             (FV:form->num->bool) (p:form)))
            ((Prenex_left:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)) UNION
                (FV:form->num->bool) (p:form))))
             (V:num->term))
            (p':form))) =
            (!! :num->form->form)
            ((VARIANT:(num->bool)->num)
            ((FV:form->num->bool)
             ((?? :num->form->form) (x:num) (p':form)) UNION
             (FV:form->num->bool) (p:form)))
            ((g:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((x:num),
               (V:num->term)
               ((VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form)) UNION
                (FV:form->num->bool) (p:form))))
             (V:num->term))
            (p':form))) [26]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),22,21,25;
            (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (p:form)) in
             (!! :num->form->form) (y:num)
             ((Prenex_left:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (p':form)))) =
            (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (p:form)) in
             (!! :num->form->form) (y:num)
             ((g:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (p':form)))) [27]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),22,21,26;
            (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form)
                   (@(x':num).
                        ?(p:form).
                            (x:num) = (x':num) /\ (p':form) = (p:form))
                  (@(p:form).
                       (x:num) =
                       (@(x':num).
                            ?(p:form).
                                (x:num) = (x':num) /\
                                (p':form) = (p:form)) /\
                       (p':form) = (p:form))) UNION
                  (FV:form->num->bool) (p:form)) in
             (!! :num->form->form) (y:num)
             ((Prenex_left:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((@(x':num).
                     ?(p:form).
                         (x:num) = (x':num) /\ (p':form) = (p:form)),
                (V:num->term) (y:num))
              (V:num->term))
             (@(p:form).
                  (x:num) =
                  (@(x':num).
                       ?(p:form).
                           (x:num) = (x':num) /\ (p':form) = (p:form)) /\
                  (p':form) = (p:form))))) =
            (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form)
                   (@(x':num).
                        ?(p:form).
                            (x:num) = (x':num) /\ (p':form) = (p:form))
                  (@(p:form).
                       (x:num) =
                       (@(x':num).
                            ?(p:form).
                                (x:num) = (x':num) /\
                                (p':form) = (p:form)) /\
                       (p':form) = (p:form))) UNION
                  (FV:form->num->bool) (p:form)) in
             (!! :num->form->form) (y:num)
             ((g:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((@(x':num).
                     ?(p:form).
                         (x:num) = (x':num) /\ (p':form) = (p:form)),
                (V:num->term) (y:num))
              (V:num->term))
             (@(p:form).
                  (x:num) =
                  (@(x':num).
                       ?(p:form).
                           (x:num) = (x':num) /\ (p':form) = (p:form)) /\
                  (p':form) = (p:form))))) [28]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [RIGHT_EXISTS_AND_THM;
  EXISTS_REFL;
  GSYM EXISTS_REFL;
  SELECT_REFL;
  CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)]),22,21,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PRENEX_DISTINCT]),22,21,28;
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form)
                 (@(x:num).
                      ?(p:form).
                          (r:form) =
                          (?? :num->form->form) (x:num) (p:form))
                (@(p:form).
                     (r:form) =
                     (?? :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (?? :num->form->form) (x:num) (p:form))
                     (p:form))) UNION
                (FV:form->num->bool) (p:form)) in
           (!! :num->form->form) (y:num)
           ((Prenex_left:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((@(x:num).
                   ?(p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)),
              (V:num->term) (y:num))
            (V:num->term))
           (@(p:form).
                (r:form) =
                (?? :num->form->form)
                (@(x:num).
                     ?(p:form).
                         (r:form) =
                         (?? :num->form->form) (x:num) (p:form))
                (p:form))))) =
          (let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form)
                 (@(x:num).
                      ?(p:form).
                          (r:form) =
                          (?? :num->form->form) (x:num) (p:form))
                (@(p:form).
                     (r:form) =
                     (?? :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (r:form) =
                              (?? :num->form->form) (x:num) (p:form))
                     (p:form))) UNION
                (FV:form->num->bool) (p:form)) in
           (!! :num->form->form) (y:num)
           ((g:form->form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((@(x:num).
                   ?(p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)),
              (V:num->term) (y:num))
            (V:num->term))
           (@(p:form).
                (r:form) =
                (?? :num->form->form)
                (@(x:num).
                     ?(p:form).
                         (r:form) =
                         (?? :num->form->form) (x:num) (p:form))
                (p:form))))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC))),4,17,19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,17,19,29;
        ~(?(x:num) (p:form).
              (r:form) = (?? :num->form->form) (x:num) (p:form))
        ==> (Prenex_right:form->form->form) (r:form) (p:form) =
            (if (F:bool)
             then let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool)
                       ((?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                       (@(p:form).
                            (r:form) =
                            (?? :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (r:form) =
                                     (?? :num->form->form) (x:num)
                                     (p:form))
                            (p:form))) UNION
                       (FV:form->num->bool) (p:form)) in
                  (!! :num->form->form) (y:num)
                  ((g:form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((@(x:num).
                          ?(p:form).
                              (r:form) =
                              (?? :num->form->form) (x:num) (p:form)),
                     (V:num->term) (y:num))
                   (V:num->term))
                  (@(p:form).
                       (r:form) =
                       (?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                       (p:form))))
             else (Prenex_right:form->form->form) (r:form) (p:form)) [30]
        proof
          assume ~(?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)) [31];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,17,31;
        (if ?(x:num) (p:form).
                (r:form) = (?? :num->form->form) (x:num) (p:form)
         then let (y:num) =
                  (VARIANT:(num->bool)->num)
                  ((FV:form->num->bool)
                   ((?? :num->form->form)
                    (@(x:num).
                         ?(p:form).
                             (r:form) =
                             (?? :num->form->form) (x:num) (p:form))
                   (@(p:form).
                        (r:form) =
                        (?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                        (p:form))) UNION
                   (FV:form->num->bool) (p:form)) in
              (!! :num->form->form) (y:num)
              ((Prenex_left:form->form)
              ((formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((@(x:num).
                      ?(p:form).
                          (r:form) =
                          (?? :num->form->form) (x:num) (p:form)),
                 (V:num->term) (y:num))
               (V:num->term))
              (@(p:form).
                   (r:form) =
                   (?? :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (?? :num->form->form) (x:num) (p:form))
                   (p:form))))
         else (Prenex_right:form->form->form) (r:form) (p:form)) =
        (if ?(x:num) (p:form).
                (r:form) = (?? :num->form->form) (x:num) (p:form)
         then let (y:num) =
                  (VARIANT:(num->bool)->num)
                  ((FV:form->num->bool)
                   ((?? :num->form->form)
                    (@(x:num).
                         ?(p:form).
                             (r:form) =
                             (?? :num->form->form) (x:num) (p:form))
                   (@(p:form).
                        (r:form) =
                        (?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (r:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                        (p:form))) UNION
                   (FV:form->num->bool) (p:form)) in
              (!! :num->form->form) (y:num)
              ((g:form->form)
              ((formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((@(x:num).
                      ?(p:form).
                          (r:form) =
                          (?? :num->form->form) (x:num) (p:form)),
                 (V:num->term) (y:num))
               (V:num->term))
              (@(p:form).
                   (r:form) =
                   (?? :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (r:form) =
                            (?? :num->form->form) (x:num) (p:form))
                   (p:form))))
         else (Prenex_right:form->form->form) (r:form) (p:form)) [32]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,17,18,30;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,17,32;
      (if ?(x:num) (p:form).
              (r:form) = (!! :num->form->form) (x:num) (p:form)
       then let (y:num) =
                (VARIANT:(num->bool)->num)
                ((FV:form->num->bool)
                 ((!! :num->form->form)
                  (@(x:num).
                       ?(p:form).
                           (r:form) =
                           (!! :num->form->form) (x:num) (p:form))
                 (@(p:form).
                      (r:form) =
                      (!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                      (p:form))) UNION
                 (FV:form->num->bool) (p:form)) in
            (?? :num->form->form) (y:num)
            ((Prenex_left:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((@(x:num).
                    ?(p:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (p:form)),
               (V:num->term) (y:num))
             (V:num->term))
            (@(p:form).
                 (r:form) =
                 (!! :num->form->form)
                 (@(x:num).
                      ?(p:form).
                          (r:form) =
                          (!! :num->form->form) (x:num) (p:form))
                 (p:form))))
       else if ?(x:num) (p:form).
                   (r:form) = (?? :num->form->form) (x:num) (p:form)
            then let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                      (@(p:form).
                           (r:form) =
                           (?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                           (p:form))) UNION
                      (FV:form->num->bool) (p:form)) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_left:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((@(x:num).
                         ?(p:form).
                             (r:form) =
                             (?? :num->form->form) (x:num) (p:form)),
                    (V:num->term) (y:num))
                  (V:num->term))
                 (@(p:form).
                      (r:form) =
                      (?? :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (?? :num->form->form) (x:num) (p:form))
                      (p:form))))
            else (Prenex_right:form->form->form) (r:form) (p:form)) =
      (if ?(x:num) (p:form).
              (r:form) = (!! :num->form->form) (x:num) (p:form)
       then let (y:num) =
                (VARIANT:(num->bool)->num)
                ((FV:form->num->bool)
                 ((!! :num->form->form)
                  (@(x:num).
                       ?(p:form).
                           (r:form) =
                           (!! :num->form->form) (x:num) (p:form))
                 (@(p:form).
                      (r:form) =
                      (!! :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (!! :num->form->form) (x:num) (p:form))
                      (p:form))) UNION
                 (FV:form->num->bool) (p:form)) in
            (?? :num->form->form) (y:num)
            ((g:form->form)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((@(x:num).
                    ?(p:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (p:form)),
               (V:num->term) (y:num))
             (V:num->term))
            (@(p:form).
                 (r:form) =
                 (!! :num->form->form)
                 (@(x:num).
                      ?(p:form).
                          (r:form) =
                          (!! :num->form->form) (x:num) (p:form))
                 (p:form))))
       else if ?(x:num) (p:form).
                   (r:form) = (?? :num->form->form) (x:num) (p:form)
            then let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (r:form) =
                                (?? :num->form->form) (x:num) (p:form))
                      (@(p:form).
                           (r:form) =
                           (?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (r:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                           (p:form))) UNION
                      (FV:form->num->bool) (p:form)) in
                 (!! :num->form->form) (y:num)
                 ((g:form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((@(x:num).
                         ?(p:form).
                             (r:form) =
                             (?? :num->form->form) (x:num) (p:form)),
                    (V:num->term) (y:num))
                  (V:num->term))
                 (@(p:form).
                      (r:form) =
                      (?? :num->form->form)
                      (@(x:num).
                           ?(p:form).
                               (r:form) =
                               (?? :num->form->form) (x:num) (p:form))
                      (p:form))))
            else (Prenex_right:form->form->form) (r:form) (p:form)) [33]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "?x p. r = !!x p")),4,5,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PPAT_DEF]),4,33;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SIZE_REC),3;
  !(Prenex_left:form->form->form).
      (!(p:form) (r:form).
           (Prenex_left:form->form->form) (p:form) (r:form) =
           (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
           (\(x:num) (q:form).
                let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (q:form)) UNION
                     (FV:form->num->bool) (p:form)) in
                (?? :num->form->form) (y:num)
                ((Prenex_left:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form))))
           (\(x:num) (q:form).
                let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (q:form)) UNION
                     (FV:form->num->bool) (p:form)) in
                (!! :num->form->form) (y:num)
                ((Prenex_left:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form))))
           (\(q:form).
                (Prenex_right:form->form->form) (q:form) (p:form))
           (r:form))
      ==> (?(Prenex_left:form->form->form).
               (!(p:form) (x:num) (q:form).
                    (Prenex_left:form->form->form)
                    ((!! :num->form->form) (x:num) (q:form))
                    (p:form) =
                    (let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((!! :num->form->form) (x:num) (q:form)) UNION
                          (FV:form->num->bool) (p:form)) in
                     (?? :num->form->form) (y:num)
                     ((Prenex_left:form->form->form)
                      ((formsubst:(num->term)->form->form)
                       ((valmod:num#term->(num->term)->num->term)
                        ((x:num),(V:num->term) (y:num))
                       (V:num->term))
                      (q:form))
                     (p:form)))) /\
               (!(p:form) (x:num) (q:form).
                    (Prenex_left:form->form->form)
                    ((?? :num->form->form) (x:num) (q:form))
                    (p:form) =
                    (let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((?? :num->form->form) (x:num) (q:form)) UNION
                          (FV:form->num->bool) (p:form)) in
                     (!! :num->form->form) (y:num)
                     ((Prenex_left:form->form->form)
                      ((formsubst:(num->term)->form->form)
                       ((valmod:num#term->(num->term)->num->term)
                        ((x:num),(V:num->term) (y:num))
                       (V:num->term))
                      (q:form))
                     (p:form)))) /\
               (!(p:form) (q:form).
                    (qfree:form->bool) (q:form)
                    ==> (Prenex_left:form->form->form) (q:form)
                        (p:form) =
                        (Prenex_right:form->form->form) (q:form)
                        (p:form))) [34]
  proof
    let Prenex_left be form->form->form;
    assume !(p:form) (r:form).
               (Prenex_left:form->form->form) (p:form) (r:form) =
               (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
               (\(x:num) (q:form).
                    let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (q:form)) UNION
                         (FV:form->num->bool) (p:form)) in
                    (?? :num->form->form) (y:num)
                    ((Prenex_left:form->form->form) (p:form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form))))
               (\(x:num) (q:form).
                    let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (q:form)) UNION
                         (FV:form->num->bool) (p:form)) in
                    (!! :num->form->form) (y:num)
                    ((Prenex_left:form->form->form) (p:form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form))))
               (\(q:form).
                    (Prenex_right:form->form->form) (q:form) (p:form))
               (r:form) [35];
    !(x:num) (q:form) (p:form).
        (Prenex_left:form->form->form) (p:form)
        ((!! :num->form->form) (x:num) (q:form)) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form) (x:num) (q:form)) UNION
              (FV:form->num->bool) (p:form)) in
         (?? :num->form->form) (y:num)
         ((Prenex_left:form->form->form) (p:form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form)))) [36]
    proof
      let x be num;
      let q p be form;
      (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
      (\(x:num) (q:form).
           let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((!! :num->form->form) (x:num) (q:form)) UNION
                (FV:form->num->bool) (p:form)) in
           (?? :num->form->form) (y:num)
           ((Prenex_left:form->form->form) (p:form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))))
      (\(x:num) (q:form).
           let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form) (x:num) (q:form)) UNION
                (FV:form->num->bool) (p:form)) in
           (!! :num->form->form) (y:num)
           ((Prenex_left:form->form->form) (p:form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))))
      (\(q:form). (Prenex_right:form->form->form) (q:form) (p:form))
      ((!! :num->form->form) (x:num) (q:form)) =
      (let (y:num) =
           (VARIANT:(num->bool)->num)
           ((FV:form->num->bool)
            ((!! :num->form->form) (x:num) (q:form)) UNION
            (FV:form->num->bool) (p:form)) in
       (?? :num->form->form) (y:num)
       ((Prenex_left:form->form->form) (p:form)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form)))) [37] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PPAT]),35;
      (Prenex_left:form->form->form) (p:form)
      ((!! :num->form->form) (x:num) (q:form)) =
      (let (y:num) =
           (VARIANT:(num->bool)->num)
           ((FV:form->num->bool)
            ((!! :num->form->form) (x:num) (q:form)) UNION
            (FV:form->num->bool) (p:form)) in
       (?? :num->form->form) (y:num)
       ((Prenex_left:form->form->form) (p:form)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form)))) [38]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th])),35,37;
    qed by MIZ3_HOL_BRANCHES [""] 1 (TRY DISCH_TAC),35,38;
    !(p:form) (x:num) (q:form).
        (Prenex_left:form->form->form) (p:form)
        ((!! :num->form->form) (x:num) (q:form)) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((!! :num->form->form) (x:num) (q:form)) UNION
              (FV:form->num->bool) (p:form)) in
         (?? :num->form->form) (y:num)
         ((Prenex_left:form->form->form) (p:form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form)))) [39]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),35,36;
    !(x:num) (q:form) (p:form).
        (Prenex_left:form->form->form) (p:form)
        ((?? :num->form->form) (x:num) (q:form)) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((?? :num->form->form) (x:num) (q:form)) UNION
              (FV:form->num->bool) (p:form)) in
         (!! :num->form->form) (y:num)
         ((Prenex_left:form->form->form) (p:form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form)))) [40]
    proof
      let x be num;
      let q p be form;
      (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
      (\(x:num) (q:form).
           let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((!! :num->form->form) (x:num) (q:form)) UNION
                (FV:form->num->bool) (p:form)) in
           (?? :num->form->form) (y:num)
           ((Prenex_left:form->form->form) (p:form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))))
      (\(x:num) (q:form).
           let (y:num) =
               (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
                ((?? :num->form->form) (x:num) (q:form)) UNION
                (FV:form->num->bool) (p:form)) in
           (!! :num->form->form) (y:num)
           ((Prenex_left:form->form->form) (p:form)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))))
      (\(q:form). (Prenex_right:form->form->form) (q:form) (p:form))
      ((?? :num->form->form) (x:num) (q:form)) =
      (let (y:num) =
           (VARIANT:(num->bool)->num)
           ((FV:form->num->bool)
            ((?? :num->form->form) (x:num) (q:form)) UNION
            (FV:form->num->bool) (p:form)) in
       (!! :num->form->form) (y:num)
       ((Prenex_left:form->form->form) (p:form)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form)))) [41] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PPAT]),35;
      (Prenex_left:form->form->form) (p:form)
      ((?? :num->form->form) (x:num) (q:form)) =
      (let (y:num) =
           (VARIANT:(num->bool)->num)
           ((FV:form->num->bool)
            ((?? :num->form->form) (x:num) (q:form)) UNION
            (FV:form->num->bool) (p:form)) in
       (!! :num->form->form) (y:num)
       ((Prenex_left:form->form->form) (p:form)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form)))) [42]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th])),35,41;
    qed by MIZ3_HOL_BRANCHES [""] 1 (TRY DISCH_TAC),35,42;
    !(p:form) (x:num) (q:form).
        (Prenex_left:form->form->form) (p:form)
        ((?? :num->form->form) (x:num) (q:form)) =
        (let (y:num) =
             (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
              ((?? :num->form->form) (x:num) (q:form)) UNION
              (FV:form->num->bool) (p:form)) in
         (!! :num->form->form) (y:num)
         ((Prenex_left:form->form->form) (p:form)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form)))) [43]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),35,40;
    !(q:form) (p:form).
        (qfree:form->bool) (q:form)
        ==> (Prenex_left:form->form->form) (p:form) (q:form) =
            (Prenex_right:form->form->form) (q:form) (p:form) [44]
    proof
      let q p be form;
      (qfree:form->bool) (q:form)
      ==> (Prenex_left:form->form->form) (p:form) (q:form) =
          (Prenex_right:form->form->form) (q:form) (p:form) [45]
      proof
        assume (qfree:form->bool) (q:form) [46];
        (?(x:num) (p:form).
             (q:form) = (!! :num->form->form) (x:num) (p:form))
        ==> (qfree:form->bool) (q:form)
        ==> (let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form)
                   (@(x:num).
                        ?(p:form).
                            (q:form) =
                            (!! :num->form->form) (x:num) (p:form))
                  (@(p:form).
                       (q:form) =
                       (!! :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (q:form) =
                                (!! :num->form->form) (x:num) (p:form))
                       (p:form))) UNION
                  (FV:form->num->bool) (p:form)) in
             (?? :num->form->form) (y:num)
             ((Prenex_left:form->form->form) (p:form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((@(x:num).
                     ?(p:form).
                         (q:form) =
                         (!! :num->form->form) (x:num) (p:form)),
                (V:num->term) (y:num))
              (V:num->term))
             (@(p:form).
                  (q:form) =
                  (!! :num->form->form)
                  (@(x:num).
                       ?(p:form).
                           (q:form) =
                           (!! :num->form->form) (x:num) (p:form))
                  (p:form))))) =
            (Prenex_right:form->form->form) (q:form) (p:form) [47]
        proof
          assume ?(x:num) (p:form).
                     (q:form) = (!! :num->form->form) (x:num) (p:form) [48];
          !(x:num) (p':form).
              (q:form) = (!! :num->form->form) (x:num) (p':form)
              ==> (qfree:form->bool) (q:form)
              ==> (let (y:num) =
                       (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                        ((!! :num->form->form)
                         (@(x:num).
                              ?(p:form).
                                  (q:form) =
                                  (!! :num->form->form) (x:num)
                                  (p:form))
                        (@(p:form).
                             (q:form) =
                             (!! :num->form->form)
                             (@(x:num).
                                  ?(p:form).
                                      (q:form) =
                                      (!! :num->form->form) (x:num)
                                      (p:form))
                             (p:form))) UNION
                        (FV:form->num->bool) (p:form)) in
                   (?? :num->form->form) (y:num)
                   ((Prenex_left:form->form->form) (p:form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((@(x:num).
                           ?(p:form).
                               (q:form) =
                               (!! :num->form->form) (x:num) (p:form)),
                      (V:num->term) (y:num))
                    (V:num->term))
                   (@(p:form).
                        (q:form) =
                        (!! :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (q:form) =
                                 (!! :num->form->form) (x:num) (p:form))
                        (p:form))))) =
                  (Prenex_right:form->form->form) (q:form) (p:form) [49]
          proof
            let x be num;
            let p' be form;
            assume (q:form) = (!! :num->form->form) (x:num) (p':form) [50];
          qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [QFREE]),50;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM STRIP_ASSUME_TAC),48,49;
        ~(?(x:num) (p:form).
              (q:form) = (!! :num->form->form) (x:num) (p:form))
        ==> (qfree:form->bool) (q:form)
        ==> (if ?(x:num) (p:form).
                    (q:form) = (?? :num->form->form) (x:num) (p:form)
             then let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool)
                       ((?? :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (q:form) =
                                 (?? :num->form->form) (x:num) (p:form))
                       (@(p:form).
                            (q:form) =
                            (?? :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (q:form) =
                                     (?? :num->form->form) (x:num)
                                     (p:form))
                            (p:form))) UNION
                       (FV:form->num->bool) (p:form)) in
                  (!! :num->form->form) (y:num)
                  ((Prenex_left:form->form->form) (p:form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((@(x:num).
                          ?(p:form).
                              (q:form) =
                              (?? :num->form->form) (x:num) (p:form)),
                     (V:num->term) (y:num))
                   (V:num->term))
                  (@(p:form).
                       (q:form) =
                       (?? :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (q:form) =
                                (?? :num->form->form) (x:num) (p:form))
                       (p:form))))
             else (Prenex_right:form->form->form) (q:form) (p:form)) =
            (Prenex_right:form->form->form) (q:form) (p:form) [51]
        proof
          assume ~(?(x:num) (p:form).
                       (q:form) =
                       (!! :num->form->form) (x:num) (p:form)) [52];
          (?(x:num) (p:form).
               (q:form) = (?? :num->form->form) (x:num) (p:form))
          ==> (qfree:form->bool) (q:form)
          ==> (let (y:num) =
                   (VARIANT:(num->bool)->num)
                   ((FV:form->num->bool)
                    ((?? :num->form->form)
                     (@(x:num).
                          ?(p:form).
                              (q:form) =
                              (?? :num->form->form) (x:num) (p:form))
                    (@(p:form).
                         (q:form) =
                         (?? :num->form->form)
                         (@(x:num).
                              ?(p:form).
                                  (q:form) =
                                  (?? :num->form->form) (x:num)
                                  (p:form))
                         (p:form))) UNION
                    (FV:form->num->bool) (p:form)) in
               (!! :num->form->form) (y:num)
               ((Prenex_left:form->form->form) (p:form)
               ((formsubst:(num->term)->form->form)
                ((valmod:num#term->(num->term)->num->term)
                 ((@(x:num).
                       ?(p:form).
                           (q:form) =
                           (?? :num->form->form) (x:num) (p:form)),
                  (V:num->term) (y:num))
                (V:num->term))
               (@(p:form).
                    (q:form) =
                    (?? :num->form->form)
                    (@(x:num).
                         ?(p:form).
                             (q:form) =
                             (?? :num->form->form) (x:num) (p:form))
                    (p:form))))) =
              (Prenex_right:form->form->form) (q:form) (p:form) [53]
          proof
            assume ?(x:num) (p:form).
                     (q:form) = (?? :num->form->form) (x:num) (p:form) [54];
            !(x:num) (p':form).
                (q:form) = (?? :num->form->form) (x:num) (p':form)
                ==> (qfree:form->bool) (q:form)
                ==> (let (y:num) =
                         (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((?? :num->form->form)
                           (@(x:num).
                                ?(p:form).
                                    (q:form) =
                                    (?? :num->form->form) (x:num)
                                    (p:form))
                          (@(p:form).
                               (q:form) =
                               (?? :num->form->form)
                               (@(x:num).
                                    ?(p:form).
                                        (q:form) =
                                        (?? :num->form->form) (x:num)
                                        (p:form))
                               (p:form))) UNION
                          (FV:form->num->bool) (p:form)) in
                     (!! :num->form->form) (y:num)
                     ((Prenex_left:form->form->form) (p:form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((@(x:num).
                             ?(p:form).
                                 (q:form) =
                                 (?? :num->form->form) (x:num) (p:form)),
                        (V:num->term) (y:num))
                      (V:num->term))
                     (@(p:form).
                          (q:form) =
                          (?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (q:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                          (p:form))))) =
                    (Prenex_right:form->form->form) (q:form) (p:form) [55]
            proof
              let x be num;
              let p' be form;
              assume (q:form) = (?? :num->form->form) (x:num) (p':form) [56];
            qed
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [QFREE]),52,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM STRIP_ASSUME_TAC),52,54,55;
          ~(?(x:num) (p:form).
                (q:form) = (?? :num->form->form) (x:num) (p:form))
          ==> (qfree:form->bool) (q:form)
          ==> (Prenex_right:form->form->form) (q:form) (p:form) =
              (Prenex_right:form->form->form) (q:form) (p:form) [57]
          proof
            assume ~(?(x:num) (p:form).
                         (q:form) =
                         (?? :num->form->form) (x:num) (p:form)) [58];
            (qfree:form->bool) (q:form)
            ==> (Prenex_right:form->form->form) (q:form) (p:form) =
                (Prenex_right:form->form->form) (q:form) (p:form) [59]
              by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC []),52,58;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),52,58,59;
          (qfree:form->bool) (q:form)
          ==> (if ?(x:num) (p:form).
                      (q:form) = (?? :num->form->form) (x:num) (p:form)
               then let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((?? :num->form->form)
                          (@(x:num).
                               ?(p:form).
                                   (q:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form))
                         (@(p:form).
                              (q:form) =
                              (?? :num->form->form)
                              (@(x:num).
                                   ?(p:form).
                                       (q:form) =
                                       (?? :num->form->form) (x:num)
                                       (p:form))
                              (p:form))) UNION
                         (FV:form->num->bool) (p:form)) in
                    (!! :num->form->form) (y:num)
                    ((Prenex_left:form->form->form) (p:form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((@(x:num).
                            ?(p:form).
                                (q:form) =
                                (?? :num->form->form) (x:num) (p:form)),
                       (V:num->term) (y:num))
                     (V:num->term))
                    (@(p:form).
                         (q:form) =
                         (?? :num->form->form)
                         (@(x:num).
                              ?(p:form).
                                  (q:form) =
                                  (?? :num->form->form) (x:num)
                                  (p:form))
                         (p:form))))
               else (Prenex_right:form->form->form) (q:form) (p:form)) =
              (Prenex_right:form->form->form) (q:form) (p:form) [60]
            by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),52,53,57;
        qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),52,60;
        (qfree:form->bool) (q:form)
        ==> (if ?(x:num) (p:form).
                    (q:form) = (!! :num->form->form) (x:num) (p:form)
             then let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool)
                       ((!! :num->form->form)
                        (@(x:num).
                             ?(p:form).
                                 (q:form) =
                                 (!! :num->form->form) (x:num) (p:form))
                       (@(p:form).
                            (q:form) =
                            (!! :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (q:form) =
                                     (!! :num->form->form) (x:num)
                                     (p:form))
                            (p:form))) UNION
                       (FV:form->num->bool) (p:form)) in
                  (?? :num->form->form) (y:num)
                  ((Prenex_left:form->form->form) (p:form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((@(x:num).
                          ?(p:form).
                              (q:form) =
                              (!! :num->form->form) (x:num) (p:form)),
                     (V:num->term) (y:num))
                   (V:num->term))
                  (@(p:form).
                       (q:form) =
                       (!! :num->form->form)
                       (@(x:num).
                            ?(p:form).
                                (q:form) =
                                (!! :num->form->form) (x:num) (p:form))
                       (p:form))))
             else if ?(x:num) (p:form).
                         (q:form) =
                         (?? :num->form->form) (x:num) (p:form)
                  then let (y:num) =
                           (VARIANT:(num->bool)->num)
                           ((FV:form->num->bool)
                            ((?? :num->form->form)
                             (@(x:num).
                                  ?(p:form).
                                      (q:form) =
                                      (?? :num->form->form) (x:num)
                                      (p:form))
                            (@(p:form).
                                 (q:form) =
                                 (?? :num->form->form)
                                 (@(x:num).
                                      ?(p:form).
                                          (q:form) =
                                          (?? :num->form->form) (x:num)
                                          (p:form))
                                 (p:form))) UNION
                            (FV:form->num->bool) (p:form)) in
                       (!! :num->form->form) (y:num)
                       ((Prenex_left:form->form->form) (p:form)
                       ((formsubst:(num->term)->form->form)
                        ((valmod:num#term->(num->term)->num->term)
                         ((@(x:num).
                               ?(p:form).
                                   (q:form) =
                                   (?? :num->form->form) (x:num)
                                   (p:form)),
                          (V:num->term) (y:num))
                        (V:num->term))
                       (@(p:form).
                            (q:form) =
                            (?? :num->form->form)
                            (@(x:num).
                                 ?(p:form).
                                     (q:form) =
                                     (?? :num->form->form) (x:num)
                                     (p:form))
                            (p:form))))
                  else (Prenex_right:form->form->form) (q:form)
                       (p:form)) =
            (Prenex_right:form->form->form) (q:form) (p:form) [61]
          by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),47,51;
        (qfree:form->bool) (q:form)
        ==> (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_left:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(x:num) (q:form).
                 let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_left:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form))))
            (\(q:form).
                 (Prenex_right:form->form->form) (q:form) (p:form))
            (q:form) =
            (Prenex_right:form->form->form) (q:form) (p:form) [62]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PPAT_DEF]),35,61;
        (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
        (\(x:num) (q:form).
             let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (q:form)) UNION
                  (FV:form->num->bool) (p:form)) in
             (?? :num->form->form) (y:num)
             ((Prenex_left:form->form->form) (p:form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (q:form))))
        (\(x:num) (q:form).
             let (y:num) =
                 (VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (q:form)) UNION
                  (FV:form->num->bool) (p:form)) in
             (!! :num->form->form) (y:num)
             ((Prenex_left:form->form->form) (p:form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (q:form))))
        (\(q:form). (Prenex_right:form->form->form) (q:form) (p:form))
        (q:form) =
        (Prenex_right:form->form->form) (q:form) (p:form) [63]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "qfree q")),35,46,62;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC LAND_CONV [th])),35,46,63;
    qed by MIZ3_HOL_BRANCHES [""] 1 (TRY DISCH_TAC),35,45;
    !(p:form) (q:form).
        (qfree:form->bool) (q:form)
        ==> (Prenex_left:form->form->form) (p:form) (q:form) =
            (Prenex_right:form->form->form) (q:form) (p:form) [64]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),35,44;
    (!(p:form) (x:num) (q:form).
         (Prenex_left:form->form->form) (p:form)
         ((!! :num->form->form) (x:num) (q:form)) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
               ((!! :num->form->form) (x:num) (q:form)) UNION
               (FV:form->num->bool) (p:form)) in
          (?? :num->form->form) (y:num)
          ((Prenex_left:form->form->form) (p:form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
          (q:form))))) /\
    (!(p:form) (x:num) (q:form).
         (Prenex_left:form->form->form) (p:form)
         ((?? :num->form->form) (x:num) (q:form)) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
               ((?? :num->form->form) (x:num) (q:form)) UNION
               (FV:form->num->bool) (p:form)) in
          (!! :num->form->form) (y:num)
          ((Prenex_left:form->form->form) (p:form)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
          (q:form))))) /\
    (!(p:form) (q:form).
         (qfree:form->bool) (q:form)
         ==> (Prenex_left:form->form->form) (p:form) (q:form) =
             (Prenex_right:form->form->form) (q:form) (p:form)) [65]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),35,39,43,64;
    (!(p:form) (x:num) (q:form).
         (\(q:form) (p:form).
              (Prenex_left:form->form->form) (p:form) (q:form))
         ((!! :num->form->form) (x:num) (q:form))
         (p:form) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
               ((!! :num->form->form) (x:num) (q:form)) UNION
               (FV:form->num->bool) (p:form)) in
          (?? :num->form->form) (y:num)
          ((\(q:form) (p:form).
                (Prenex_left:form->form->form) (p:form) (q:form))
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))
          (p:form)))) /\
    (!(p:form) (x:num) (q:form).
         (\(q:form) (p:form).
              (Prenex_left:form->form->form) (p:form) (q:form))
         ((?? :num->form->form) (x:num) (q:form))
         (p:form) =
         (let (y:num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
               ((?? :num->form->form) (x:num) (q:form)) UNION
               (FV:form->num->bool) (p:form)) in
          (!! :num->form->form) (y:num)
          ((\(q:form) (p:form).
                (Prenex_left:form->form->form) (p:form) (q:form))
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form))
          (p:form)))) /\
    (!(p:form) (q:form).
         (qfree:form->bool) (q:form)
         ==> (\(q:form) (p:form).
                  (Prenex_left:form->form->form) (p:form) (q:form))
             (q:form)
             (p:form) =
             (Prenex_right:form->form->form) (q:form) (p:form)) [66]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),35,65;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\q p. (Prenex_left:form->form->form) p q")),35,66;
  (?(Prenex_left:form->form->form).
       !(p:form) (r:form).
           (Prenex_left:form->form->form) (p:form) (r:form) =
           (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
           (\(x:num) (q:form).
                let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (q:form)) UNION
                     (FV:form->num->bool) (p:form)) in
                (?? :num->form->form) (y:num)
                ((Prenex_left:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form))))
           (\(x:num) (q:form).
                let (y:num) =
                    (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (q:form)) UNION
                     (FV:form->num->bool) (p:form)) in
                (!! :num->form->form) (y:num)
                ((Prenex_left:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form))))
           (\(q:form).
                (Prenex_right:form->form->form) (q:form) (p:form))
           (r:form))
  ==> (?(Prenex_left:form->form->form).
           (!(p:form) (x:num) (q:form).
                (Prenex_left:form->form->form)
                ((!! :num->form->form) (x:num) (q:form))
                (p:form) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (q:form))
                 (p:form)))) /\
           (!(p:form) (x:num) (q:form).
                (Prenex_left:form->form->form)
                ((?? :num->form->form) (x:num) (q:form))
                (p:form) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (q:form))
                 (p:form)))) /\
           (!(p:form) (q:form).
                (qfree:form->bool) (q:form)
                ==> (Prenex_left:form->form->form) (q:form) (p:form) =
                    (Prenex_right:form->form->form) (q:form) (p:form))) [67]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "Prenex_left:form->form->form"))),34;
  (!(p:form).
       ?(Prenex_left:form->form).
           !(r:form).
               (Prenex_left:form->form) (r:form) =
               (PPAT:(num->form->form)->(num->form->form)->(form->form)->form->form)
               (\(x:num) (q:form).
                    let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (q:form)) UNION
                         (FV:form->num->bool) (p:form)) in
                    (?? :num->form->form) (y:num)
                    ((Prenex_left:form->form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form))))
               (\(x:num) (q:form).
                    let (y:num) =
                        (VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (q:form)) UNION
                         (FV:form->num->bool) (p:form)) in
                    (!! :num->form->form) (y:num)
                    ((Prenex_left:form->form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form))))
               (\(q:form).
                    (Prenex_right:form->form->form) (q:form) (p:form))
               (r:form))
  ==> (?(Prenex_left:form->form->form).
           (!(p:form) (x:num) (q:form).
                (Prenex_left:form->form->form)
                ((!! :num->form->form) (x:num) (q:form))
                (p:form) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (q:form))
                 (p:form)))) /\
           (!(p:form) (x:num) (q:form).
                (Prenex_left:form->form->form)
                ((?? :num->form->form) (x:num) (q:form))
                (p:form) =
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form)) UNION
                      (FV:form->num->bool) (p:form)) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (q:form))
                 (p:form)))) /\
           (!(p:form) (q:form).
                (qfree:form->bool) (q:form)
                ==> (Prenex_left:form->form->form) (q:form) (p:form) =
                    (Prenex_right:form->form->form) (q:form) (p:form))) [68]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (GEN_REWRITE_RULE I [SKOLEM_THM]))),67;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!p. ?Prenex_left. !r. Prenex_left r =\n           PPAT (\\x q. let y = VARIANT(FV(!!x q) UNION FV(p)) in\n                 ??y (Prenex_left (formsubst (valmod (x,V y) V) q)))\n                (\\x q. let y = VARIANT(FV(??x q) UNION FV(p)) in\n                 !!y (Prenex_left (formsubst (valmod (x,V y) V) q)))\n                (\\q. Prenex_right q p) r")
  MP_TAC),2,68;
|miz}));;

let PRENEX_LEFT = new_specification ["Prenex_left"] PRENEX_LEFT_EXISTENCE;;

let Prenex_DEF = new_recursive_definition form_RECURSION
  `(Prenex False = False) /\
   (Prenex (Atom a l) = Atom a l) /\
   (Prenex (p --> q) = Prenex_left (Prenex p) (Prenex q)) /\
   (Prenex (!!x p) = !!x (Prenex p))`;;

(* ------------------------------------------------------------------------- *)
(* Proof that it does indeed prenex.                                         *)
(* ------------------------------------------------------------------------- *)

let PRENEX_RIGHT_FORALL = Miz3_inline.prove
 (`~(Dom M :A->bool = EMPTY)
   ==> (holds M v (p --> !!x q) <=>
        holds M v (!! (VARIANT (FV(p) UNION FV(!!x q)))
                      (p --> formsubst (valmod
                               (x,V(VARIANT (FV(p) UNION FV(!!x q)))) V) q)))`,
  ("@binding:Logic/prenex.ml:357:4:PRENEX_RIGHT_FORALL:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
parameter v be num->A;
parameter p q be form;
parameter x be num;
~(Dom M = {})
==> holds M v (p --> !! x q) =
    holds M v
    (!! (VARIANT (FV p UNION FV (!! x q)))
    (p -->
     formsubst (valmod (x,V (VARIANT (FV p UNION FV (!! x q)))) V) q)) [1]
proof
  assume ~(Dom M = {}) [2];
  !y.
      VARIANT (FV p UNION FV (!! x q)) = y
      ==> holds M v (p --> !! x q) =
          holds M v (!! y (p --> formsubst (valmod (x,V y) V) q)) [3]
  proof
    let y be num;
    assume VARIANT (FV p UNION FV (!! x q)) = y [4];
    ~(VARIANT (FV p UNION FV (!! x q)) IN FV p UNION FV (!! x q)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [VARIANT_THM; GSYM FV]),2,4;
    ~(y IN FV p UNION FV (!! x q)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "y"),2,4,5;
    ~(y IN FV p) /\ ~(y IN FV (!! x q)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM DE_MORGAN_THM; GSYM IN_UNION]),2,4,6;
    ~(y IN FV (!! x q))
    ==> ~(y IN FV p)
    ==> holds M v (p --> !! x q) =
    holds M v (p --> !! y (formsubst (valmod (x,V y) V) q)) /\
    holds M v (p --> !! y (formsubst (valmod (x,V y) V) q)) =
    holds M v (!! y (p --> formsubst (valmod (x,V y) V) q)) [8]
    proof
      assume ~(y IN FV (!! x q)) [9];
      assume ~(y IN FV p) [10];
      holds M v p
      ==> holds M v (!! x q) =
          holds M v (!! y (formsubst (valmod (x,V y) V) q)) [11]
      proof
        assume holds M v p [12];
        !a.
            (a IN Dom M ==> holds M (valmod (x,a) v) q) =
            (a IN Dom M
             ==> holds M
                 (termval M (valmod (y,a) v) o valmod (x,V y) V)
                 q) [13]
        proof
          let a be A;
          a IN Dom M
          ==> holds M (valmod (x,a) v) q =
              holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) q [14]
          proof
            assume a IN Dom M [15];
            !z.
                z IN FV q
                ==> valmod (x,a) v z =
                    (termval M (valmod (y,a) v) o valmod (x,V y) V) z [16]
            proof
              let z be num;
              z IN FV q
              ==> valmod (x,a) v z =
                  (termval M (valmod (y,a) v) o valmod (x,V y) V) z [17]
              proof
                assume z IN FV q [18];
                z = x
                ==> a =
                    termval M (\y'. if y' = y then a else v y')
                    (if T then V y else V z) [19]
                proof
                  assume z = x [20];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [termval]),2,4,10,9,12,15,18,20;
                ~(z = x)
                ==> v z =
                    termval M (\y'. if y' = y then a else v y')
                    (if F then V y else V z) [21]
                proof
                  assume ~(z = x) [22];
                  z = y ==> v z = a [23]
                  proof
                    assume z = y [24];
                    ~(y IN FV q /\ ~(y = x)) ==> v y = a [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,4,10,12,15,18,22,24;
                    ~(y IN FV (!! x q)) ==> v z = a [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; IN_DELETE]),2,4,10,12,15,18,22,24,25;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(y IN FV(!!x q))")),2,4,10,9,12,15,18,22,24,26;
                  ~(z = y) ==> v z = v z [27]
                  proof
                    assume ~(z = y) [28];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),2,4,10,9,12,15,18,22,28;
                  v z = (if z = y then a else v z) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,12,15,18,22,23,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),2,4,10,9,12,15,18,22,29;
                (if z = x then a else v z) =
                termval M (\y'. if y' = y then a else v y')
                (if z = x then V y else V z) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,12,15,18,19,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod; o_THM]),2,4,10,9,12,15,18,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,4,10,9,12,15,17;
            !x'.
                x' IN FV q
                ==> valmod (x,a) v x' =
                    (termval M (valmod (y,a) v) o valmod (x,V y) V) x' [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:num")),2,4,10,9,12,15,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),2,4,10,9,12,15,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),2,4,10,9,12,14;
        (\a. a IN Dom M ==> holds M (valmod (x,a) v) q) =
        (\a.
             a IN Dom M
             ==> holds M
                 (termval M (valmod (y,a) v) o valmod (x,V y) V)
                 q) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABS_TAC),2,4,10,9,12,13;
        (!a. a IN Dom M ==> holds M (valmod (x,a) v) q) =
        (!a.
             a IN Dom M
             ==> holds M
                 (termval M (valmod (y,a) v) o valmod (x,V y) V)
                 q) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,4,10,9,12,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS; HOLDS_FORMSUBST]),2,4,10,9,12,33;
      (holds M v p ==> holds M v (!! x q)) =
      (holds M v p
       ==> holds M v (!! y (formsubst (valmod (x,V y) V) q))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),2,4,10,9,11;
      holds M v (p --> !! x q) =
      holds M v (p --> !! y (formsubst (valmod (x,V y) V) q)) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [holds]),2,4,10,9,34;
      !a v. holds M (valmod (y,a) v) p = holds M v p [36]
      proof
        let a be A;
        let v be num->A;
        !x'. x' IN FV p ==> valmod (y,a) v x' = v x' [37]
        proof
          let x' be num;
          x' = y ==> x' IN FV p ==> a = v x' [38]
          proof
            assume x' = y [39];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,39;
          ~(x' = y) ==> x' IN FV p ==> v x' = v x' [40]
          proof
            assume ~(x' = y) [41];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,41;
          x' IN FV p ==> (if x' = y then a else v x') = v x' [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,38,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),2,4,10,9,42;
        !x. x IN FV p ==> valmod (y,a) v x = v x [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),2,4,10,9,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),2,4,10,9,43;
      !v a. holds M (valmod (y,a) v) p = holds M v p [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),2,4,10,9,36;
      holds M v p
      ==> (holds M v p
           ==> (!a.
                    a IN Dom M
                    ==> holds M (valmod (y,a) v)
                        (formsubst (valmod (x,V y) V) q))) =
          (!a.
               a IN Dom M
               ==> holds M v p
               ==> holds M (valmod (y,a) v)
                   (formsubst (valmod (x,V y) V) q)) [45]
      proof
        assume holds M v p [46];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,46;
      ~holds M v p
      ==> (holds M v p
           ==> (!a.
                    a IN Dom M
                    ==> holds M (valmod (y,a) v)
                        (formsubst (valmod (x,V y) V) q))) =
          (!a.
               a IN Dom M
               ==> holds M v p
               ==> holds M (valmod (y,a) v)
                   (formsubst (valmod (x,V y) V) q)) [47]
      proof
        assume ~holds M v p [48];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,48;
      (holds M v p
       ==> (!a.
                a IN Dom M
                ==> holds M (valmod (y,a) v)
                    (formsubst (valmod (x,V y) V) q))) =
      (!a.
           a IN Dom M
           ==> holds M v p
           ==> holds M (valmod (y,a) v)
               (formsubst (valmod (x,V y) V) q)) [49]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "holds M (v:num->A) p")),2,4,10,9,45,47;
      (holds M v p
       ==> (!a.
                a IN Dom M
                ==> holds M (valmod (y,a) v)
                    (formsubst (valmod (x,V y) V) q))) =
      (!a.
           a IN Dom M
           ==> holds M (valmod (y,a) v) p
           ==> holds M (valmod (y,a) v)
               (formsubst (valmod (x,V y) V) q)) [50] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!v a:A. holds M (valmod (y,a) v) p = holds M v p")
  (fun th -> REWRITE_TAC [th])),2,4,10,9,44,49;
      holds M v (p --> !! y (formsubst (valmod (x,V y) V) q)) =
      holds M v (!! y (p --> formsubst (valmod (x,V y) V) q)) [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),2,4,10,9,50;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,4,10,9,35,51;
    holds M v (p --> !! x q) =
    holds M v (p --> !! y (formsubst (valmod (x,V y) V) q)) /\
    holds M v (p --> !! y (formsubst (valmod (x,V y) V) q)) =
    holds M v (!! y (p --> formsubst (valmod (x,V y) V) q)) [52] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(y IN FV(p)) /\\ ~(y IN FV(!!x q))")
  STRIP_ASSUME_TAC),2,4,7,8;
    ?y'.
    holds M v (p --> !! x q) = y' /\
    y' = holds M v (!! y (p --> formsubst (valmod (x,V y) V) q)) [53]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "holds M (v:num->A)\n                    (p --> !!y (formsubst (valmod (x,V y) V) q))")),2,4,52;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),2,4,53;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "y = VARIANT (FV(p) UNION FV(!!x q))")),2,3;
|miz}));;

let PRENEX_RIGHT_EXISTS = Miz3_inline.prove
 (`~(Dom M :A->bool = EMPTY)
   ==> (holds M v (p --> ??x q) <=>
        holds M v (?? (VARIANT (FV(p) UNION FV(??x q)))
                      (p --> formsubst (valmod
                               (x,V(VARIANT (FV(p) UNION FV(??x q)))) V) q)))`,
  ("@binding:Logic/prenex.ml:392:4:PRENEX_RIGHT_EXISTS:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
parameter v be num->A;
parameter p q be form;
parameter x be num;
~(Dom M = {})
==> holds M v (p --> ?? x q) =
    holds M v
    (?? (VARIANT (FV p UNION FV (?? x q)))
    (p -->
     formsubst (valmod (x,V (VARIANT (FV p UNION FV (?? x q)))) V) q)) [1]
proof
  assume ~(Dom M = {}) [2];
  !y.
      VARIANT (FV p UNION FV (?? x q)) = y
      ==> holds M v (p --> ?? x q) =
          holds M v (?? y (p --> formsubst (valmod (x,V y) V) q)) [3]
  proof
    let y be num;
    assume VARIANT (FV p UNION FV (?? x q)) = y [4];
    ~(VARIANT (FV p UNION FV (?? x q)) IN FV p UNION FV (?? x q)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [VARIANT_THM; GSYM FV]),2,4;
    ~(y IN FV p UNION FV (?? x q)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "y"),2,4,5;
    ~(y IN FV p) /\ ~(y IN FV (?? x q)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM DE_MORGAN_THM; GSYM IN_UNION]),2,4,6;
    ~(y IN FV (?? x q))
    ==> ~(y IN FV p)
    ==> holds M v (p --> ?? x q) =
    holds M v (p --> ?? y (formsubst (valmod (x,V y) V) q)) /\
    holds M v (p --> ?? y (formsubst (valmod (x,V y) V) q)) =
    holds M v (?? y (p --> formsubst (valmod (x,V y) V) q)) [8]
    proof
      assume ~(y IN FV (?? x q)) [9];
      assume ~(y IN FV p) [10];
      holds M v p
      ==> holds M v (?? x q) =
          holds M v (?? y (formsubst (valmod (x,V y) V) q)) [11]
      proof
        assume holds M v p [12];
        !a.
            (a IN Dom M /\ holds M (valmod (x,a) v) q) =
            (a IN Dom M /\
             holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) q) [13]
        proof
          let a be A;
          a IN Dom M
          ==> holds M (valmod (x,a) v) q =
              holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) q [14]
          proof
            assume a IN Dom M [15];
            !z.
                z IN FV q
                ==> valmod (x,a) v z =
                    (termval M (valmod (y,a) v) o valmod (x,V y) V) z [16]
            proof
              let z be num;
              z IN FV q
              ==> valmod (x,a) v z =
                  (termval M (valmod (y,a) v) o valmod (x,V y) V) z [17]
              proof
                assume z IN FV q [18];
                z = x
                ==> a =
                    termval M (\y'. if y' = y then a else v y')
                    (if T then V y else V z) [19]
                proof
                  assume z = x [20];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [termval]),2,4,10,9,12,15,18,20;
                ~(z = x)
                ==> v z =
                    termval M (\y'. if y' = y then a else v y')
                    (if F then V y else V z) [21]
                proof
                  assume ~(z = x) [22];
                  z = y ==> v z = a [23]
                  proof
                    assume z = y [24];
                    ~(y IN FV q /\ ~(y = x)) ==> v y = a [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,4,10,12,15,18,22,24;
                    ~(y IN FV (?? x q)) ==> v z = a [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; Not_DEF; Exists_DEF; UNION_EMPTY; IN_DELETE]),2,4,10,12,15,18,22,24,25;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(y IN FV(??x q))")),2,4,10,9,12,15,18,22,24,26;
                  ~(z = y) ==> v z = v z [27]
                  proof
                    assume ~(z = y) [28];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),2,4,10,9,12,15,18,22,28;
                  v z = (if z = y then a else v z) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,12,15,18,22,23,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),2,4,10,9,12,15,18,22,29;
                (if z = x then a else v z) =
                termval M (\y'. if y' = y then a else v y')
                (if z = x then V y else V z) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,12,15,18,19,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod; o_THM]),2,4,10,9,12,15,18,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,4,10,9,12,15,17;
            !x'.
                x' IN FV q
                ==> valmod (x,a) v x' =
                    (termval M (valmod (y,a) v) o valmod (x,V y) V) x' [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:num")),2,4,10,9,12,15,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),2,4,10,9,12,15,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a /\\ b) <=> (a /\\ c))"))),2,4,10,9,12,14;
        (\a. a IN Dom M /\ holds M (valmod (x,a) v) q) =
        (\a.
             a IN Dom M /\
             holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) q) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABS_TAC),2,4,10,9,12,13;
        (?a. a IN Dom M /\ holds M (valmod (x,a) v) q) =
        (?a.
             a IN Dom M /\
             holds M (termval M (valmod (y,a) v) o valmod (x,V y) V) q) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,4,10,9,12,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS; HOLDS_FORMSUBST]),2,4,10,9,12,33;
      (holds M v p ==> holds M v (?? x q)) =
      (holds M v p
       ==> holds M v (?? y (formsubst (valmod (x,V y) V) q))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),2,4,10,9,11;
      holds M v (p --> ?? x q) =
      holds M v (p --> ?? y (formsubst (valmod (x,V y) V) q)) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [holds]),2,4,10,9,34;
      !a v. holds M (valmod (y,a) v) p = holds M v p [36]
      proof
        let a be A;
        let v be num->A;
        !x'. x' IN FV p ==> valmod (y,a) v x' = v x' [37]
        proof
          let x' be num;
          x' = y ==> x' IN FV p ==> a = v x' [38]
          proof
            assume x' = y [39];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,39;
          ~(x' = y) ==> x' IN FV p ==> v x' = v x' [40]
          proof
            assume ~(x' = y) [41];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,41;
          x' IN FV p ==> (if x' = y then a else v x') = v x' [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,38,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),2,4,10,9,42;
        !x. x IN FV p ==> valmod (y,a) v x = v x [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),2,4,10,9,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),2,4,10,9,43;
      !v a. holds M (valmod (y,a) v) p = holds M v p [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),2,4,10,9,36;
      holds M v p
      ==> (holds M v p
           ==> (?a.
                    a IN Dom M /\
                    holds M (valmod (y,a) v)
                    (formsubst (valmod (x,V y) V) q))) =
          (?a.
               a IN Dom M /\
               (holds M v p
                ==> holds M (valmod (y,a) v)
                    (formsubst (valmod (x,V y) V) q))) [45]
      proof
        assume holds M v p [46];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,46;
      ~holds M v p
      ==> (holds M v p
           ==> (?a.
                    a IN Dom M /\
                    holds M (valmod (y,a) v)
                    (formsubst (valmod (x,V y) V) q))) =
          (?a.
               a IN Dom M /\
               (holds M v p
                ==> holds M (valmod (y,a) v)
                    (formsubst (valmod (x,V y) V) q))) [47]
      proof
        assume ~holds M v p [48];
        ?a. a IN Dom M [49]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),2,4,10,9,48;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,4,10,9,48,49;
      (holds M v p
       ==> (?a.
                a IN Dom M /\
                holds M (valmod (y,a) v)
                (formsubst (valmod (x,V y) V) q))) =
      (?a.
           a IN Dom M /\
           (holds M v p
            ==> holds M (valmod (y,a) v)
                (formsubst (valmod (x,V y) V) q))) [50]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "holds M (v:num->A) p")),2,4,10,9,45,47;
      (holds M v p
       ==> (?a.
                a IN Dom M /\
                holds M (valmod (y,a) v)
                (formsubst (valmod (x,V y) V) q))) =
      (?a.
           a IN Dom M /\
           (holds M (valmod (y,a) v) p
            ==> holds M (valmod (y,a) v)
                (formsubst (valmod (x,V y) V) q))) [51] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!v a:A. holds M (valmod (y,a) v) p = holds M v p")
  (fun th -> REWRITE_TAC [th])),2,4,10,9,44,50;
      holds M v (p --> ?? y (formsubst (valmod (x,V y) V) q)) =
      holds M v (?? y (p --> formsubst (valmod (x,V y) V) q)) [52]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),2,4,10,9,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,4,10,9,35,52;
    holds M v (p --> ?? x q) =
    holds M v (p --> ?? y (formsubst (valmod (x,V y) V) q)) /\
    holds M v (p --> ?? y (formsubst (valmod (x,V y) V) q)) =
    holds M v (?? y (p --> formsubst (valmod (x,V y) V) q)) [53] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(y IN FV(p)) /\\ ~(y IN FV(??x q))")
  STRIP_ASSUME_TAC),2,4,7,8;
    ?y'.
    holds M v (p --> ?? x q) = y' /\
    y' = holds M v (?? y (p --> formsubst (valmod (x,V y) V) q)) [54]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "holds M (v:num->A)\n                    (p --> ??y (formsubst (valmod (x,V y) V) q))")),2,4,53;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),2,4,54;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "y = VARIANT (FV(p) UNION FV(??x q))")),2,3;
|miz}));;

let PRENEX_DUALITY_LEMMAS = Miz3_inline.prove
 (`(holds M v (??x p --> q) <=> holds M v (Not q --> !!x (Not p))) /\
   (holds M v (!!x p --> q) <=> holds M v (Not q --> ??x (Not p)))`,
  ("@binding:Logic/prenex.ml:429:4:PRENEX_DUALITY_LEMMAS:0", {miz|parameter M be (?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool);
parameter v be num->?191951;
parameter q p be form;
parameter x be num;
(holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
(M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
(v:num->?191951)
((?? :num->form->form) (x:num) (p:form) --> (q:form)) =
(holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
(M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
(v:num->?191951)
((Not:form->form) (q:form) -->
 (!! :num->form->form) (x:num) ((Not:form->form) (p:form))) /\
(holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
(M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
(v:num->?191951)
((!! :num->form->form) (x:num) (p:form) --> (q:form)) =
(holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
(M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
(v:num->?191951)
((Not:form->form) (q:form) -->
 (?? :num->form->form) (x:num) ((Not:form->form) (p:form))) [1]
proof
  ((?(a:?191951).
        (a:?191951) IN
        (Dom:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->?191951->bool)
        (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)) /\
        (holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
        (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
        ((valmod:num#?191951->(num->?191951)->num->?191951)
         ((x:num),(a:?191951))
        (v:num->?191951))
        (p:form))
   ==> (holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
       (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
       (v:num->?191951)
       (q:form)) =
  (~(holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
    (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
    (v:num->?191951)
    (q:form)
   ==> (!(a:?191951).
            (a:?191951) IN
            (Dom:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->?191951->bool)
            (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
            ==> ~(holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
                 (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
                 ((valmod:num#?191951->(num->?191951)->num->?191951)
                  ((x:num),(a:?191951))
                 (v:num->?191951))
                 (p:form))) /\
  ((!(a:?191951).
        (a:?191951) IN
        (Dom:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->?191951->bool)
        (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
        ==> (holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
            (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
            ((valmod:num#?191951->(num->?191951)->num->?191951)
             ((x:num),(a:?191951))
            (v:num->?191951))
            (p:form))
   ==> (holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
       (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
       (v:num->?191951)
       (q:form)) =
  (~(holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
    (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
    (v:num->?191951)
    (q:form)
   ==> (?(a:?191951).
            (a:?191951) IN
            (Dom:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->?191951->bool)
            (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)) /\
            ~(holds:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool)->(num->?191951)->form->bool)
             (M:(?191951->bool)#(num->(?191951)list->?191951)#(num->(?191951)list->bool))
             ((valmod:num#?191951->(num->?191951)->num->?191951)
              ((x:num),(a:?191951))
             (v:num->?191951))
             (p:form))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HOLDS]),2;
|miz}));;

let PRENEX_LEFT_FORALL = Miz3_inline.prove
 (`~(Dom M :A->bool = EMPTY)
   ==> (holds M v (!!x p --> q) <=>
        holds M v (?? (VARIANT (FV(!!x p) UNION FV(q)))
                      (formsubst (valmod
                        (x,V(VARIANT (FV(!!x p) UNION FV(q)))) V) p --> q)))`,
  ("@binding:Logic/prenex.ml:434:4:PRENEX_LEFT_FORALL:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
parameter v be num->A;
parameter x be num;
parameter p q be form;
~(Dom M = {})
==> (holds M v (!! x p --> q) <=>
     holds M v
     (?? (VARIANT (FV (!! x p) UNION FV q))
     (formsubst (valmod (x,V (VARIANT (FV (!! x p) UNION FV q))) V) p -->
      q)))
proof
  assume ~(Dom M = {}) [hyp];
  holds M v
  (?? (VARIANT (FV (Not q) UNION FV (?? x (Not p))))
  (Not q -->
   formsubst
   (valmod (x,V (VARIANT (FV (Not q) UNION FV (?? x (Not p))))) V)
   (Not p))) <=>
  holds M v
  (?? (VARIANT (FV (!! x p) UNION FV q))
  (formsubst (valmod (x,V (VARIANT (FV (!! x p) UNION FV q))) V) p --> q)) [sufficient2] by REWRITE_TAC [Exists_DEF; Not_DEF; FV; UNION_EMPTY; UNION_COMM; holds; formsubst; TAUT `(~a ==> ~b) <=> (b ==> a)`];
  holds M v (Not q --> ?? x (Not p)) <=>
  holds M v
  (?? (VARIANT (FV (!! x p) UNION FV q))
  (formsubst (valmod (x,V (VARIANT (FV (!! x p) UNION FV q))) V) p --> q)) [sufficient] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP PRENEX_RIGHT_EXISTS th]), hyp, sufficient2;
qed by REWRITE_TAC [PRENEX_DUALITY_LEMMAS], sufficient;
|miz}));;

let PRENEX_LEFT_EXISTS = Miz3_inline.prove
 (`~(Dom M :A->bool = EMPTY)
   ==> (holds M v (??x p --> q) <=>
        holds M v (!! (VARIANT (FV(??x p) UNION FV(q)))
                      (formsubst (valmod
                        (x,V(VARIANT (FV(??x p) UNION FV(q)))) V) p --> q)))`,
  ("@binding:Logic/prenex.ml:445:4:PRENEX_LEFT_EXISTS:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
parameter v be num->A;
parameter x be num;
parameter p q be form;
~(Dom M = {})
==> (holds M v (?? x p --> q) <=>
     holds M v
     (!! (VARIANT (FV (?? x p) UNION FV q))
     (formsubst (valmod (x,V (VARIANT (FV (?? x p) UNION FV q))) V) p -->
      q)))
proof
  assume ~(Dom M = {}) [hyp];
  holds M v
  (!! (VARIANT (FV (Not q) UNION FV (!! x (Not p))))
  (Not q -->
   formsubst
   (valmod (x,V (VARIANT (FV (Not q) UNION FV (!! x (Not p))))) V)
   (Not p))) <=>
  holds M v
  (!! (VARIANT (FV (?? x p) UNION FV q))
  (formsubst (valmod (x,V (VARIANT (FV (?? x p) UNION FV q))) V) p --> q)) [sufficient2] by REWRITE_TAC [Exists_DEF; Not_DEF; FV; UNION_EMPTY; UNION_COMM; holds; formsubst; TAUT `(~a ==> ~b) <=> (b ==> a)`];
  holds M v (Not q --> !! x (Not p)) <=>
  holds M v
  (!! (VARIANT (FV (?? x p) UNION FV q))
  (formsubst (valmod (x,V (VARIANT (FV (?? x p) UNION FV q))) V) p --> q)) [sufficient] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP PRENEX_RIGHT_FORALL th]), hyp, sufficient2;
qed by REWRITE_TAC [PRENEX_DUALITY_LEMMAS], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extras about free variables.                                              *)
(* ------------------------------------------------------------------------- *)

let PRENEX_RIGHT_FORALL_FV = Miz3_inline.prove
 (`FV(p --> !!x q) = FV(!! (VARIANT (FV(p) UNION FV(!!x q)))
                           (p --> formsubst (valmod
                              (x,V(VARIANT (FV(p) UNION FV(!!x q)))) V) q))`,
  ("@binding:Logic/prenex.ml:460:4:PRENEX_RIGHT_FORALL_FV:0", {miz|parameter p q be form;
parameter x be num;
FV (p --> !! x q) =
FV
(!! (VARIANT (FV p UNION FV (!! x q)))
(p --> formsubst (valmod (x,V (VARIANT (FV p UNION FV (!! x q)))) V) q))
proof
  ~(VARIANT (FV (p --> !! x q)) IN FV (p --> !! x q))
  ==> FV p UNION FV q DELETE x =
      FV p DELETE VARIANT (FV p UNION FV q DELETE x) UNION
      FV q DELETE x DELETE VARIANT (FV p UNION FV q DELETE x) [sufficient2] by (REWRITE_TAC [EXTENSION; FV; IN_UNION; IN_DELETE] THEN MESON_TAC []);
  FV p UNION FV q DELETE x =
  FV p DELETE VARIANT (FV p UNION FV q DELETE x) UNION
  FV q DELETE x DELETE VARIANT (FV p UNION FV q DELETE x) [sufficient] by MP_TAC (SPEC `p --> !!x q` VARIANT_THM), sufficient2;
qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(s UNION t) DELETE x = (s DELETE x) UNION (t DELETE x)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FV; FORMSUBST_RENAME; lemma]", sufficient;
|miz}));;

let PRENEX_RIGHT_EXISTS_FV = Miz3_inline.prove
 (`FV(p --> ??x q) =
   FV(?? (VARIANT (FV(p) UNION FV(??x q)))
           (p --> formsubst (valmod
                   (x,V(VARIANT (FV(p) UNION FV(??x q)))) V) q))`,
  ("@binding:Logic/prenex.ml:470:4:PRENEX_RIGHT_EXISTS_FV:0", {miz|parameter p q be form;
parameter x be num;
FV (p --> ?? x q) =
FV
(?? (VARIANT (FV p UNION FV (?? x q)))
(p --> formsubst (valmod (x,V (VARIANT (FV p UNION FV (?? x q)))) V) q))
proof
  ~(VARIANT (FV (p --> ?? x q)) IN FV (p --> ?? x q))
  ==> FV p UNION FV q DELETE x =
      FV p DELETE VARIANT (FV p UNION FV q DELETE x) UNION
      FV q DELETE x DELETE VARIANT (FV p UNION FV q DELETE x) [sufficient2] by (REWRITE_TAC [EXTENSION; FV; FV_EXISTS; IN_UNION; IN_DELETE] THEN MESON_TAC []);
  FV p UNION FV q DELETE x =
  FV p DELETE VARIANT (FV p UNION FV q DELETE x) UNION
  FV q DELETE x DELETE VARIANT (FV p UNION FV q DELETE x) [sufficient] by MP_TAC (SPEC `p --> ??x q` VARIANT_THM), sufficient2;
qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(s UNION t) DELETE x = (s DELETE x) UNION (t DELETE x)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FV; FV_EXISTS; FORMSUBST_RENAME; lemma]", sufficient;
|miz}));;

let PRENEX_LEFT_FORALL_FV = Miz3_inline.prove
 (`FV(!!x p --> q) =
   FV(?? (VARIANT (FV(!!x p) UNION FV(q)))
                      (formsubst (valmod
                        (x,V(VARIANT (FV(!!x p) UNION FV(q)))) V) p --> q))`,
  ("@binding:Logic/prenex.ml:482:4:PRENEX_LEFT_FORALL_FV:0", {miz|parameter x be num;
parameter p q be form;
FV (!! x p --> q) =
FV
(?? (VARIANT (FV (!! x p) UNION FV q))
(formsubst (valmod (x,V (VARIANT (FV (!! x p) UNION FV q))) V) p --> q))
proof
  ~(VARIANT (FV (!! x p --> q)) IN FV (!! x p --> q))
  ==> FV p DELETE x UNION FV q =
      FV p DELETE x DELETE VARIANT (FV p DELETE x UNION FV q) UNION
      FV q DELETE VARIANT (FV p DELETE x UNION FV q) [sufficient2] by (REWRITE_TAC [EXTENSION; FV; FV_EXISTS; IN_UNION; IN_DELETE] THEN MESON_TAC []);
  FV p DELETE x UNION FV q =
  FV p DELETE x DELETE VARIANT (FV p DELETE x UNION FV q) UNION
  FV q DELETE VARIANT (FV p DELETE x UNION FV q) [sufficient] by MP_TAC (SPEC `!!x p --> q` VARIANT_THM), sufficient2;
qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(s UNION t) DELETE x = (s DELETE x) UNION (t DELETE x)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FV; FV_EXISTS; FORMSUBST_RENAME; lemma]", sufficient;
|miz}));;

let PRENEX_LEFT_EXISTS_FV = Miz3_inline.prove
 (`FV(??x p --> q) =
   FV(!! (VARIANT (FV(??x p) UNION FV(q)))
                      (formsubst (valmod
                        (x,V(VARIANT (FV(??x p) UNION FV(q)))) V) p --> q))`,
  ("@binding:Logic/prenex.ml:494:4:PRENEX_LEFT_EXISTS_FV:0", {miz|parameter x be num;
parameter p q be form;
FV (?? x p --> q) =
FV
(!! (VARIANT (FV (?? x p) UNION FV q))
(formsubst (valmod (x,V (VARIANT (FV (?? x p) UNION FV q))) V) p --> q))
proof
  ~(VARIANT (FV (?? x p --> q)) IN FV (?? x p --> q))
  ==> FV p DELETE x UNION FV q =
      FV p DELETE x DELETE VARIANT (FV p DELETE x UNION FV q) UNION
      FV q DELETE VARIANT (FV p DELETE x UNION FV q) [sufficient2] by (REWRITE_TAC [EXTENSION; FV; FV_EXISTS; IN_UNION; IN_DELETE] THEN MESON_TAC []);
  FV p DELETE x UNION FV q =
  FV p DELETE x DELETE VARIANT (FV p DELETE x UNION FV q) UNION
  FV q DELETE VARIANT (FV p DELETE x UNION FV q) [sufficient] by MP_TAC (SPEC `??x p --> q` VARIANT_THM), sufficient2;
qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(s UNION t) DELETE x = (s DELETE x) UNION (t DELETE x)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FV; FV_EXISTS; FORMSUBST_RENAME; lemma]", sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And extras about the language.                                            *)
(* ------------------------------------------------------------------------- *)

let PRENEX_RIGHT_FORALL_LANGUAGE = Miz3_inline.prove
 (`language {(p --> !!x q)} = language {(!! (VARIANT (FV(p) UNION FV(!!x q)))
                           (p --> formsubst (valmod
                              (x,V(VARIANT (FV(p) UNION FV(!!x q)))) V) q))}`,
  ("@binding:Logic/prenex.ml:510:4:PRENEX_RIGHT_FORALL_LANGUAGE:0", {miz|parameter p q be form;
parameter x be num;
(language:(form->bool)->(num#num->bool)#(num#num->bool))
{((p:form) --> (!! :num->form->form) (x:num) (q:form))} =
(language:(form->bool)->(num#num->bool)#(num#num->bool))
{(!! :num->form->form)
 ((VARIANT:(num->bool)->num)
 ((FV:form->num->bool) (p:form) UNION
  (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form))))
 ((p:form) -->
  (formsubst:(num->term)->form->form)
  ((valmod:num#term->(num->term)->num->term)
   ((x:num),
    (V:num->term)
    ((VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) UNION
     (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form)))))
  (V:num->term))
  (q:form))} [1]
proof
  (functions_form:form->num#num->bool) (p:form) UNION
  (functions_form:form->num#num->bool) (q:form),
  (predicates_form:form->num#num->bool) (p:form) UNION
  (predicates_form:form->num#num->bool) (q:form) =
  (functions_form:form->num#num->bool) (p:form) UNION
  (functions_form:form->num#num->bool)
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form)))))
   (V:num->term))
  (q:form)),
  (predicates_form:form->num#num->bool) (p:form) UNION
  (predicates_form:form->num#num->bool)
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form)))))
   (V:num->term))
  (q:form)) [2]
    by REWRITE_TAC [REWRITE_RULE [PAIR_EQ; LANGUAGE_1] FORMSUBST_LANGUAGE_RENAME];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LANGUAGE_1; functions_form; predicates_form]),2;
|miz}));;

let PRENEX_RIGHT_EXISTS_LANGUAGE = Miz3_inline.prove
 (`language {(p --> ??x q)} =
   language {(?? (VARIANT (FV(p) UNION FV(??x q)))
           (p --> formsubst (valmod
                   (x,V(VARIANT (FV(p) UNION FV(??x q)))) V) q))}`,
  ("@binding:Logic/prenex.ml:517:4:PRENEX_RIGHT_EXISTS_LANGUAGE:0", {miz|parameter p q be form;
parameter x be num;
(language:(form->bool)->(num#num->bool)#(num#num->bool))
{((p:form) --> (?? :num->form->form) (x:num) (q:form))} =
(language:(form->bool)->(num#num->bool)#(num#num->bool))
{(?? :num->form->form)
 ((VARIANT:(num->bool)->num)
 ((FV:form->num->bool) (p:form) UNION
  (FV:form->num->bool) ((?? :num->form->form) (x:num) (q:form))))
 ((p:form) -->
  (formsubst:(num->term)->form->form)
  ((valmod:num#term->(num->term)->num->term)
   ((x:num),
    (V:num->term)
    ((VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) UNION
     (FV:form->num->bool) ((?? :num->form->form) (x:num) (q:form)))))
  (V:num->term))
  (q:form))} [1]
proof
  (functions_form:form->num#num->bool) (p:form) UNION
  (functions_form:form->num#num->bool) (q:form),
  (predicates_form:form->num#num->bool) (p:form) UNION
  (predicates_form:form->num#num->bool) (q:form) =
  (functions_form:form->num#num->bool) (p:form) UNION
  (functions_form:form->num#num->bool)
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool)
      ((!! :num->form->form) (x:num) ((q:form) --> (False:form)) -->
       (False:form)))))
   (V:num->term))
  (q:form)),
  (predicates_form:form->num#num->bool) (p:form) UNION
  (predicates_form:form->num#num->bool)
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool)
      ((!! :num->form->form) (x:num) ((q:form) --> (False:form)) -->
       (False:form)))))
   (V:num->term))
  (q:form)) [2]
    by REWRITE_TAC [REWRITE_RULE [PAIR_EQ; LANGUAGE_1] FORMSUBST_LANGUAGE_RENAME];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [LANGUAGE_1;
  functions_form;
  predicates_form;
  Exists_DEF;
  Not_DEF;
  UNION_EMPTY]),2;
|miz}));;

let PRENEX_LEFT_FORALL_LANGUAGE = Miz3_inline.prove
 (`language {(!!x p --> q)} =
   language {(?? (VARIANT (FV(!!x p) UNION FV(q)))
                      (formsubst (valmod
                        (x,V(VARIANT (FV(!!x p) UNION FV(q)))) V) p --> q))}`,
  ("@binding:Logic/prenex.ml:526:4:PRENEX_LEFT_FORALL_LANGUAGE:0", {miz|parameter x be num;
parameter p q be form;
(language:(form->bool)->(num#num->bool)#(num#num->bool))
{((!! :num->form->form) (x:num) (p:form) --> (q:form))} =
(language:(form->bool)->(num#num->bool)#(num#num->bool))
{(?? :num->form->form)
 ((VARIANT:(num->bool)->num)
 ((FV:form->num->bool) ((!! :num->form->form) (x:num) (p:form)) UNION
  (FV:form->num->bool) (q:form)))
 ((formsubst:(num->term)->form->form)
  ((valmod:num#term->(num->term)->num->term)
   ((x:num),
    (V:num->term)
    ((VARIANT:(num->bool)->num)
    ((FV:form->num->bool) ((!! :num->form->form) (x:num) (p:form)) UNION
     (FV:form->num->bool) (q:form))))
  (V:num->term))
  (p:form) -->
  (q:form))} [1]
proof
  (functions_form:form->num#num->bool) (p:form) UNION
  (functions_form:form->num#num->bool) (q:form),
  (predicates_form:form->num#num->bool) (p:form) UNION
  (predicates_form:form->num#num->bool) (q:form) =
  (functions_form:form->num#num->bool)
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) ((!! :num->form->form) (x:num) (p:form)) UNION
      (FV:form->num->bool) (q:form))))
   (V:num->term))
  (p:form)) UNION
  (functions_form:form->num#num->bool) (q:form),
  (predicates_form:form->num#num->bool)
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) ((!! :num->form->form) (x:num) (p:form)) UNION
      (FV:form->num->bool) (q:form))))
   (V:num->term))
  (p:form)) UNION
  (predicates_form:form->num#num->bool) (q:form) [2]
    by REWRITE_TAC [REWRITE_RULE [PAIR_EQ; LANGUAGE_1] FORMSUBST_LANGUAGE_RENAME];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [LANGUAGE_1;
  functions_form;
  predicates_form;
  Exists_DEF;
  Not_DEF;
  UNION_EMPTY]),2;
|miz}));;

let PRENEX_LEFT_EXISTS_LANGUAGE = Miz3_inline.prove
 (`language {(??x p --> q)} =
   language {(!! (VARIANT (FV(??x p) UNION FV(q)))
                      (formsubst (valmod
                        (x,V(VARIANT (FV(??x p) UNION FV(q)))) V) p --> q))}`,
  ("@binding:Logic/prenex.ml:535:4:PRENEX_LEFT_EXISTS_LANGUAGE:0", {miz|parameter x be num;
parameter p q be form;
(language:(form->bool)->(num#num->bool)#(num#num->bool))
{((?? :num->form->form) (x:num) (p:form) --> (q:form))} =
(language:(form->bool)->(num#num->bool)#(num#num->bool))
{(!! :num->form->form)
 ((VARIANT:(num->bool)->num)
 ((FV:form->num->bool) ((?? :num->form->form) (x:num) (p:form)) UNION
  (FV:form->num->bool) (q:form)))
 ((formsubst:(num->term)->form->form)
  ((valmod:num#term->(num->term)->num->term)
   ((x:num),
    (V:num->term)
    ((VARIANT:(num->bool)->num)
    ((FV:form->num->bool) ((?? :num->form->form) (x:num) (p:form)) UNION
     (FV:form->num->bool) (q:form))))
  (V:num->term))
  (p:form) -->
  (q:form))} [1]
proof
  (functions_form:form->num#num->bool) (p:form) UNION
  (functions_form:form->num#num->bool) (q:form),
  (predicates_form:form->num#num->bool) (p:form) UNION
  (predicates_form:form->num#num->bool) (q:form) =
  (functions_form:form->num#num->bool)
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool)
      ((!! :num->form->form) (x:num) ((p:form) --> (False:form)) -->
       (False:form)) UNION
      (FV:form->num->bool) (q:form))))
   (V:num->term))
  (p:form)) UNION
  (functions_form:form->num#num->bool) (q:form),
  (predicates_form:form->num#num->bool)
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool)
      ((!! :num->form->form) (x:num) ((p:form) --> (False:form)) -->
       (False:form)) UNION
      (FV:form->num->bool) (q:form))))
   (V:num->term))
  (p:form)) UNION
  (predicates_form:form->num#num->bool) (q:form) [2]
    by REWRITE_TAC [REWRITE_RULE [PAIR_EQ; LANGUAGE_1] FORMSUBST_LANGUAGE_RENAME];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [LANGUAGE_1;
  functions_form;
  predicates_form;
  Exists_DEF;
  Not_DEF;
  UNION_EMPTY]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proofs that things work properly.                                         *)
(* ------------------------------------------------------------------------- *)

let PRENEX_LEMMA_FORALL = Miz3_inline.prove
 (`P /\
   (FV r1 = FV r2) /\
   (language {r1} = language {r2}) /\
   (!M v. ~(Dom M :A->bool = EMPTY) ==> (holds M v p <=> holds M v q))
   ==> P /\
       (FV(!!z r1) = FV(!!z r2)) /\
       (language {(!!z r1)} = language {(!!z r2)}) /\
       !M v. ~(Dom M :A->bool = EMPTY)
               ==> (holds M v (!!x p) <=> holds M v (!!x q))`,
  ("@binding:Logic/prenex.ml:548:4:PRENEX_LEMMA_FORALL:0", {miz|parameter P be bool;
parameter r1 r2 p q be form;
parameter z x be num;
P /\
FV r1 = FV r2 /\
language {r1} = language {r2} /\
(!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 forall v. ~(Dom M = {}) ==> (holds M v p <=> holds M v q))
==> P /\
    FV (!! z r1) = FV (!! z r2) /\
    language {!! z r1} = language {!! z r2} /\
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     forall v.
         ~(Dom M = {}) ==> (holds M v (!! x p) <=> holds M v (!! x q)))
proof
  P /\
  FV r1 = FV r2 /\
  (functions_form r1 = functions_form r2 /\
   predicates_form r1 = predicates_form r2) /\
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   forall v. ~(Dom M = {}) ==> (holds M v p <=> holds M v q))
  ==> P /\
      FV (!! z r1) = FV (!! z r2) /\
      (functions_form (!! z r1) = functions_form (!! z r2) /\
       predicates_form (!! z r1) = predicates_form (!! z r2)) /\
      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       forall v.
           ~(Dom M = {}) ==> (holds M v (!! x p) <=> holds M v (!! x q))) [sufficient]
  proof
    assume P /\
    FV r1 = FV r2 /\
    (functions_form r1 = functions_form r2 /\
     predicates_form r1 = predicates_form r2) /\
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     forall v. ~(Dom M = {}) ==> (holds M v p <=> holds M v q)) [hyp];
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     forall v.
         ~(Dom M = {}) ==> (holds M v (!! x p) <=> holds M v (!! x q))) [sufficient2] by ASM_SIMP_TAC [HOLDS], hyp;
  qed by ASM_REWRITE_TAC [FV; functions_form; predicates_form], hyp, sufficient2;
qed by REWRITE_TAC [LANGUAGE_1; PAIR_EQ], sufficient;
|miz}));;

let PRENEX_LEMMA_EXISTS = Miz3_inline.prove
 (`P /\
   (FV r1 = FV r2) /\
   (language {r1} = language {r2}) /\
   (!M v. ~(Dom M :A->bool = EMPTY) ==> (holds M v p <=> holds M v q))
   ==> P /\
       (FV(??z r1) = FV(??z r2)) /\
       (language {(??z r1)} = language {(??z r2)}) /\
       !M v. ~(Dom M :A->bool = EMPTY)
               ==> (holds M v (??x p) <=> holds M v (??x q))`,
  ("@binding:Logic/prenex.ml:562:4:PRENEX_LEMMA_EXISTS:0", {miz|parameter P be bool;
parameter r1 r2 p q be form;
parameter z x be num;
P /\
FV r1 = FV r2 /\
language {r1} = language {r2} /\
(!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 forall v. ~(Dom M = {}) ==> (holds M v p <=> holds M v q))
==> P /\
    FV (?? z r1) = FV (?? z r2) /\
    language {?? z r1} = language {?? z r2} /\
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     forall v.
         ~(Dom M = {}) ==> (holds M v (?? x p) <=> holds M v (?? x q)))
proof
  P /\
  FV r1 = FV r2 /\
  (functions_form r1 = functions_form r2 /\
   predicates_form r1 = predicates_form r2) /\
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   forall v. ~(Dom M = {}) ==> (holds M v p <=> holds M v q))
  ==> P /\
      FV (?? z r1) = FV (?? z r2) /\
      (functions_form (?? z r1) = functions_form (?? z r2) /\
       predicates_form (?? z r1) = predicates_form (?? z r2)) /\
      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       forall v.
           ~(Dom M = {}) ==> (holds M v (?? x p) <=> holds M v (?? x q))) [sufficient]
  proof
    assume P /\
    FV r1 = FV r2 /\
    (functions_form r1 = functions_form r2 /\
     predicates_form r1 = predicates_form r2) /\
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     forall v. ~(Dom M = {}) ==> (holds M v p <=> holds M v q)) [hyp];
    functions_form (?? z r1) = functions_form (?? z r2) /\
    predicates_form (?? z r1) = predicates_form (?? z r2) [sufficient3] by ASM_REWRITE_TAC [Exists_DEF; Not_DEF; functions_form; predicates_form], hyp;
    (functions_form (?? z r1) = functions_form (?? z r2) /\
     predicates_form (?? z r1) = predicates_form (?? z r2)) /\
    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     forall v.
         ~(Dom M = {}) ==> (holds M v (?? x p) <=> holds M v (?? x q))) [sufficient2] by ASM_SIMP_TAC [HOLDS], hyp, sufficient3;
  qed by ASM_REWRITE_TAC [FV; FV_EXISTS], hyp, sufficient2;
qed by REWRITE_TAC [LANGUAGE_1; PAIR_EQ], sufficient;
|miz}));;

let PRENEX_RIGHT_THM = Miz3_inline.prove
 (`!p q. qfree p /\ prenex q
         ==> prenex (Prenex_right p q) /\
             (FV(Prenex_right p q) = FV(p --> q)) /\
             (language {(Prenex_right p q)} = language {(p --> q)}) /\
             (!M v. ~(Dom M :A->bool = EMPTY)
                    ==> (holds M v (Prenex_right p q) <=>
                         holds M v (p --> q)))`,
  ("@binding:Logic/prenex.ml:578:4:PRENEX_RIGHT_THM:0", {miz|!p q.
    qfree p /\ prenex q
    ==> prenex (Prenex_right p q) /\
        FV (Prenex_right p q) = FV (p --> q) /\
        language {Prenex_right p q} = language {(p --> q)} /\
        (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         !v.
             ~(Dom M = {})
             ==> holds M v (Prenex_right p q) = holds M v (p --> q)) [1]
proof
  !p.
      qfree p
      ==> (!n q.
               prenex q /\ size q = n
               ==> prenex (Prenex_right p q) /\
                   FV (Prenex_right p q) = FV (p --> q) /\
                   language {Prenex_right p q} = language {(p --> q)} /\
                   (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                    !v.
                        ~(Dom M = {})
                        ==> holds M v (Prenex_right p q) =
                            holds M v (p --> q))) [2]
  proof
    let p be form;
    qfree p
    ==> (!n q.
    prenex q /\ size q = n
    ==> prenex (Prenex_right p q) /\
       FV (Prenex_right p q) = FV (p --> q) /\
       language {Prenex_right p q} = language {(p --> q)} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        !v.
            ~(Dom M = {})
            ==> holds M v (Prenex_right p q) = holds M v (p --> q))) [3]
    proof
      assume qfree p [4];
      !n.
          (!m.
               m < n
               ==> (!q.
                        prenex q /\ size q = m
                        ==> prenex (Prenex_right p q) /\
                            FV (Prenex_right p q) = FV (p --> q) /\
                            language {Prenex_right p q} =
                            language {(p --> q)} /\
                            (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                             !v.
                                 ~(Dom M = {})
                                 ==> holds M v (Prenex_right p q) =
                                     holds M v (p --> q))))
          ==> (!q.
                   prenex q /\ size q = n
                   ==> prenex (Prenex_right p q) /\
                       FV (Prenex_right p q) = FV (p --> q) /\
                       language {Prenex_right p q} =
                       language {(p --> q)} /\
                       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                        !v.
                            ~(Dom M = {})
                            ==> holds M v (Prenex_right p q) =
                                holds M v (p --> q))) [5]
      proof
        let n be num;
        (!m.
             m < n
             ==> (!q.
                      prenex q /\ size q = m
                      ==> prenex (Prenex_right p q) /\
                          FV (Prenex_right p q) = FV (p --> q) /\
                          language {Prenex_right p q} =
                          language {(p --> q)} /\
                          (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                           !v.
                               ~(Dom M = {})
                               ==> holds M v (Prenex_right p q) =
                                   holds M v (p --> q))))
        ==> (!q.
                 prenex q /\ size q = n
                 ==> prenex (Prenex_right p q) /\
                     FV (Prenex_right p q) = FV (p --> q) /\
                     language {Prenex_right p q} = language {(p --> q)} /\
                     (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                      !v.
                          ~(Dom M = {})
                          ==> holds M v (Prenex_right p q) =
                              holds M v (p --> q))) [6]
        proof
          assume !m.
                     m < n
                     ==> (!q.
                              prenex q /\ size q = m
                              ==> prenex (Prenex_right p q) /\
                                  FV (Prenex_right p q) = FV (p --> q) /\
                                  language {Prenex_right p q} =
                                  language {(p --> q)} /\
                                  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                   !v.
                                       ~(Dom M = {})
                                       ==> holds M v (Prenex_right p q) =
                                           holds M v (p --> q))) [7];
          !q.
              prenex q /\ size q = n
              ==> prenex (Prenex_right p q) /\
                  FV (Prenex_right p q) = FV (p --> q) /\
                  language {Prenex_right p q} = language {(p --> q)} /\
                  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   !v.
                       ~(Dom M = {})
                       ==> holds M v (Prenex_right p q) =
                           holds M v (p --> q)) [8]
          proof
            let q be form;
            size q = n
            ==> prenex q
            ==> prenex (Prenex_right p q) /\
                FV (Prenex_right p q) = FV (p --> q) /\
                language {Prenex_right p q} = language {(p --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v (Prenex_right p q) =
                         holds M v (p --> q)) [9]
            proof
              assume size q = n [10];
              assume prenex q [11];
              qfree q
              ==> prenex (Prenex_right p q) /\
                  FV (Prenex_right p q) = FV (p --> q) /\
                  language {Prenex_right p q} = language {(p --> q)} /\
                  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   !v.
                       ~(Dom M = {})
                       ==> holds M v (Prenex_right p q) =
                           holds M v (p --> q)) [12]
              proof
                assume qfree q [13];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [PRENEX_RIGHT; PRENEX]),4,7,10,13;
              !x p'.
                  prenex p'
                  ==> q = !! x p'
                  ==> prenex (Prenex_right p q) /\
                      FV (Prenex_right p q) = FV (p --> q) /\
                      language {Prenex_right p q} =
                      language {(p --> q)} /\
                      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                       !v.
                           ~(Dom M = {})
                           ==> holds M v (Prenex_right p q) =
                               holds M v (p --> q)) [14]
              proof
                let x be num;
                let p' be form;
                assume prenex p' [15];
                assume q = !! x p' [16];
                prenex p'
                ==> q = !! x p'
                ==> size q = n
                ==> (!m q.
                         m < n /\ prenex q /\ size q = m
                         ==> prenex (Prenex_right p q) /\
                             FV (Prenex_right p q) = FV (p --> q) /\
                             language {Prenex_right p q} =
                             language {(p --> q)} /\
                             (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                              !v.
                                  ~(Dom M = {})
                                  ==> holds M v (Prenex_right p q) =
                                      holds M v (p --> q)))
                ==> prenex
                    (Prenex_right p
                    (formsubst
                     (valmod (x,V (VARIANT (FV p UNION FV (!! x p'))))
                     V)
                    p')) /\
                    FV
                    (Prenex_right p
                    (formsubst
                     (valmod (x,V (VARIANT (FV p UNION FV (!! x p'))))
                     V)
                    p')) =
                    FV
                    (p -->
                     formsubst
                     (valmod (x,V (VARIANT (FV p UNION FV (!! x p'))))
                     V)
                     p') /\
                    language
                    {Prenex_right p
                     (formsubst
                      (valmod (x,V (VARIANT (FV p UNION FV (!! x p'))))
                      V)
                     p')} =
                    language
                    {(p -->
                      formsubst
                      (valmod (x,V (VARIANT (FV p UNION FV (!! x p'))))
                      V)
                      p')} /\
                    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     !v.
                         ~(Dom M = {})
                         ==> holds M v
                             (Prenex_right p
                             (formsubst
                              (valmod
                               (x,
                                V (VARIANT (FV p UNION FV (!! x p'))))
                              V)
                             p')) =
                             holds M v
                             (p -->
                              formsubst
                              (valmod
                               (x,
                                V (VARIANT (FV p UNION FV (!! x p'))))
                              V)
                              p')) [17]
                proof
                  assume prenex p' [18];
                  assume q = !! x p' [19];
                  assume size q = n [20];
                  assume !m q.
                             m < n /\ prenex q /\ size q = m
                             ==> prenex (Prenex_right p q) /\
                                 FV (Prenex_right p q) = FV (p --> q) /\
                                 language {Prenex_right p q} =
                                 language {(p --> q)} /\
                                 (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                  !v.
                                      ~(Dom M = {})
                                      ==> holds M v (Prenex_right p q) =
                                          holds M v (p --> q)) [21];
                  prenex p'
                  ==> q = !! x p'
                  ==> (!m q'.
                           m < size q /\ prenex q' /\ size q' = m
                           ==> prenex (Prenex_right p q') /\
                               FV (Prenex_right p q') = FV (p --> q') /\
                               language {Prenex_right p q'} =
                               language {(p --> q')} /\
                               (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                !v.
                                    ~(Dom M = {})
                                    ==> holds M v (Prenex_right p q') =
                                        holds M v (p --> q')))
                  ==> size p' < size q /\ prenex p' [22]
                  proof
                    assume prenex p' [23];
                    assume q = !! x p' [24];
                    assume !m q'.
                               m < size q /\ prenex q' /\ size q' = m
                               ==> prenex (Prenex_right p q') /\
                                   FV (Prenex_right p q') =
                                   FV (p --> q') /\
                                   language {Prenex_right p q'} =
                                   language {(p --> q')} /\
                                   (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                    !v.
                                        ~(Dom M = {})
                                        ==> holds M v
                                            (Prenex_right p q') =
                                            holds M v (p --> q')) [25];
                    size p' < 1 + size p' [26]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,25,24,23;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE]),4,25,24,23,26;
                  size q = n ==> size p' < n /\ prenex p' [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,21,19,18,22;
                  size p' < n /\ prenex p' [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "size q = n")),4,21,20,19,18,27;
                  size p' < n /\
                  prenex
                  (formsubst
                   (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                  p') /\
                  size
                  (formsubst
                   (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                  p') =
                  size p' [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_FORMSUBST; SIZE_FORMSUBST]),4,21,20,19,18,28;
                  ?m.
                      m < n /\
                      prenex
                      (formsubst
                       (valmod
                        (x,V (VARIANT (FV p UNION FV (!! x p'))))
                       V)
                      p') /\
                      size
                      (formsubst
                       (valmod
                        (x,V (VARIANT (FV p UNION FV (!! x p'))))
                       V)
                      p') =
                      m [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "size p'")),4,21,20,19,18,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,21,20,19,18,30;
                prenex
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                p')) /\
                FV
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                p')) =
                FV
                (p -->
                 formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                 p') /\
                language
                {Prenex_right p
                 (formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                 p')} =
                language
                {(p -->
                  formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                  p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (Prenex_right p
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (!! x p'))))
                          V)
                         p')) =
                         holds M v
                         (p -->
                          formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (!! x p'))))
                          V)
                          p')) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),4,7,10,16,15,17;
                prenex
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                p')) /\
                FV
                (!! (VARIANT (FV p UNION FV (!! x p')))
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                p'))) =
                FV
                (!! (VARIANT (FV p UNION FV (!! x p')))
                (p -->
                 formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                 p')) /\
                language
                {!! (VARIANT (FV p UNION FV (!! x p')))
                 (Prenex_right p
                 (formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                 p'))} =
                language
                {!! (VARIANT (FV p UNION FV (!! x p')))
                 (p -->
                  formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                  p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (!! (VARIANT (FV p UNION FV (!! x p')))
                         (Prenex_right p
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (!! x p'))))
                          V)
                         p'))) =
                         holds M v
                         (!! (VARIANT (FV p UNION FV (!! x p')))
                         (p -->
                          formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (!! x p'))))
                          V)
                          p'))) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_LEMMA_FORALL),4,7,10,16,15,31;
                prenex
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                p')) /\
                FV
                (!! (VARIANT (FV p UNION FV (!! x p')))
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                p'))) =
                FV (p --> !! x p') /\
                language
                {!! (VARIANT (FV p UNION FV (!! x p')))
                 (Prenex_right p
                 (formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                 p'))} =
                language {(p --> !! x p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (!! (VARIANT (FV p UNION FV (!! x p')))
                         (Prenex_right p
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (!! x p'))))
                          V)
                         p'))) =
                         holds M v
                         (!! (VARIANT (FV p UNION FV (!! x p')))
                         (p -->
                          formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (!! x p'))))
                          V)
                          p'))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_RIGHT_FORALL_FV; PRENEX_RIGHT_FORALL_LANGUAGE]),4,7,10,16,15,32;
                prenex
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                p')) /\
                FV
                (!! (VARIANT (FV p UNION FV (!! x p')))
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                p'))) =
                FV (p --> !! x p') /\
                language
                {!! (VARIANT (FV p UNION FV (!! x p')))
                 (Prenex_right p
                 (formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (!! x p')))) V)
                 p'))} =
                language {(p --> !! x p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (!! (VARIANT (FV p UNION FV (!! x p')))
                         (Prenex_right p
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (!! x p'))))
                          V)
                         p'))) =
                         holds M v (p --> !! x p')) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PRENEX_RIGHT_FORALL; PRENEX_RIGHT_EXISTS]),4,7,10,16,15,33;
                prenex
                (let y = VARIANT (FV p UNION FV (!! x p')) in
                 !! y
                 (Prenex_right p (formsubst (valmod (x,V y) V) p'))) /\
                FV
                (let y = VARIANT (FV p UNION FV (!! x p')) in
                 !! y
                 (Prenex_right p (formsubst (valmod (x,V y) V) p'))) =
                FV (p --> !! x p') /\
                language
                {(let y = VARIANT (FV p UNION FV (!! x p')) in
                  !! y
                  (Prenex_right p (formsubst (valmod (x,V y) V) p')))} =
                language {(p --> !! x p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (let y = VARIANT (FV p UNION FV (!! x p')) in
                          !! y
                          (Prenex_right p
                          (formsubst (valmod (x,V y) V) p'))) =
                         holds M v (p --> !! x p')) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; PRENEX]),4,7,10,16,15,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_RIGHT]),4,7,10,16,15,35;
              !x p'.
                  prenex p'
                  ==> q = ?? x p'
                  ==> prenex (Prenex_right p q) /\
                      FV (Prenex_right p q) = FV (p --> q) /\
                      language {Prenex_right p q} =
                      language {(p --> q)} /\
                      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                       !v.
                           ~(Dom M = {})
                           ==> holds M v (Prenex_right p q) =
                               holds M v (p --> q)) [36]
              proof
                let x be num;
                let p' be form;
                assume prenex p' [37];
                assume q = ?? x p' [38];
                prenex p'
                ==> q = ?? x p'
                ==> size q = n
                ==> (!m q.
                         m < n /\ prenex q /\ size q = m
                         ==> prenex (Prenex_right p q) /\
                             FV (Prenex_right p q) = FV (p --> q) /\
                             language {Prenex_right p q} =
                             language {(p --> q)} /\
                             (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                              !v.
                                  ~(Dom M = {})
                                  ==> holds M v (Prenex_right p q) =
                                      holds M v (p --> q)))
                ==> prenex
                    (Prenex_right p
                    (formsubst
                     (valmod (x,V (VARIANT (FV p UNION FV (?? x p'))))
                     V)
                    p')) /\
                    FV
                    (Prenex_right p
                    (formsubst
                     (valmod (x,V (VARIANT (FV p UNION FV (?? x p'))))
                     V)
                    p')) =
                    FV
                    (p -->
                     formsubst
                     (valmod (x,V (VARIANT (FV p UNION FV (?? x p'))))
                     V)
                     p') /\
                    language
                    {Prenex_right p
                     (formsubst
                      (valmod (x,V (VARIANT (FV p UNION FV (?? x p'))))
                      V)
                     p')} =
                    language
                    {(p -->
                      formsubst
                      (valmod (x,V (VARIANT (FV p UNION FV (?? x p'))))
                      V)
                      p')} /\
                    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     !v.
                         ~(Dom M = {})
                         ==> holds M v
                             (Prenex_right p
                             (formsubst
                              (valmod
                               (x,
                                V (VARIANT (FV p UNION FV (?? x p'))))
                              V)
                             p')) =
                             holds M v
                             (p -->
                              formsubst
                              (valmod
                               (x,
                                V (VARIANT (FV p UNION FV (?? x p'))))
                              V)
                              p')) [39]
                proof
                  assume prenex p' [40];
                  assume q = ?? x p' [41];
                  assume size q = n [42];
                  assume !m q.
                             m < n /\ prenex q /\ size q = m
                             ==> prenex (Prenex_right p q) /\
                                 FV (Prenex_right p q) = FV (p --> q) /\
                                 language {Prenex_right p q} =
                                 language {(p --> q)} /\
                                 (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                  !v.
                                      ~(Dom M = {})
                                      ==> holds M v (Prenex_right p q) =
                                          holds M v (p --> q)) [43];
                  prenex p'
                  ==> q = ?? x p'
                  ==> (!m q'.
                           m < size q /\ prenex q' /\ size q' = m
                           ==> prenex (Prenex_right p q') /\
                               FV (Prenex_right p q') = FV (p --> q') /\
                               language {Prenex_right p q'} =
                               language {(p --> q')} /\
                               (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                !v.
                                    ~(Dom M = {})
                                    ==> holds M v (Prenex_right p q') =
                                        holds M v (p --> q')))
                  ==> size p' < size q /\ prenex p' [44]
                  proof
                    assume prenex p' [45];
                    assume q = ?? x p' [46];
                    assume !m q'.
                               m < size q /\ prenex q' /\ size q' = m
                               ==> prenex (Prenex_right p q') /\
                                   FV (Prenex_right p q') =
                                   FV (p --> q') /\
                                   language {Prenex_right p q'} =
                                   language {(p --> q')} /\
                                   (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                    !v.
                                        ~(Dom M = {})
                                        ==> holds M v
                                            (Prenex_right p q') =
                                            holds M v (p --> q')) [47];
                    size p' < 3 + size p' [48]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,47,46,45;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE]),4,47,46,45,48;
                  size q = n ==> size p' < n /\ prenex p' [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,43,41,40,44;
                  size p' < n /\ prenex p' [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "size q = n")),4,43,42,41,40,49;
                  size p' < n /\
                  prenex
                  (formsubst
                   (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                  p') /\
                  size
                  (formsubst
                   (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                  p') =
                  size p' [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_FORMSUBST; SIZE_FORMSUBST]),4,43,42,41,40,50;
                  ?m.
                      m < n /\
                      prenex
                      (formsubst
                       (valmod
                        (x,V (VARIANT (FV p UNION FV (?? x p'))))
                       V)
                      p') /\
                      size
                      (formsubst
                       (valmod
                        (x,V (VARIANT (FV p UNION FV (?? x p'))))
                       V)
                      p') =
                      m [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "size p'")),4,43,42,41,40,51;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,43,42,41,40,52;
                prenex
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                p')) /\
                FV
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                p')) =
                FV
                (p -->
                 formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                 p') /\
                language
                {Prenex_right p
                 (formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                 p')} =
                language
                {(p -->
                  formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                  p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (Prenex_right p
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (?? x p'))))
                          V)
                         p')) =
                         holds M v
                         (p -->
                          formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (?? x p'))))
                          V)
                          p')) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),4,7,10,38,37,39;
                prenex
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                p')) /\
                FV
                (?? (VARIANT (FV p UNION FV (?? x p')))
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                p'))) =
                FV
                (?? (VARIANT (FV p UNION FV (?? x p')))
                (p -->
                 formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                 p')) /\
                language
                {?? (VARIANT (FV p UNION FV (?? x p')))
                 (Prenex_right p
                 (formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                 p'))} =
                language
                {?? (VARIANT (FV p UNION FV (?? x p')))
                 (p -->
                  formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                  p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (?? (VARIANT (FV p UNION FV (?? x p')))
                         (Prenex_right p
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (?? x p'))))
                          V)
                         p'))) =
                         holds M v
                         (?? (VARIANT (FV p UNION FV (?? x p')))
                         (p -->
                          formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (?? x p'))))
                          V)
                          p'))) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_LEMMA_EXISTS),4,7,10,38,37,53;
                prenex
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                p')) /\
                FV
                (?? (VARIANT (FV p UNION FV (?? x p')))
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                p'))) =
                FV (p --> ?? x p') /\
                language
                {?? (VARIANT (FV p UNION FV (?? x p')))
                 (Prenex_right p
                 (formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                 p'))} =
                language {(p --> ?? x p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (?? (VARIANT (FV p UNION FV (?? x p')))
                         (Prenex_right p
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (?? x p'))))
                          V)
                         p'))) =
                         holds M v
                         (?? (VARIANT (FV p UNION FV (?? x p')))
                         (p -->
                          formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (?? x p'))))
                          V)
                          p'))) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_RIGHT_EXISTS_FV; PRENEX_RIGHT_EXISTS_LANGUAGE]),4,7,10,38,37,54;
                prenex
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                p')) /\
                FV
                (?? (VARIANT (FV p UNION FV (?? x p')))
                (Prenex_right p
                (formsubst
                 (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                p'))) =
                FV (p --> ?? x p') /\
                language
                {?? (VARIANT (FV p UNION FV (?? x p')))
                 (Prenex_right p
                 (formsubst
                  (valmod (x,V (VARIANT (FV p UNION FV (?? x p')))) V)
                 p'))} =
                language {(p --> ?? x p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (?? (VARIANT (FV p UNION FV (?? x p')))
                         (Prenex_right p
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV p UNION FV (?? x p'))))
                          V)
                         p'))) =
                         holds M v (p --> ?? x p')) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PRENEX_RIGHT_FORALL; PRENEX_RIGHT_EXISTS]),4,7,10,38,37,55;
                prenex
                (let y = VARIANT (FV p UNION FV (?? x p')) in
                 ?? y
                 (Prenex_right p (formsubst (valmod (x,V y) V) p'))) /\
                FV
                (let y = VARIANT (FV p UNION FV (?? x p')) in
                 ?? y
                 (Prenex_right p (formsubst (valmod (x,V y) V) p'))) =
                FV (p --> ?? x p') /\
                language
                {(let y = VARIANT (FV p UNION FV (?? x p')) in
                  ?? y
                  (Prenex_right p (formsubst (valmod (x,V y) V) p')))} =
                language {(p --> ?? x p')} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (let y = VARIANT (FV p UNION FV (?? x p')) in
                          ?? y
                          (Prenex_right p
                          (formsubst (valmod (x,V y) V) p'))) =
                         holds M v (p --> ?? x p')) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; PRENEX]),4,7,10,38,37,56;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_RIGHT]),4,7,10,38,37,57;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [prenex_CASES]))),4,7,11,10,12,14,36;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,7,9;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),4,7,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC num_WF),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!p. qfree p\n        ==> !n q. prenex(q) /\\ (size(q) = n)\n                  ==> prenex (Prenex_right p q) /\\\n                      (FV(Prenex_right p q) = FV(p --> q)) /\\\n                      (language {(Prenex_right p q)} = language {(p --> q)}) /\\\n                      (!M v. ~(Dom M :A->bool = EMPTY)\n                              ==> (holds M v (Prenex_right p q) <=>\n                                   holds M v (p --> q)))")
  (fun th -> MESON_TAC [th])),2;
|miz}));;

let PRENEX_LEFT_THM = Miz3_inline.prove
 (`!p q. prenex p /\ prenex q
         ==> prenex (Prenex_left p q) /\
             (FV(Prenex_left p q) = FV(p --> q)) /\
             (language {(Prenex_left p q)} = language {(p --> q)}) /\
             (!M v. ~(Dom M :A->bool = EMPTY)
                    ==> (holds M v (Prenex_left p q) <=> holds M v (p --> q)))`,
  ("@binding:Logic/prenex.ml:614:4:PRENEX_LEFT_THM:0", {miz|!p q.
    prenex p /\ prenex q
    ==> prenex (Prenex_left p q) /\
        FV (Prenex_left p q) = FV (p --> q) /\
        language {Prenex_left p q} = language {(p --> q)} /\
        (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         !v.
             ~(Dom M = {})
             ==> holds M v (Prenex_left p q) = holds M v (p --> q)) [1]
proof
  !q.
      prenex q
      ==> (!n p.
               prenex p /\ size p = n
               ==> prenex (Prenex_left p q) /\
                   FV (Prenex_left p q) = FV (p --> q) /\
                   language {Prenex_left p q} = language {(p --> q)} /\
                   (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                    !v.
                        ~(Dom M = {})
                        ==> holds M v (Prenex_left p q) =
                            holds M v (p --> q))) [2]
  proof
    let q be form;
    prenex q
    ==> (!n p.
    prenex p /\ size p = n
    ==> prenex (Prenex_left p q) /\
       FV (Prenex_left p q) = FV (p --> q) /\
       language {Prenex_left p q} = language {(p --> q)} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        !v.
            ~(Dom M = {})
            ==> holds M v (Prenex_left p q) = holds M v (p --> q))) [3]
    proof
      assume prenex q [4];
      !n.
          (!m.
               m < n
               ==> (!p.
                        prenex p /\ size p = m
                        ==> prenex (Prenex_left p q) /\
                            FV (Prenex_left p q) = FV (p --> q) /\
                            language {Prenex_left p q} =
                            language {(p --> q)} /\
                            (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                             !v.
                                 ~(Dom M = {})
                                 ==> holds M v (Prenex_left p q) =
                                     holds M v (p --> q))))
          ==> (!p.
                   prenex p /\ size p = n
                   ==> prenex (Prenex_left p q) /\
                       FV (Prenex_left p q) = FV (p --> q) /\
                       language {Prenex_left p q} =
                       language {(p --> q)} /\
                       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                        !v.
                            ~(Dom M = {})
                            ==> holds M v (Prenex_left p q) =
                                holds M v (p --> q))) [5]
      proof
        let n be num;
        (!m.
             m < n
             ==> (!p.
                      prenex p /\ size p = m
                      ==> prenex (Prenex_left p q) /\
                          FV (Prenex_left p q) = FV (p --> q) /\
                          language {Prenex_left p q} =
                          language {(p --> q)} /\
                          (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                           !v.
                               ~(Dom M = {})
                               ==> holds M v (Prenex_left p q) =
                                   holds M v (p --> q))))
        ==> (!p.
                 prenex p /\ size p = n
                 ==> prenex (Prenex_left p q) /\
                     FV (Prenex_left p q) = FV (p --> q) /\
                     language {Prenex_left p q} = language {(p --> q)} /\
                     (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                      !v.
                          ~(Dom M = {})
                          ==> holds M v (Prenex_left p q) =
                              holds M v (p --> q))) [6]
        proof
          assume !m.
                     m < n
                     ==> (!p.
                              prenex p /\ size p = m
                              ==> prenex (Prenex_left p q) /\
                                  FV (Prenex_left p q) = FV (p --> q) /\
                                  language {Prenex_left p q} =
                                  language {(p --> q)} /\
                                  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                   !v.
                                       ~(Dom M = {})
                                       ==> holds M v (Prenex_left p q) =
                                           holds M v (p --> q))) [7];
          !p.
              prenex p /\ size p = n
              ==> prenex (Prenex_left p q) /\
                  FV (Prenex_left p q) = FV (p --> q) /\
                  language {Prenex_left p q} = language {(p --> q)} /\
                  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   !v.
                       ~(Dom M = {})
                       ==> holds M v (Prenex_left p q) =
                           holds M v (p --> q)) [8]
          proof
            let p be form;
            size p = n
            ==> prenex p
            ==> prenex (Prenex_left p q) /\
                FV (Prenex_left p q) = FV (p --> q) /\
                language {Prenex_left p q} = language {(p --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v (Prenex_left p q) =
                         holds M v (p --> q)) [9]
            proof
              assume size p = n [10];
              assume prenex p [11];
              qfree p
              ==> prenex (Prenex_left p q) /\
                  FV (Prenex_left p q) = FV (p --> q) /\
                  language {Prenex_left p q} = language {(p --> q)} /\
                  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   !v.
                       ~(Dom M = {})
                       ==> holds M v (Prenex_left p q) =
                           holds M v (p --> q)) [12]
              proof
                assume qfree p [13];
                qfree p /\ prenex q [14]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,7,10,13;
                prenex (Prenex_right p q) /\
                FV (Prenex_right p q) = FV (p --> q) /\
                language {Prenex_right p q} = language {(p --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v (Prenex_right p q) =
                         holds M v (p --> q)) [15]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_RIGHT_THM),4,7,10,13,14;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRENEX_LEFT; PRENEX]),4,7,10,13,15;
              !x p'.
                  prenex p'
                  ==> p = !! x p'
                  ==> prenex (Prenex_left p q) /\
                      FV (Prenex_left p q) = FV (p --> q) /\
                      language {Prenex_left p q} = language {(p --> q)} /\
                      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                       !v.
                           ~(Dom M = {})
                           ==> holds M v (Prenex_left p q) =
                               holds M v (p --> q)) [16]
              proof
                let x be num;
                let p' be form;
                assume prenex p' [17];
                assume p = !! x p' [18];
                prenex p'
                ==> p = !! x p'
                ==> size p = n
                ==> (!m p.
                         m < n /\ prenex p /\ size p = m
                         ==> prenex (Prenex_left p q) /\
                             FV (Prenex_left p q) = FV (p --> q) /\
                             language {Prenex_left p q} =
                             language {(p --> q)} /\
                             (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                              !v.
                                  ~(Dom M = {})
                                  ==> holds M v (Prenex_left p q) =
                                      holds M v (p --> q)))
                ==> prenex
                    (Prenex_left
                     (formsubst
                      (valmod (x,V (VARIANT (FV (!! x p') UNION FV q)))
                      V)
                     p')
                    q) /\
                    FV
                    (Prenex_left
                     (formsubst
                      (valmod (x,V (VARIANT (FV (!! x p') UNION FV q)))
                      V)
                     p')
                    q) =
                    FV
                    (formsubst
                     (valmod (x,V (VARIANT (FV (!! x p') UNION FV q)))
                     V)
                     p' -->
                     q) /\
                    language
                    {Prenex_left
                     (formsubst
                      (valmod (x,V (VARIANT (FV (!! x p') UNION FV q)))
                      V)
                     p')
                     q} =
                    language
                    {(formsubst
                      (valmod (x,V (VARIANT (FV (!! x p') UNION FV q)))
                      V)
                      p' -->
                      q)} /\
                    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     !v.
                         ~(Dom M = {})
                         ==> holds M v
                             (Prenex_left
                              (formsubst
                               (valmod
                                (x,
                                 V (VARIANT (FV (!! x p') UNION FV q)))
                               V)
                              p')
                             q) =
                             holds M v
                             (formsubst
                              (valmod
                               (x,
                                V (VARIANT (FV (!! x p') UNION FV q)))
                              V)
                              p' -->
                              q)) [19]
                proof
                  assume prenex p' [20];
                  assume p = !! x p' [21];
                  assume size p = n [22];
                  assume !m p.
                             m < n /\ prenex p /\ size p = m
                             ==> prenex (Prenex_left p q) /\
                                 FV (Prenex_left p q) = FV (p --> q) /\
                                 language {Prenex_left p q} =
                                 language {(p --> q)} /\
                                 (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                  !v.
                                      ~(Dom M = {})
                                      ==> holds M v (Prenex_left p q) =
                                          holds M v (p --> q)) [23];
                  prenex p'
                  ==> p = !! x p'
                  ==> (!m p'.
                           m < size p /\ prenex p' /\ size p' = m
                           ==> prenex (Prenex_left p' q) /\
                               FV (Prenex_left p' q) = FV (p' --> q) /\
                               language {Prenex_left p' q} =
                               language {(p' --> q)} /\
                               (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                !v.
                                    ~(Dom M = {})
                                    ==> holds M v (Prenex_left p' q) =
                                        holds M v (p' --> q)))
                  ==> size p' < size p /\ prenex p' [24]
                  proof
                    assume prenex p' [25];
                    assume p = !! x p' [26];
                    assume !m p'.
                               m < size p /\ prenex p' /\ size p' = m
                               ==> prenex (Prenex_left p' q) /\
                                   FV (Prenex_left p' q) =
                                   FV (p' --> q) /\
                                   language {Prenex_left p' q} =
                                   language {(p' --> q)} /\
                                   (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                    !v.
                                        ~(Dom M = {})
                                        ==> holds M v
                                            (Prenex_left p' q) =
                                            holds M v (p' --> q)) [27];
                    size p' < 1 + size p' [28]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,27,26,25;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE]),4,27,26,25,28;
                  size p = n ==> size p' < n /\ prenex p' [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,23,21,20,24;
                  size p' < n /\ prenex p' [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "size p = n")),4,23,22,21,20,29;
                  size p' < n /\
                  prenex
                  (formsubst
                   (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                  p') /\
                  size
                  (formsubst
                   (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                  p') =
                  size p' [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_FORMSUBST; SIZE_FORMSUBST]),4,23,22,21,20,30;
                  ?m.
                      m < n /\
                      prenex
                      (formsubst
                       (valmod
                        (x,V (VARIANT (FV (!! x p') UNION FV q)))
                       V)
                      p') /\
                      size
                      (formsubst
                       (valmod
                        (x,V (VARIANT (FV (!! x p') UNION FV q)))
                       V)
                      p') =
                      m [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "size p'")),4,23,22,21,20,31;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,23,22,21,20,32;
                prenex
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                q) /\
                FV
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                q) =
                FV
                (formsubst
                 (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p' -->
                 q) /\
                language
                {Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                 q} =
                language
                {(formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                  p' -->
                  q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (Prenex_left
                          (formsubst
                           (valmod
                            (x,V (VARIANT (FV (!! x p') UNION FV q)))
                           V)
                          p')
                         q) =
                         holds M v
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV (!! x p') UNION FV q)))
                          V)
                          p' -->
                          q)) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),4,7,10,18,17,19;
                prenex
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                q) /\
                FV
                (?? (VARIANT (FV (!! x p') UNION FV q))
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                q)) =
                FV
                (?? (VARIANT (FV (!! x p') UNION FV q))
                (formsubst
                 (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p' -->
                 q)) /\
                language
                {?? (VARIANT (FV (!! x p') UNION FV q))
                 (Prenex_left
                  (formsubst
                   (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                  p')
                 q)} =
                language
                {?? (VARIANT (FV (!! x p') UNION FV q))
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                  p' -->
                  q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (?? (VARIANT (FV (!! x p') UNION FV q))
                         (Prenex_left
                          (formsubst
                           (valmod
                            (x,V (VARIANT (FV (!! x p') UNION FV q)))
                           V)
                          p')
                         q)) =
                         holds M v
                         (?? (VARIANT (FV (!! x p') UNION FV q))
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV (!! x p') UNION FV q)))
                          V)
                          p' -->
                          q))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_LEMMA_EXISTS),4,7,10,18,17,33;
                prenex
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                q) /\
                FV
                (?? (VARIANT (FV (!! x p') UNION FV q))
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                q)) =
                FV (!! x p' --> q) /\
                language
                {?? (VARIANT (FV (!! x p') UNION FV q))
                 (Prenex_left
                  (formsubst
                   (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                  p')
                 q)} =
                language {(!! x p' --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (?? (VARIANT (FV (!! x p') UNION FV q))
                         (Prenex_left
                          (formsubst
                           (valmod
                            (x,V (VARIANT (FV (!! x p') UNION FV q)))
                           V)
                          p')
                         q)) =
                         holds M v
                         (?? (VARIANT (FV (!! x p') UNION FV q))
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV (!! x p') UNION FV q)))
                          V)
                          p' -->
                          q))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_LEFT_FORALL_FV; PRENEX_LEFT_FORALL_LANGUAGE]),4,7,10,18,17,34;
                prenex
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                q) /\
                FV
                (?? (VARIANT (FV (!! x p') UNION FV q))
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                 p')
                q)) =
                FV (!! x p' --> q) /\
                language
                {?? (VARIANT (FV (!! x p') UNION FV q))
                 (Prenex_left
                  (formsubst
                   (valmod (x,V (VARIANT (FV (!! x p') UNION FV q))) V)
                  p')
                 q)} =
                language {(!! x p' --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (?? (VARIANT (FV (!! x p') UNION FV q))
                         (Prenex_left
                          (formsubst
                           (valmod
                            (x,V (VARIANT (FV (!! x p') UNION FV q)))
                           V)
                          p')
                         q)) =
                         holds M v (!! x p' --> q)) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PRENEX_LEFT_FORALL; PRENEX_LEFT_EXISTS]),4,7,10,18,17,35;
                prenex
                (let y = VARIANT (FV (!! x p') UNION FV q) in
                 ?? y (Prenex_left (formsubst (valmod (x,V y) V) p') q)) /\
                FV
                (let y = VARIANT (FV (!! x p') UNION FV q) in
                 ?? y (Prenex_left (formsubst (valmod (x,V y) V) p') q)) =
                FV (!! x p' --> q) /\
                language
                {(let y = VARIANT (FV (!! x p') UNION FV q) in
                  ?? y
                  (Prenex_left (formsubst (valmod (x,V y) V) p') q))} =
                language {(!! x p' --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (let y = VARIANT (FV (!! x p') UNION FV q) in
                          ?? y
                          (Prenex_left
                           (formsubst (valmod (x,V y) V) p')
                          q)) =
                         holds M v (!! x p' --> q)) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; PRENEX]),4,7,10,18,17,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_LEFT]),4,7,10,18,17,37;
              !x p'.
                  prenex p'
                  ==> p = ?? x p'
                  ==> prenex (Prenex_left p q) /\
                      FV (Prenex_left p q) = FV (p --> q) /\
                      language {Prenex_left p q} = language {(p --> q)} /\
                      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                       !v.
                           ~(Dom M = {})
                           ==> holds M v (Prenex_left p q) =
                               holds M v (p --> q)) [38]
              proof
                let x be num;
                let p' be form;
                assume prenex p' [39];
                assume p = ?? x p' [40];
                prenex p'
                ==> p = ?? x p'
                ==> size p = n
                ==> (!m p.
                         m < n /\ prenex p /\ size p = m
                         ==> prenex (Prenex_left p q) /\
                             FV (Prenex_left p q) = FV (p --> q) /\
                             language {Prenex_left p q} =
                             language {(p --> q)} /\
                             (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                              !v.
                                  ~(Dom M = {})
                                  ==> holds M v (Prenex_left p q) =
                                      holds M v (p --> q)))
                ==> prenex
                    (Prenex_left
                     (formsubst
                      (valmod (x,V (VARIANT (FV (?? x p') UNION FV q)))
                      V)
                     p')
                    q) /\
                    FV
                    (Prenex_left
                     (formsubst
                      (valmod (x,V (VARIANT (FV (?? x p') UNION FV q)))
                      V)
                     p')
                    q) =
                    FV
                    (formsubst
                     (valmod (x,V (VARIANT (FV (?? x p') UNION FV q)))
                     V)
                     p' -->
                     q) /\
                    language
                    {Prenex_left
                     (formsubst
                      (valmod (x,V (VARIANT (FV (?? x p') UNION FV q)))
                      V)
                     p')
                     q} =
                    language
                    {(formsubst
                      (valmod (x,V (VARIANT (FV (?? x p') UNION FV q)))
                      V)
                      p' -->
                      q)} /\
                    (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     !v.
                         ~(Dom M = {})
                         ==> holds M v
                             (Prenex_left
                              (formsubst
                               (valmod
                                (x,
                                 V (VARIANT (FV (?? x p') UNION FV q)))
                               V)
                              p')
                             q) =
                             holds M v
                             (formsubst
                              (valmod
                               (x,
                                V (VARIANT (FV (?? x p') UNION FV q)))
                              V)
                              p' -->
                              q)) [41]
                proof
                  assume prenex p' [42];
                  assume p = ?? x p' [43];
                  assume size p = n [44];
                  assume !m p.
                             m < n /\ prenex p /\ size p = m
                             ==> prenex (Prenex_left p q) /\
                                 FV (Prenex_left p q) = FV (p --> q) /\
                                 language {Prenex_left p q} =
                                 language {(p --> q)} /\
                                 (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                  !v.
                                      ~(Dom M = {})
                                      ==> holds M v (Prenex_left p q) =
                                          holds M v (p --> q)) [45];
                  prenex p'
                  ==> p = ?? x p'
                  ==> (!m p'.
                           m < size p /\ prenex p' /\ size p' = m
                           ==> prenex (Prenex_left p' q) /\
                               FV (Prenex_left p' q) = FV (p' --> q) /\
                               language {Prenex_left p' q} =
                               language {(p' --> q)} /\
                               (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                !v.
                                    ~(Dom M = {})
                                    ==> holds M v (Prenex_left p' q) =
                                        holds M v (p' --> q)))
                  ==> size p' < size p /\ prenex p' [46]
                  proof
                    assume prenex p' [47];
                    assume p = ?? x p' [48];
                    assume !m p'.
                               m < size p /\ prenex p' /\ size p' = m
                               ==> prenex (Prenex_left p' q) /\
                                   FV (Prenex_left p' q) =
                                   FV (p' --> q) /\
                                   language {Prenex_left p' q} =
                                   language {(p' --> q)} /\
                                   (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                    !v.
                                        ~(Dom M = {})
                                        ==> holds M v
                                            (Prenex_left p' q) =
                                            holds M v (p' --> q)) [49];
                    size p' < 3 + size p' [50]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,49,48,47;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE]),4,49,48,47,50;
                  size p = n ==> size p' < n /\ prenex p' [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,45,43,42,46;
                  size p' < n /\ prenex p' [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "size p = n")),4,45,44,43,42,51;
                  size p' < n /\
                  prenex
                  (formsubst
                   (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                  p') /\
                  size
                  (formsubst
                   (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                  p') =
                  size p' [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_FORMSUBST; SIZE_FORMSUBST]),4,45,44,43,42,52;
                  ?m.
                      m < n /\
                      prenex
                      (formsubst
                       (valmod
                        (x,V (VARIANT (FV (?? x p') UNION FV q)))
                       V)
                      p') /\
                      size
                      (formsubst
                       (valmod
                        (x,V (VARIANT (FV (?? x p') UNION FV q)))
                       V)
                      p') =
                      m [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "size p'")),4,45,44,43,42,53;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,45,44,43,42,54;
                prenex
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                q) /\
                FV
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                q) =
                FV
                (formsubst
                 (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p' -->
                 q) /\
                language
                {Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                 q} =
                language
                {(formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                  p' -->
                  q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (Prenex_left
                          (formsubst
                           (valmod
                            (x,V (VARIANT (FV (?? x p') UNION FV q)))
                           V)
                          p')
                         q) =
                         holds M v
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV (?? x p') UNION FV q)))
                          V)
                          p' -->
                          q)) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),4,7,10,40,39,41;
                prenex
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                q) /\
                FV
                (!! (VARIANT (FV (?? x p') UNION FV q))
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                q)) =
                FV
                (!! (VARIANT (FV (?? x p') UNION FV q))
                (formsubst
                 (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p' -->
                 q)) /\
                language
                {!! (VARIANT (FV (?? x p') UNION FV q))
                 (Prenex_left
                  (formsubst
                   (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                  p')
                 q)} =
                language
                {!! (VARIANT (FV (?? x p') UNION FV q))
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                  p' -->
                  q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (!! (VARIANT (FV (?? x p') UNION FV q))
                         (Prenex_left
                          (formsubst
                           (valmod
                            (x,V (VARIANT (FV (?? x p') UNION FV q)))
                           V)
                          p')
                         q)) =
                         holds M v
                         (!! (VARIANT (FV (?? x p') UNION FV q))
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV (?? x p') UNION FV q)))
                          V)
                          p' -->
                          q))) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_LEMMA_FORALL),4,7,10,40,39,55;
                prenex
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                q) /\
                FV
                (!! (VARIANT (FV (?? x p') UNION FV q))
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                q)) =
                FV (?? x p' --> q) /\
                language
                {!! (VARIANT (FV (?? x p') UNION FV q))
                 (Prenex_left
                  (formsubst
                   (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                  p')
                 q)} =
                language {(?? x p' --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (!! (VARIANT (FV (?? x p') UNION FV q))
                         (Prenex_left
                          (formsubst
                           (valmod
                            (x,V (VARIANT (FV (?? x p') UNION FV q)))
                           V)
                          p')
                         q)) =
                         holds M v
                         (!! (VARIANT (FV (?? x p') UNION FV q))
                         (formsubst
                          (valmod
                           (x,V (VARIANT (FV (?? x p') UNION FV q)))
                          V)
                          p' -->
                          q))) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_LEFT_EXISTS_FV; PRENEX_LEFT_EXISTS_LANGUAGE]),4,7,10,40,39,56;
                prenex
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                q) /\
                FV
                (!! (VARIANT (FV (?? x p') UNION FV q))
                (Prenex_left
                 (formsubst
                  (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                 p')
                q)) =
                FV (?? x p' --> q) /\
                language
                {!! (VARIANT (FV (?? x p') UNION FV q))
                 (Prenex_left
                  (formsubst
                   (valmod (x,V (VARIANT (FV (?? x p') UNION FV q))) V)
                  p')
                 q)} =
                language {(?? x p' --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (!! (VARIANT (FV (?? x p') UNION FV q))
                         (Prenex_left
                          (formsubst
                           (valmod
                            (x,V (VARIANT (FV (?? x p') UNION FV q)))
                           V)
                          p')
                         q)) =
                         holds M v (?? x p' --> q)) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PRENEX_LEFT_FORALL; PRENEX_LEFT_EXISTS]),4,7,10,40,39,57;
                prenex
                (let y = VARIANT (FV (?? x p') UNION FV q) in
                 !! y (Prenex_left (formsubst (valmod (x,V y) V) p') q)) /\
                FV
                (let y = VARIANT (FV (?? x p') UNION FV q) in
                 !! y (Prenex_left (formsubst (valmod (x,V y) V) p') q)) =
                FV (?? x p' --> q) /\
                language
                {(let y = VARIANT (FV (?? x p') UNION FV q) in
                  !! y
                  (Prenex_left (formsubst (valmod (x,V y) V) p') q))} =
                language {(?? x p' --> q)} /\
                (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 !v.
                     ~(Dom M = {})
                     ==> holds M v
                         (let y = VARIANT (FV (?? x p') UNION FV q) in
                          !! y
                          (Prenex_left
                           (formsubst (valmod (x,V y) V) p')
                          q)) =
                         holds M v (?? x p' --> q)) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; PRENEX]),4,7,10,40,39,58;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_LEFT]),4,7,10,40,39,59;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [prenex_CASES]))),4,7,11,10,12,16,38;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,7,9;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),4,7,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC num_WF),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!q. prenex(q)\n        ==> !n p. prenex(p) /\\ (size(p) = n)\n                  ==> prenex (Prenex_left p q) /\\\n                      (FV(Prenex_left p q) = FV(p --> q)) /\\\n                      (language {(Prenex_left p q)} = language {(p --> q)}) /\\\n                      (!M v. ~(Dom M :A->bool = EMPTY)\n                              ==> (holds M v (Prenex_left p q) <=>\n                                   holds M v (p --> q)))")
  (fun th -> MESON_TAC [th])),2;
|miz}));;

let PRENEX_THM = Miz3_inline.prove
 (`!p. prenex(Prenex p) /\
       (FV(Prenex p) = FV(p)) /\
       (language {(Prenex p)} = language {p}) /\
       !M v. ~(Dom M = EMPTY)
             ==> (holds M (v:num->A) (Prenex p) <=> holds M v p)`,
  ("@binding:Logic/prenex.ml:651:4:PRENEX_THM:0", {miz|!p. (prenex (Prenex p) /\
FV (Prenex p) = FV p /\
language {Prenex p} = language {p} /\
(!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 forall v. ~(Dom M = {}) ==> (holds M v (Prenex p) <=> holds M v p)))
proof
  (forall p q.
       prenex p /\ prenex q
       ==> prenex (Prenex_left p q) /\
           FV (Prenex_left p q) = FV p UNION FV q /\
           (functions_form (Prenex_left p q) = functions_form (p --> q) /\
            predicates_form (Prenex_left p q) = predicates_form (p --> q)) /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex_left p q) <=>
                     holds M v p ==> holds M v q)))
  ==> (forall a0 a1.
           (prenex (Prenex a0) /\
            FV (Prenex a0) = FV a0 /\
            (functions_form (Prenex a0) = functions_form a0 /\
             predicates_form (Prenex a0) = predicates_form a0) /\
            (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             forall v.
                 ~(Dom M = {})
                 ==> (holds M v (Prenex a0) <=> holds M v a0))) /\
           prenex (Prenex a1) /\
           FV (Prenex a1) = FV a1 /\
           (functions_form (Prenex a1) = functions_form a1 /\
            predicates_form (Prenex a1) = predicates_form a1) /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex a1) <=> holds M v a1))
           ==> prenex (Prenex_left (Prenex a0) (Prenex a1)) /\
               FV (Prenex_left (Prenex a0) (Prenex a1)) =
               FV a0 UNION FV a1 /\
               (functions_form (Prenex_left (Prenex a0) (Prenex a1)) =
                functions_form (a0 --> a1) /\
                predicates_form (Prenex_left (Prenex a0) (Prenex a1)) =
                predicates_form (a0 --> a1)) /\
               (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                forall v.
                    ~(Dom M = {})
                    ==> (holds M v (Prenex_left (Prenex a0) (Prenex a1)) <=>
                         holds M v a0 ==> holds M v a1))) /\
      (forall a0 a1.
           prenex (Prenex a1) /\
           FV (Prenex a1) = FV a1 /\
           (functions_form (Prenex a1) = functions_form a1 /\
            predicates_form (Prenex a1) = predicates_form a1) /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex a1) <=> holds M v a1))
           ==> prenex (Prenex a1) /\
               FV (Prenex a1) DELETE a0 = FV a1 DELETE a0 /\
               (functions_form (!! a0 (Prenex a1)) =
                functions_form (!! a0 a1) /\
                predicates_form (!! a0 (Prenex a1)) =
                predicates_form (!! a0 a1)) /\
               (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                forall v.
                    ~(Dom M = {})
                    ==> ((forall a.
                              a IN Dom M
                              ==> holds M (valmod (a0,a) v) (Prenex a1)) <=>
                         (forall a.
                              a IN Dom M ==> holds M (valmod (a0,a) v) a1)))) [sufficient5] by (REWRITE_TAC [functions_form; predicates_form] THEN MESON_TAC []);
  (forall p q.
       prenex p /\ prenex q
       ==> prenex (Prenex_left p q) /\
           FV (Prenex_left p q) = FV (p --> q) /\
           language {Prenex_left p q} = language {(p --> q)} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex_left p q) <=> holds M v (p --> q))))
  ==> (forall a0 a1.
           (prenex (Prenex a0) /\
            FV (Prenex a0) = FV a0 /\
            language {Prenex a0} = language {a0} /\
            (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             forall v.
                 ~(Dom M = {})
                 ==> (holds M v (Prenex a0) <=> holds M v a0))) /\
           prenex (Prenex a1) /\
           FV (Prenex a1) = FV a1 /\
           language {Prenex a1} = language {a1} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex a1) <=> holds M v a1))
           ==> prenex (Prenex_left (Prenex a0) (Prenex a1)) /\
               FV (Prenex_left (Prenex a0) (Prenex a1)) = FV (a0 --> a1) /\
               language {Prenex_left (Prenex a0) (Prenex a1)} =
               language {(a0 --> a1)} /\
               (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                forall v.
                    ~(Dom M = {})
                    ==> (holds M v (Prenex_left (Prenex a0) (Prenex a1)) <=>
                         holds M v a0 ==> holds M v a1))) /\
      (forall a0 a1.
           prenex (Prenex a1) /\
           FV (Prenex a1) = FV a1 /\
           language {Prenex a1} = language {a1} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex a1) <=> holds M v a1))
           ==> prenex (Prenex a1) /\
               FV (!! a0 (Prenex a1)) = FV (!! a0 a1) /\
               language {!! a0 (Prenex a1)} = language {!! a0 a1} /\
               (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                forall v.
                    ~(Dom M = {})
                    ==> ((forall a.
                              a IN Dom M
                              ==> holds M (valmod (a0,a) v) (Prenex a1)) <=>
                         (forall a.
                              a IN Dom M ==> holds M (valmod (a0,a) v) a1)))) [sufficient4] by REWRITE_TAC [HOLDS; FV; LANGUAGE_1; PAIR_EQ], sufficient5;
  (forall a0 a1.
       (prenex (Prenex a0) /\
        FV (Prenex a0) = FV a0 /\
        language {Prenex a0} = language {a0} /\
        (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         forall v.
             ~(Dom M = {}) ==> (holds M v (Prenex a0) <=> holds M v a0))) /\
       prenex (Prenex a1) /\
       FV (Prenex a1) = FV a1 /\
       language {Prenex a1} = language {a1} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        forall v.
            ~(Dom M = {}) ==> (holds M v (Prenex a1) <=> holds M v a1))
       ==> prenex (Prenex_left (Prenex a0) (Prenex a1)) /\
           FV (Prenex_left (Prenex a0) (Prenex a1)) = FV (a0 --> a1) /\
           language {Prenex_left (Prenex a0) (Prenex a1)} =
           language {(a0 --> a1)} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex_left (Prenex a0) (Prenex a1)) <=>
                     holds M v a0 ==> holds M v a1))) /\
  (forall a0 a1.
       prenex (Prenex a1) /\
       FV (Prenex a1) = FV a1 /\
       language {Prenex a1} = language {a1} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        forall v.
            ~(Dom M = {}) ==> (holds M v (Prenex a1) <=> holds M v a1))
       ==> prenex (Prenex a1) /\
           FV (!! a0 (Prenex a1)) = FV (!! a0 a1) /\
           language {!! a0 (Prenex a1)} = language {!! a0 a1} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> ((forall a.
                          a IN Dom M
                          ==> holds M (valmod (a0,a) v) (Prenex a1)) <=>
                     (forall a.
                          a IN Dom M ==> holds M (valmod (a0,a) v) a1)))) [sufficient3] by MP_TAC PRENEX_LEFT_THM, sufficient4;
  (forall a0 a1.
       (prenex (Prenex a0) /\
        FV (Prenex a0) = FV a0 /\
        language {Prenex a0} = language {a0} /\
        (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         forall v.
             ~(Dom M = {}) ==> (holds M v (Prenex a0) <=> holds M v a0))) /\
       prenex (Prenex a1) /\
       FV (Prenex a1) = FV a1 /\
       language {Prenex a1} = language {a1} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        forall v.
            ~(Dom M = {}) ==> (holds M v (Prenex a1) <=> holds M v a1))
       ==> prenex (Prenex_left (Prenex a0) (Prenex a1)) /\
           FV (Prenex_left (Prenex a0) (Prenex a1)) = FV (a0 --> a1) /\
           language {Prenex_left (Prenex a0) (Prenex a1)} =
           language {(a0 --> a1)} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex_left (Prenex a0) (Prenex a1)) <=>
                     holds M v (a0 --> a1)))) /\
  (forall a0 a1.
       prenex (Prenex a1) /\
       FV (Prenex a1) = FV a1 /\
       language {Prenex a1} = language {a1} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        forall v.
            ~(Dom M = {}) ==> (holds M v (Prenex a1) <=> holds M v a1))
       ==> prenex (Prenex a1) /\
           FV (!! a0 (Prenex a1)) = FV (!! a0 a1) /\
           language {!! a0 (Prenex a1)} = language {!! a0 a1} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (!! a0 (Prenex a1)) <=>
                     holds M v (!! a0 a1)))) [sufficient2] by REWRITE_TAC [HOLDS], sufficient3;
  (prenex (Prenex False) /\
   FV (Prenex False) = FV False /\
   language {Prenex False} = language {False} /\
   (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    forall v.
        ~(Dom M = {}) ==> (holds M v (Prenex False) <=> holds M v False))) /\
  (forall a0 a1.
       prenex (Prenex (Atom a0 a1)) /\
       FV (Prenex (Atom a0 a1)) = FV (Atom a0 a1) /\
       language {Prenex (Atom a0 a1)} = language {Atom a0 a1} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        forall v.
            ~(Dom M = {})
            ==> (holds M v (Prenex (Atom a0 a1)) <=>
                 holds M v (Atom a0 a1)))) /\
  (forall a0 a1.
       (prenex (Prenex a0) /\
        FV (Prenex a0) = FV a0 /\
        language {Prenex a0} = language {a0} /\
        (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         forall v.
             ~(Dom M = {}) ==> (holds M v (Prenex a0) <=> holds M v a0))) /\
       prenex (Prenex a1) /\
       FV (Prenex a1) = FV a1 /\
       language {Prenex a1} = language {a1} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        forall v.
            ~(Dom M = {}) ==> (holds M v (Prenex a1) <=> holds M v a1))
       ==> prenex (Prenex (a0 --> a1)) /\
           FV (Prenex (a0 --> a1)) = FV (a0 --> a1) /\
           language {Prenex (a0 --> a1)} = language {(a0 --> a1)} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex (a0 --> a1)) <=>
                     holds M v (a0 --> a1)))) /\
  (forall a0 a1.
       prenex (Prenex a1) /\
       FV (Prenex a1) = FV a1 /\
       language {Prenex a1} = language {a1} /\
       (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        forall v.
            ~(Dom M = {}) ==> (holds M v (Prenex a1) <=> holds M v a1))
       ==> prenex (Prenex (!! a0 a1)) /\
           FV (Prenex (!! a0 a1)) = FV (!! a0 a1) /\
           language {Prenex (!! a0 a1)} = language {!! a0 a1} /\
           (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            forall v.
                ~(Dom M = {})
                ==> (holds M v (Prenex (!! a0 a1)) <=>
                     holds M v (!! a0 a1)))) [sufficient] by REWRITE_TAC [PRENEX; Prenex_DEF], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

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
  ("@binding:Logic/prenex.ml:15:4:QFREE:0", {miz|(qfree:form->bool) (False:form) = (T:bool) /\
(qfree:form->bool) (True:form) = (T:bool) /\
(!(a:num) (l:(term)list).
     (qfree:form->bool)
     ((Atom:num->(term)list->form) (a:num) (l:(term)list)) =
     (T:bool)) /\
(!(p:form).
     (qfree:form->bool) ((Not:form->form) (p:form)) =
     (qfree:form->bool) (p:form)) /\
(!(p:form) (q:form).
     (qfree:form->bool) ((p:form) || (q:form)) =
     ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form))) /\
(!(p:form) (q:form).
     (qfree:form->bool) ((p:form) && (q:form)) =
     ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form))) /\
(!(p:form) (q:form).
     (qfree:form->bool) ((p:form) --> (q:form)) =
     ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form))) /\
(!(p:form) (q:form).
     (qfree:form->bool) ((p:form) <-> (q:form)) =
     ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form))) /\
(!(x:num) (p:form).
     (qfree:form->bool) ((!! :num->form->form) (x:num) (p:form)) =
     (F:bool)) /\
(!(x:num) (p:form).
     (qfree:form->bool) ((?? :num->form->form) (x:num) (p:form)) =
     (F:bool)) [1] by REWRITE_TAC
  [Not_DEF; True_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; qfree; CONJ_ACI];
|miz}));;

let QFREE_FORMSUBST = Miz3_inline.prove
 (`!p v. qfree (formsubst v p) <=> qfree p`,
  ("@binding:Logic/prenex.ml:29:4:QFREE_FORMSUBST:0", {miz|!(p:form) (v:num->term).
    (qfree:form->bool)
    ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) =
    (qfree:form->bool) (p:form) [1]
proof
  !(v:num->term) (a0:form) (a1:form).
      (!(v:num->term).
           (qfree:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a1:form)) =
           (qfree:form->bool) (a1:form))
      ==> (!(v:num->term).
               (qfree:form->bool)
               ((formsubst:(num->term)->form->form) (v:num->term)
               (a0:form)) =
               (qfree:form->bool) (a0:form))
      ==> ((qfree:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a0:form)) /\
           (qfree:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a1:form))) =
          ((qfree:form->bool) (a0:form) /\
           (qfree:form->bool) (a1:form)) [2]
  proof
    let v be num->term;
    let a0 a1 be form;
    assume !(v:num->term).
               (qfree:form->bool)
               ((formsubst:(num->term)->form->form) (v:num->term)
               (a1:form)) =
               (qfree:form->bool) (a1:form) [3];
    assume !(v:num->term).
               (qfree:form->bool)
               ((formsubst:(num->term)->form->form) (v:num->term)
               (a0:form)) =
               (qfree:form->bool) (a0:form) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(a0:form) (a1:form).
      (!(v:num->term).
           (qfree:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a0:form)) =
           (qfree:form->bool) (a0:form)) /\
      (!(v:num->term).
           (qfree:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a1:form)) =
           (qfree:form->bool) (a1:form))
      ==> (!(v:num->term).
               ((qfree:form->bool)
                ((formsubst:(num->term)->form->form) (v:num->term)
                (a0:form)) /\
                (qfree:form->bool)
                ((formsubst:(num->term)->form->form) (v:num->term)
                (a1:form))) =
               ((qfree:form->bool) (a0:form) /\
                (qfree:form->bool) (a1:form))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(v:num->term).
       (qfree:form->bool)
       ((formsubst:(num->term)->form->form) (v:num->term) (False:form)) =
       (qfree:form->bool) (False:form)) /\
  (!(a0:num) (a1:(term)list) (v:num->term).
       (qfree:form->bool)
       ((formsubst:(num->term)->form->form) (v:num->term)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) =
       (qfree:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(v:num->term).
            (qfree:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a0:form)) =
            (qfree:form->bool) (a0:form)) /\
       (!(v:num->term).
            (qfree:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a1:form)) =
            (qfree:form->bool) (a1:form))
       ==> (!(v:num->term).
                (qfree:form->bool)
                ((formsubst:(num->term)->form->form) (v:num->term)
                ((a0:form) --> (a1:form))) =
                (qfree:form->bool) ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(v:num->term).
            (qfree:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a1:form)) =
            (qfree:form->bool) (a1:form))
       ==> (!(v:num->term).
                (qfree:form->bool)
                ((formsubst:(num->term)->form->form) (v:num->term)
                ((!! :num->form->form) (a0:num) (a1:form))) =
                (qfree:form->bool)
                ((!! :num->form->form) (a0:num) (a1:form)))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [formsubst; qfree; LET_DEF; LET_END_DEF]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),6;
|miz}));;

let QFREE_BV_EMPTY = Miz3_inline.prove
 (`!p. qfree(p) <=> (BV(p) = EMPTY)`,
  ("@binding:Logic/prenex.ml:35:4:QFREE_BV_EMPTY:0", {miz|!(p:form).
    (qfree:form->bool) (p:form) = (BV:form->num->bool) (p:form) = {} [1]
proof
  !(a0:form) (a1:form).
      (qfree:form->bool) (a1:form) =
      (BV:form->num->bool) (a1:form) =
      {}
      ==> (qfree:form->bool) (a0:form) =
          (BV:form->num->bool) (a0:form) =
          {}
      ==> ((qfree:form->bool) (a0:form) /\
           (qfree:form->bool) (a1:form)) =
          (BV:form->num->bool) (a0:form) UNION
          (BV:form->num->bool) (a1:form) =
          {} [2]
  proof
    let a0 a1 be form;
    assume (qfree:form->bool) (a1:form) =
           (BV:form->num->bool) (a1:form) =
           {} [3];
    assume (qfree:form->bool) (a0:form) =
           (BV:form->num->bool) (a0:form) =
           {} [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EMPTY_UNION]),4,3;
  !(a0:num) (a1:form).
      (a0:num) INSERT (BV:form->num->bool) (a1:form) = {}
      ==> (qfree:form->bool) (a1:form) =
          (BV:form->num->bool) (a1:form) =
          {}
      ==> (F:bool) [5]
  proof
    let a0 be num;
    let a1 be form;
    assume (a0:num) INSERT (BV:form->num->bool) (a1:form) = {} [6];
    assume (qfree:form->bool) (a1:form) =
           (BV:form->num->bool) (a1:form) =
           {} [7];
    (!(x:num).
         ~((x:num) = (a0:num) \/
           (x:num) IN (BV:form->num->bool) (a1:form)))
    ==> (qfree:form->bool) (a1:form) =
        (!(x:num). ~((x:num) IN (BV:form->num->bool) (a1:form)))
    ==> (F:bool) [8]
    proof
      assume !(x:num).
                 ~((x:num) = (a0:num) \/
                   (x:num) IN (BV:form->num->bool) (a1:form)) [9];
      assume (qfree:form->bool) (a1:form) =
             (!(x:num). ~((x:num) IN (BV:form->num->bool) (a1:form))) [10];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),10,9;
    (F:bool) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [EXTENSION; IN_INSERT; NOT_IN_EMPTY])),7,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EMPTY_UNION]),7,6,11;
  (!(a0:form) (a1:form).
       (qfree:form->bool) (a0:form) =
       (BV:form->num->bool) (a0:form) =
       {} /\
       (qfree:form->bool) (a1:form) =
       (BV:form->num->bool) (a1:form) =
       {}
       ==> ((qfree:form->bool) (a0:form) /\
            (qfree:form->bool) (a1:form)) =
           (BV:form->num->bool) (a0:form) UNION
           (BV:form->num->bool) (a1:form) =
           {}) /\
  (!(a0:num) (a1:form).
       (qfree:form->bool) (a1:form) =
       (BV:form->num->bool) (a1:form) =
       {}
       ==> ~((a0:num) INSERT (BV:form->num->bool) (a1:form) = {})) [12]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
  (qfree:form->bool) (False:form) =
  (BV:form->num->bool) (False:form) =
  {} /\
  (!(a0:num) (a1:(term)list).
       (qfree:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
       (BV:form->num->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
       {}) /\
  (!(a0:form) (a1:form).
       (qfree:form->bool) (a0:form) =
       (BV:form->num->bool) (a0:form) =
       {} /\
       (qfree:form->bool) (a1:form) =
       (BV:form->num->bool) (a1:form) =
       {}
       ==> (qfree:form->bool) ((a0:form) --> (a1:form)) =
           (BV:form->num->bool) ((a0:form) --> (a1:form)) =
           {}) /\
  (!(a0:num) (a1:form).
       (qfree:form->bool) (a1:form) =
       (BV:form->num->bool) (a1:form) =
       {}
       ==> (qfree:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form)) =
           (BV:form->num->bool)
           ((!! :num->form->form) (a0:num) (a1:form)) =
           {}) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [qfree; BV]),12;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),13;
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
  ("@binding:Logic/prenex.ml:56:4:prenex_INDUCT_NOT:0", {miz|!(P:form->bool).
    (!(p:form).
         (qfree:form->bool) (p:form) ==> (P:form->bool) (p:form)) /\
    (!(x:num) (p:form).
         (P:form->bool) (p:form)
         ==> (P:form->bool) ((!! :num->form->form) (x:num) (p:form))) /\
    (!(x:?190030) (p:form).
         (P:form->bool) (p:form)
         ==> (P:form->bool) ((Not:form->form) (p:form)))
    ==> (!(a:form).
             (prenex:form->bool) (a:form) ==> (P:form->bool) (a:form)) [1]
proof
  let P be form->bool;
  (!(p:form). (qfree:form->bool) (p:form) ==> (P:form->bool) (p:form)) /\
  (!(x:num) (p:form).
       (P:form->bool) (p:form)
       ==> (P:form->bool) ((!! :num->form->form) (x:num) (p:form))) /\
  (!(x:?190030) (p:form).
       (P:form->bool) (p:form)
       ==> (P:form->bool) ((Not:form->form) (p:form)))
  ==> (!(a:form).
           (prenex:form->bool) (a:form) ==> (P:form->bool) (a:form)) [2]
  proof
    assume (!(p:form).
                (qfree:form->bool) (p:form) ==> (P:form->bool) (p:form)) /\
           (!(x:num) (p:form).
                (P:form->bool) (p:form)
                ==> (P:form->bool)
                    ((!! :num->form->form) (x:num) (p:form))) /\
           (!(x:?190030) (p:form).
                (P:form->bool) (p:form)
                ==> (P:form->bool) ((Not:form->form) (p:form))) [3];
    (!(p:form).
         (qfree:form->bool) (p:form) ==> (P:form->bool) (p:form)) /\
    (!(x:num) (p:form).
         (P:form->bool) (p:form)
         ==> (P:form->bool) ((!! :num->form->form) (x:num) (p:form))) /\
    (!(x:num) (p:form).
         (P:form->bool) (p:form)
         ==> (P:form->bool)
             ((Not:form->form)
             ((!! :num->form->form) (x:num)
             ((Not:form->form) (p:form))))) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
    (!(p:form).
         (qfree:form->bool) (p:form) ==> (P:form->bool) (p:form)) /\
    (!(x:num) (p:form).
         (P:form->bool) (p:form)
         ==> (P:form->bool) ((!! :num->form->form) (x:num) (p:form))) /\
    (!(x:num) (p:form).
         (P:form->bool) (p:form)
         ==> (P:form->bool) ((?? :num->form->form) (x:num) (p:form))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Exists_DEF]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC prenex_INDUCT),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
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
  ("@binding:Logic/prenex.ml:64:4:PRENEX:0", {miz|(prenex:form->bool) (False:form) = (T:bool) /\
(prenex:form->bool) (True:form) = (T:bool) /\
(!(a:num) (l:(term)list).
     (prenex:form->bool)
     ((Atom:num->(term)list->form) (a:num) (l:(term)list)) =
     (T:bool)) /\
(!(p:form).
     (prenex:form->bool) ((Not:form->form) (p:form)) =
     ((qfree:form->bool) (p:form) \/
      (?(q:form) (x:num).
           (Not:form->form) (p:form) =
           (?? :num->form->form) (x:num) (q:form) /\
           (prenex:form->bool) (q:form)))) /\
(!(p:form) (q:form).
     (prenex:form->bool) ((p:form) || (q:form)) =
     ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form))) /\
(!(p:form) (q:form).
     (prenex:form->bool) ((p:form) && (q:form)) =
     ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form))) /\
(!(p:form) (q:form).
     (prenex:form->bool) ((p:form) --> (q:form)) =
     ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form) \/
      (?(r:form) (x:num).
           (p:form) --> (q:form) =
           (?? :num->form->form) (x:num) (r:form) /\
           (prenex:form->bool) (r:form)))) /\
(!(p:form) (q:form).
     (prenex:form->bool) ((p:form) <-> (q:form)) =
     ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form))) /\
(!(x:num) (p:form).
     (prenex:form->bool) ((!! :num->form->form) (x:num) (p:form)) =
     (prenex:form->bool) (p:form)) /\
(!(x:num) (p:form).
     (prenex:form->bool) ((?? :num->form->form) (x:num) (p:form)) =
     (prenex:form->bool) (p:form)) [1]
proof
  (qfree:form->bool) (False:form) \/
  (?(x:num) (p:form).
       (False:form) = (!! :num->form->form) (x:num) (p:form) /\
       (prenex:form->bool) (p:form)) \/
  (?(x:num) (p:form).
       (False:form) =
       (!! :num->form->form) (x:num) ((p:form) --> (False:form)) -->
       (False:form) /\
       (prenex:form->bool) (p:form)) [2]
    by REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
  ((qfree:form->bool) (False:form) \/
   (?(x:num) (p:form).
        (False:form) = (!! :num->form->form) (x:num) (p:form) /\
        (prenex:form->bool) (p:form)) \/
   (?(x:num) (p:form).
        (False:form) = (?? :num->form->form) (x:num) (p:form) /\
        (prenex:form->bool) (p:form))) =
  (T:bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),2;
  (prenex:form->bool) (False:form) = (T:bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),3;
  (qfree:form->bool) ((False:form) --> (False:form)) \/
  (?(x:num) (p:form).
       (False:form) --> (False:form) =
       (!! :num->form->form) (x:num) (p:form) /\
       (prenex:form->bool) (p:form)) \/
  (?(x:num) (p:form).
       (False:form) --> (False:form) =
       (!! :num->form->form) (x:num) ((p:form) --> (False:form)) -->
       (False:form) /\
       (prenex:form->bool) (p:form)) [5]
    from REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
  ((qfree:form->bool) (True:form) \/
   (?(x:num) (p:form).
        (True:form) = (!! :num->form->form) (x:num) (p:form) /\
        (prenex:form->bool) (p:form)) \/
   (?(x:num) (p:form).
        (True:form) = (?? :num->form->form) (x:num) (p:form) /\
        (prenex:form->bool) (p:form))) =
  (T:bool) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),5;
  (prenex:form->bool) (True:form) = (T:bool) [7]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),6;
  !(a:num) (l:(term)list).
      (prenex:form->bool)
      ((Atom:num->(term)list->form) (a:num) (l:(term)list)) =
      (T:bool) [8]
  proof
    let a be num;
    let l be (term)list;
    (qfree:form->bool)
    ((Atom:num->(term)list->form) (a:num) (l:(term)list)) \/
    (?(x:num) (p:form).
       (Atom:num->(term)list->form) (a:num) (l:(term)list) =
       (!! :num->form->form) (x:num) (p:form) /\
       (prenex:form->bool) (p:form)) \/
    (?(x:num) (p:form).
       (Atom:num->(term)list->form) (a:num) (l:(term)list) =
       (!! :num->form->form) (x:num) ((p:form) --> (False:form)) -->
       (False:form) /\
       (prenex:form->bool) (p:form)) [9]
      from REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
    ((qfree:form->bool)
     ((Atom:num->(term)list->form) (a:num) (l:(term)list)) \/
     (?(x:num) (p:form).
          (Atom:num->(term)list->form) (a:num) (l:(term)list) =
          (!! :num->form->form) (x:num) (p:form) /\
          (prenex:form->bool) (p:form)) \/
     (?(x:num) (p:form).
          (Atom:num->(term)list->form) (a:num) (l:(term)list) =
          (?? :num->form->form) (x:num) (p:form) /\
          (prenex:form->bool) (p:form))) =
    (T:bool) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),9;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),10;
  !(p:form).
      (prenex:form->bool) ((Not:form->form) (p:form)) =
      ((qfree:form->bool) (p:form) \/
       (?(q:form) (x:num).
            (Not:form->form) (p:form) =
            (?? :num->form->form) (x:num) (q:form) /\
            (prenex:form->bool) (q:form))) [11]
  proof
    let p be form;
    ((qfree:form->bool) (p:form) \/
     (?(x:num) (p':form).
          (p:form) =
          (!! :num->form->form) (x:num) ((p':form) --> (False:form)) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) \/
     (?(q:form) (x:num).
          (p:form) =
          (!! :num->form->form) (x:num) ((q:form) --> (False:form)) /\
          (prenex:form->bool) (q:form))) [12] from MESON_TAC [];
    ((qfree:form->bool) ((p:form) --> (False:form)) \/
     (?(x:num) (p':form).
          (p:form) --> (False:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          (p:form) --> (False:form) =
          (!! :num->form->form) (x:num) ((p':form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) \/
     (?(q:form) (x:num).
          (p:form) --> (False:form) =
          (!! :num->form->form) (x:num) ((q:form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (q:form))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI]),12;
    ((qfree:form->bool) ((Not:form->form) (p:form)) \/
     (?(x:num) (p':form).
          (Not:form->form) (p:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          (Not:form->form) (p:form) =
          (?? :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) \/
     (?(q:form) (x:num).
          (Not:form->form) (p:form) =
          (?? :num->form->form) (x:num) (q:form) /\
          (prenex:form->bool) (q:form))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),13;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),14;
  !(p:form) (q:form).
      (prenex:form->bool) ((p:form) || (q:form)) =
      ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [15]
  proof
    let p q be form;
    ((qfree:form->bool) (((p:form) --> (q:form)) --> (q:form)) \/
     (?(x:num) (p':form).
          ((p:form) --> (q:form)) --> (q:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          ((p:form) --> (q:form)) --> (q:form) =
          (!! :num->form->form) (x:num) ((p':form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [16]
      from REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
    ((qfree:form->bool) ((p:form) || (q:form)) \/
     (?(x:num) (p':form).
          (p:form) || (q:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          (p:form) || (q:form) =
          (?? :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),16;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),17;
  !(p:form) (q:form).
      (prenex:form->bool) ((p:form) && (q:form)) =
      ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [18]
  proof
    let p q be form;
    ((qfree:form->bool)
     (((((p:form) --> (False:form)) --> (q:form) --> (False:form)) -->
       (q:form) -->
       (False:form)) -->
      (False:form)) \/
     (?(x:num) (p':form).
          ((((p:form) --> (False:form)) --> (q:form) --> (False:form)) -->
           (q:form) -->
           (False:form)) -->
          (False:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          ((((p:form) --> (False:form)) --> (q:form) --> (False:form)) -->
           (q:form) -->
           (False:form)) -->
          (False:form) =
          (!! :num->form->form) (x:num) ((p':form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [19]
      from REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
    ((qfree:form->bool) ((p:form) && (q:form)) \/
     (?(x:num) (p':form).
          (p:form) && (q:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          (p:form) && (q:form) =
          (?? :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [20]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),20;
  !(p:form) (q:form).
      (prenex:form->bool) ((p:form) --> (q:form)) =
      ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form) \/
       (?(r:form) (x:num).
            (p:form) --> (q:form) =
            (?? :num->form->form) (x:num) (r:form) /\
            (prenex:form->bool) (r:form))) [21]
  proof
    let p q be form;
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form) \/
     (?(x:num) (p':form).
          (p:form) =
          (!! :num->form->form) (x:num) ((p':form) --> (False:form)) /\
          (q:form) = (False:form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form) \/
     (?(r:form) (x:num).
          (p:form) =
          (!! :num->form->form) (x:num) ((r:form) --> (False:form)) /\
          (q:form) = (False:form) /\
          (prenex:form->bool) (r:form))) [22] from MESON_TAC [];
    ((qfree:form->bool) ((p:form) --> (q:form)) \/
     (?(x:num) (p':form).
          (p:form) --> (q:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          (p:form) --> (q:form) =
          (!! :num->form->form) (x:num) ((p':form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form) \/
     (?(r:form) (x:num).
          (p:form) --> (q:form) =
          (!! :num->form->form) (x:num) ((r:form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (r:form))) [23]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI]),22;
    ((qfree:form->bool) ((p:form) --> (q:form)) \/
     (?(x:num) (p':form).
          (p:form) --> (q:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          (p:form) --> (q:form) =
          (?? :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form) \/
     (?(r:form) (x:num).
          (p:form) --> (q:form) =
          (?? :num->form->form) (x:num) (r:form) /\
          (prenex:form->bool) (r:form))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),24;
  !(p:form) (q:form).
      (prenex:form->bool) ((p:form) <-> (q:form)) =
      ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [25]
  proof
    let p q be form;
    ((qfree:form->bool)
     ((((((p:form) --> (q:form)) --> (False:form)) -->
        ((q:form) --> (p:form)) -->
        (False:form)) -->
       ((q:form) --> (p:form)) -->
       (False:form)) -->
      (False:form)) \/
     (?(x:num) (p':form).
          (((((p:form) --> (q:form)) --> (False:form)) -->
            ((q:form) --> (p:form)) -->
            (False:form)) -->
           ((q:form) --> (p:form)) -->
           (False:form)) -->
          (False:form) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          (((((p:form) --> (q:form)) --> (False:form)) -->
            ((q:form) --> (p:form)) -->
            (False:form)) -->
           ((q:form) --> (p:form)) -->
           (False:form)) -->
          (False:form) =
          (!! :num->form->form) (x:num) ((p':form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [26]
      from REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI];
    ((qfree:form->bool) ((p:form) <-> (q:form)) \/
     (?(x:num) (p':form).
          ((p:form) <-> (q:form)) =
          (!! :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x:num) (p':form).
          ((p:form) <-> (q:form)) =
          (?? :num->form->form) (x:num) (p':form) /\
          (prenex:form->bool) (p':form))) =
    ((qfree:form->bool) (p:form) /\ (qfree:form->bool) (q:form)) [27]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),26;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),27;
  !(x:num) (p:form).
      (prenex:form->bool) ((!! :num->form->form) (x:num) (p:form)) =
      (prenex:form->bool) (p:form) [28]
  proof
    let x be num;
    let p be form;
    (?(x':num) (p':form).
         (p:form) = (p':form) /\
         (x:num) = (x':num) /\
         (prenex:form->bool) (p':form)) =
    (prenex:form->bool) (p:form) [29] from MESON_TAC [];
    ((qfree:form->bool) ((!! :num->form->form) (x:num) (p:form)) \/
     (?(x':num) (p':form).
          (!! :num->form->form) (x:num) (p:form) =
          (!! :num->form->form) (x':num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x':num) (p':form).
          (!! :num->form->form) (x:num) (p:form) =
          (!! :num->form->form) (x':num) ((p':form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (p':form))) =
    (prenex:form->bool) (p:form) [30]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI]),29;
    ((qfree:form->bool) ((!! :num->form->form) (x:num) (p:form)) \/
     (?(x':num) (p':form).
          (!! :num->form->form) (x:num) (p:form) =
          (!! :num->form->form) (x':num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x':num) (p':form).
          (!! :num->form->form) (x:num) (p:form) =
          (?? :num->form->form) (x':num) (p':form) /\
          (prenex:form->bool) (p':form))) =
    (prenex:form->bool) (p:form) [31]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),30;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),31;
  !(x:num) (p:form).
      (prenex:form->bool) ((?? :num->form->form) (x:num) (p:form)) =
      (prenex:form->bool) (p:form) [32]
  proof
    let x be num;
    let p be form;
    (?(x':num) (p':form).
         (p:form) = (p':form) /\
         (x:num) = (x':num) /\
         (prenex:form->bool) (p':form)) =
    (prenex:form->bool) (p:form) [33] from MESON_TAC [];
    ((qfree:form->bool)
     ((!! :num->form->form) (x:num) ((p:form) --> (False:form)) -->
      (False:form)) \/
     (?(x':num) (p':form).
          (!! :num->form->form) (x:num) ((p:form) --> (False:form)) -->
          (False:form) =
          (!! :num->form->form) (x':num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x':num) (p':form).
          (!! :num->form->form) (x:num) ((p:form) --> (False:form)) -->
          (False:form) =
          (!! :num->form->form) (x':num) ((p':form) --> (False:form)) -->
          (False:form) /\
          (prenex:form->bool) (p':form))) =
    (prenex:form->bool) (p:form) [34]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ; QFREE; CONJ_ACI]),33;
    ((qfree:form->bool) ((?? :num->form->form) (x:num) (p:form)) \/
     (?(x':num) (p':form).
          (?? :num->form->form) (x:num) (p:form) =
          (!! :num->form->form) (x':num) (p':form) /\
          (prenex:form->bool) (p':form)) \/
     (?(x':num) (p':form).
          (?? :num->form->form) (x:num) (p:form) =
          (?? :num->form->form) (x':num) (p':form) /\
          (prenex:form->bool) (p':form))) =
    (prenex:form->bool) (p:form) [35]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF]),34;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [prenex_CASES]),35;
qed
  by MIZ3_HOL_BRANCHES [] 10 (REPEAT STRIP_TAC),4,7,8,11,15,18,21,25,28,32;
|miz}));;

let FORMSUBST_STRUCTURE_LEMMA = Miz3_inline.prove
 (`!p i. ((formsubst i p = False) <=> (p = False)) /\
         ((?a l. formsubst i p = Atom a l) <=> (?a l. p = Atom a l)) /\
         ((?q r. formsubst i p = q --> r) <=> (?q r. p = q --> r)) /\
         ((?x q. formsubst i p = !!x q) <=> (?x q. p = !!x q))`,
  ("@binding:Logic/prenex.ml:81:4:FORMSUBST_STRUCTURE_LEMMA:0", {miz|!(p:form) (i:num->term).
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form) =
     (False:form)) =
    (p:form) =
    (False:form) /\
    (?(a:num) (l:(term)list).
         (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
         (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
    (?(a:num) (l:(term)list).
         (p:form) = (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
    (?(q:form) (r:form).
         (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
         (q:form) --> (r:form)) =
    (?(q:form) (r:form). (p:form) = (q:form) --> (r:form)) /\
    (?(x:num) (q:form).
         (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
         (!! :num->form->form) (x:num) (q:form)) =
    (?(x:num) (q:form).
         (p:form) = (!! :num->form->form) (x:num) (q:form)) [1]
proof
  !(i:num->term) (a0:num) (a1:(term)list).
      (?(a:num) (l:(term)list).
           (a0:num) = (a:num) /\
           (MAP:(term->term)->(term)list->(term)list)
           ((termsubst:(num->term)->term->term) (i:num->term))
           (a1:(term)list) =
           (l:(term)list)) =
      (?(a:num) (l:(term)list).
           (a0:num) = (a:num) /\ (a1:(term)list) = (l:(term)list)) [2]
  proof
    let i be num->term;
    let a0 be num;
    let a1 be (term)list;
  qed by MESON_TAC [];
  !(i:num->term) (a0:form) (a1:form).
      (!(i:num->term).
           ((formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
            (False:form)) =
           (a1:form) =
           (False:form) /\
           (?(a:num) (l:(term)list).
                (formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
           (?(a:num) (l:(term)list).
                (a1:form) =
                (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
           (?(q:form) (r:form).
                (formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (q:form) --> (r:form)) =
           (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
           (?(x:num) (q:form).
                (formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (!! :num->form->form) (x:num) (q:form)) =
           (?(x:num) (q:form).
                (a1:form) = (!! :num->form->form) (x:num) (q:form)))
      ==> (!(i:num->term).
               ((formsubst:(num->term)->form->form) (i:num->term)
                (a0:form) =
                (False:form)) =
               (a0:form) =
               (False:form) /\
               (?(a:num) (l:(term)list).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a0:form) =
                    (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
               (?(a:num) (l:(term)list).
                    (a0:form) =
                    (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
               (?(q:form) (r:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a0:form) =
                    (q:form) --> (r:form)) =
               (?(q:form) (r:form). (a0:form) = (q:form) --> (r:form)) /\
               (?(x:num) (q:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a0:form) =
                    (!! :num->form->form) (x:num) (q:form)) =
               (?(x:num) (q:form).
                    (a0:form) = (!! :num->form->form) (x:num) (q:form)))
      ==> (?(q:form) (r:form).
               (formsubst:(num->term)->form->form) (i:num->term)
               (a0:form) =
               (q:form) /\
               (formsubst:(num->term)->form->form) (i:num->term)
               (a1:form) =
               (r:form)) =
          (?(q:form) (r:form).
               (a0:form) = (q:form) /\ (a1:form) = (r:form)) [3]
  proof
    let i be num->term;
    let a0 a1 be form;
    assume !(i:num->term).
               ((formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (False:form)) =
               (a1:form) =
               (False:form) /\
               (?(a:num) (l:(term)list).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a1:form) =
                    (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
               (?(a:num) (l:(term)list).
                    (a1:form) =
                    (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
               (?(q:form) (r:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a1:form) =
                    (q:form) --> (r:form)) =
               (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
               (?(x:num) (q:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a1:form) =
                    (!! :num->form->form) (x:num) (q:form)) =
               (?(x:num) (q:form).
                    (a1:form) = (!! :num->form->form) (x:num) (q:form)) [4];
    assume !(i:num->term).
               ((formsubst:(num->term)->form->form) (i:num->term)
                (a0:form) =
                (False:form)) =
               (a0:form) =
               (False:form) /\
               (?(a:num) (l:(term)list).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a0:form) =
                    (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
               (?(a:num) (l:(term)list).
                    (a0:form) =
                    (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
               (?(q:form) (r:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a0:form) =
                    (q:form) --> (r:form)) =
               (?(q:form) (r:form). (a0:form) = (q:form) --> (r:form)) /\
               (?(x:num) (q:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a0:form) =
                    (!! :num->form->form) (x:num) (q:form)) =
               (?(x:num) (q:form).
                    (a0:form) = (!! :num->form->form) (x:num) (q:form)) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),5,4;
  !(i:num->term) (a0:num) (a1:form).
      (!(i:num->term).
           ((formsubst:(num->term)->form->form) (i:num->term) (a1:form) =
            (False:form)) =
           (a1:form) =
           (False:form) /\
           (?(a:num) (l:(term)list).
                (formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
           (?(a:num) (l:(term)list).
                (a1:form) =
                (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
           (?(q:form) (r:form).
                (formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (q:form) --> (r:form)) =
           (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
           (?(x:num) (q:form).
                (formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (!! :num->form->form) (x:num) (q:form)) =
           (?(x:num) (q:form).
                (a1:form) = (!! :num->form->form) (x:num) (q:form)))
      ==> (?(x:num) (q:form).
               (if ?(y:num).
                       (y:num) IN
                       (FV:form->num->bool)
                       ((!! :num->form->form) (a0:num) (a1:form)) /\
                       (a0:num) IN
                       (FVT:term->num->bool)
                       ((valmod:num#term->(num->term)->num->term)
                        ((a0:num),(V:num->term) (a0:num))
                        (i:num->term)
                       (y:num))
                then (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((a0:num),(V:num->term) (a0:num))
                      (i:num->term))
                     (a1:form)))
                else (a0:num)) =
               (x:num) /\
               (formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((a0:num),
                 (V:num->term)
                 (if ?(y:num).
                         (y:num) IN
                         (FV:form->num->bool)
                         ((!! :num->form->form) (a0:num) (a1:form)) /\
                         (a0:num) IN
                         (FVT:term->num->bool)
                         ((valmod:num#term->(num->term)->num->term)
                          ((a0:num),(V:num->term) (a0:num))
                          (i:num->term)
                         (y:num))
                  then (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                       ((formsubst:(num->term)->form->form)
                        ((valmod:num#term->(num->term)->num->term)
                         ((a0:num),(V:num->term) (a0:num))
                        (i:num->term))
                       (a1:form)))
                  else (a0:num)))
               (i:num->term))
               (a1:form) =
               (q:form)) =
          (?(x:num) (q:form).
               (a0:num) = (x:num) /\ (a1:form) = (q:form)) [6]
  proof
    let i be num->term;
    let a0 be num;
    let a1 be form;
    assume !(i:num->term).
               ((formsubst:(num->term)->form->form) (i:num->term)
                (a1:form) =
                (False:form)) =
               (a1:form) =
               (False:form) /\
               (?(a:num) (l:(term)list).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a1:form) =
                    (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
               (?(a:num) (l:(term)list).
                    (a1:form) =
                    (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
               (?(q:form) (r:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a1:form) =
                    (q:form) --> (r:form)) =
               (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
               (?(x:num) (q:form).
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (a1:form) =
                    (!! :num->form->form) (x:num) (q:form)) =
               (?(x:num) (q:form).
                    (a1:form) = (!! :num->form->form) (x:num) (q:form)) [7];
  qed by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),7;
  (!(a0:num) (a1:(term)list) (i:num->term).
       (?(a:num) (l:(term)list).
            (a0:num) = (a:num) /\
            (MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
            (a1:(term)list) =
            (l:(term)list)) =
       (?(a:num) (l:(term)list).
            (a0:num) = (a:num) /\ (a1:(term)list) = (l:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a0:form) =
             (False:form)) =
            (a0:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a0:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a0:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a0:form) = (!! :num->form->form) (x:num) (q:form))) /\
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a1:form) =
             (False:form)) =
            (a1:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a1:form) = (!! :num->form->form) (x:num) (q:form)))
       ==> (!(i:num->term).
                (?(q:form) (r:form).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a0:form) =
                     (q:form) /\
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a1:form) =
                     (r:form)) =
                (?(q:form) (r:form).
                     (a0:form) = (q:form) /\ (a1:form) = (r:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a1:form) =
             (False:form)) =
            (a1:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a1:form) = (!! :num->form->form) (x:num) (q:form)))
       ==> (!(i:num->term).
                (?(x:num) (q:form).
                     (if ?(y:num).
                             (y:num) IN
                             (FV:form->num->bool)
                             ((!! :num->form->form) (a0:num) (a1:form)) /\
                             (a0:num) IN
                             (FVT:term->num->bool)
                             ((valmod:num#term->(num->term)->num->term)
                              ((a0:num),(V:num->term) (a0:num))
                              (i:num->term)
                             (y:num))
                      then (VARIANT:(num->bool)->num)
                           ((FV:form->num->bool)
                           ((formsubst:(num->term)->form->form)
                            ((valmod:num#term->(num->term)->num->term)
                             ((a0:num),(V:num->term) (a0:num))
                            (i:num->term))
                           (a1:form)))
                      else (a0:num)) =
                     (x:num) /\
                     (formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((a0:num),
                       (V:num->term)
                       (if ?(y:num).
                               (y:num) IN
                               (FV:form->num->bool)
                               ((!! :num->form->form) (a0:num)
                               (a1:form)) /\
                               (a0:num) IN
                               (FVT:term->num->bool)
                               ((valmod:num#term->(num->term)->num->term)
                                ((a0:num),(V:num->term) (a0:num))
                                (i:num->term)
                               (y:num))
                        then (VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                             ((formsubst:(num->term)->form->form)
                              ((valmod:num#term->(num->term)->num->term)
                               ((a0:num),(V:num->term) (a0:num))
                              (i:num->term))
                             (a1:form)))
                        else (a0:num)))
                     (i:num->term))
                     (a1:form) =
                     (q:form)) =
                (?(x:num) (q:form).
                     (a0:num) = (x:num) /\ (a1:form) = (q:form)))) [8]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,3,6;
  (!(a0:num) (a1:(term)list) (i:num->term).
       ((Atom:num->(term)list->form) (a0:num)
        ((MAP:(term->term)->(term)list->(term)list)
         ((termsubst:(num->term)->term->term) (i:num->term))
        (a1:(term)list)) =
        (False:form)) =
       (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
       (False:form) /\
       (?(a:num) (l:(term)list).
            (Atom:num->(term)list->form) (a0:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termsubst:(num->term)->term->term) (i:num->term))
            (a1:(term)list)) =
            (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
       (?(a:num) (l:(term)list).
            (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
            (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
       (?(q:form) (r:form).
            (Atom:num->(term)list->form) (a0:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termsubst:(num->term)->term->term) (i:num->term))
            (a1:(term)list)) =
            (q:form) --> (r:form)) =
       (?(q:form) (r:form).
            (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
            (q:form) --> (r:form)) /\
       (?(x:num) (q:form).
            (Atom:num->(term)list->form) (a0:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termsubst:(num->term)->term->term) (i:num->term))
            (a1:(term)list)) =
            (!! :num->form->form) (x:num) (q:form)) =
       (?(x:num) (q:form).
            (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
            (!! :num->form->form) (x:num) (q:form))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a0:form) =
             (False:form)) =
            (a0:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a0:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a0:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a0:form) = (!! :num->form->form) (x:num) (q:form))) /\
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a1:form) =
             (False:form)) =
            (a1:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a1:form) = (!! :num->form->form) (x:num) (q:form)))
       ==> (!(i:num->term).
                ((formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) -->
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (False:form)) =
                (a0:form) --> (a1:form) =
                (False:form) /\
                (?(a:num) (l:(term)list).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a0:form) -->
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a1:form) =
                     (Atom:num->(term)list->form) (a:num)
                     (l:(term)list)) =
                (?(a:num) (l:(term)list).
                     (a0:form) --> (a1:form) =
                     (Atom:num->(term)list->form) (a:num)
                     (l:(term)list)) /\
                (?(q:form) (r:form).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a0:form) -->
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a1:form) =
                     (q:form) --> (r:form)) =
                (?(q:form) (r:form).
                     (a0:form) --> (a1:form) = (q:form) --> (r:form)) /\
                (?(x:num) (q:form).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a0:form) -->
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (a1:form) =
                     (!! :num->form->form) (x:num) (q:form)) =
                (?(x:num) (q:form).
                     (a0:form) --> (a1:form) =
                     (!! :num->form->form) (x:num) (q:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a1:form) =
             (False:form)) =
            (a1:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a1:form) = (!! :num->form->form) (x:num) (q:form)))
       ==> (!(i:num->term).
                ((!! :num->form->form)
                 (if ?(y:num).
                         (y:num) IN
                         (FV:form->num->bool)
                         ((!! :num->form->form) (a0:num) (a1:form)) /\
                         (a0:num) IN
                         (FVT:term->num->bool)
                         ((valmod:num#term->(num->term)->num->term)
                          ((a0:num),(V:num->term) (a0:num))
                          (i:num->term)
                         (y:num))
                  then (VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                       ((formsubst:(num->term)->form->form)
                        ((valmod:num#term->(num->term)->num->term)
                         ((a0:num),(V:num->term) (a0:num))
                        (i:num->term))
                       (a1:form)))
                  else (a0:num))
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((a0:num),
                    (V:num->term)
                    (if ?(y:num).
                            (y:num) IN
                            (FV:form->num->bool)
                            ((!! :num->form->form) (a0:num) (a1:form)) /\
                            (a0:num) IN
                            (FVT:term->num->bool)
                            ((valmod:num#term->(num->term)->num->term)
                             ((a0:num),(V:num->term) (a0:num))
                             (i:num->term)
                            (y:num))
                     then (VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((a0:num),(V:num->term) (a0:num))
                           (i:num->term))
                          (a1:form)))
                     else (a0:num)))
                  (i:num->term))
                 (a1:form)) =
                 (False:form)) =
                (!! :num->form->form) (a0:num) (a1:form) =
                (False:form) /\
                (?(a:num) (l:(term)list).
                     (!! :num->form->form)
                     (if ?(y:num).
                             (y:num) IN
                             (FV:form->num->bool)
                             ((!! :num->form->form) (a0:num) (a1:form)) /\
                             (a0:num) IN
                             (FVT:term->num->bool)
                             ((valmod:num#term->(num->term)->num->term)
                              ((a0:num),(V:num->term) (a0:num))
                              (i:num->term)
                             (y:num))
                      then (VARIANT:(num->bool)->num)
                           ((FV:form->num->bool)
                           ((formsubst:(num->term)->form->form)
                            ((valmod:num#term->(num->term)->num->term)
                             ((a0:num),(V:num->term) (a0:num))
                            (i:num->term))
                           (a1:form)))
                      else (a0:num))
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((a0:num),
                        (V:num->term)
                        (if ?(y:num).
                                (y:num) IN
                                (FV:form->num->bool)
                                ((!! :num->form->form) (a0:num)
                                (a1:form)) /\
                                (a0:num) IN
                                (FVT:term->num->bool)
                                ((valmod:num#term->(num->term)->num->term)
                                 ((a0:num),(V:num->term) (a0:num))
                                 (i:num->term)
                                (y:num))
                         then (VARIANT:(num->bool)->num)
                              ((FV:form->num->bool)
                              ((formsubst:(num->term)->form->form)
                               ((valmod:num#term->(num->term)->num->term)
                                ((a0:num),(V:num->term) (a0:num))
                               (i:num->term))
                              (a1:form)))
                         else (a0:num)))
                      (i:num->term))
                     (a1:form)) =
                     (Atom:num->(term)list->form) (a:num)
                     (l:(term)list)) =
                (?(a:num) (l:(term)list).
                     (!! :num->form->form) (a0:num) (a1:form) =
                     (Atom:num->(term)list->form) (a:num)
                     (l:(term)list)) /\
                (?(q:form) (r:form).
                     (!! :num->form->form)
                     (if ?(y:num).
                             (y:num) IN
                             (FV:form->num->bool)
                             ((!! :num->form->form) (a0:num) (a1:form)) /\
                             (a0:num) IN
                             (FVT:term->num->bool)
                             ((valmod:num#term->(num->term)->num->term)
                              ((a0:num),(V:num->term) (a0:num))
                              (i:num->term)
                             (y:num))
                      then (VARIANT:(num->bool)->num)
                           ((FV:form->num->bool)
                           ((formsubst:(num->term)->form->form)
                            ((valmod:num#term->(num->term)->num->term)
                             ((a0:num),(V:num->term) (a0:num))
                            (i:num->term))
                           (a1:form)))
                      else (a0:num))
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((a0:num),
                        (V:num->term)
                        (if ?(y:num).
                                (y:num) IN
                                (FV:form->num->bool)
                                ((!! :num->form->form) (a0:num)
                                (a1:form)) /\
                                (a0:num) IN
                                (FVT:term->num->bool)
                                ((valmod:num#term->(num->term)->num->term)
                                 ((a0:num),(V:num->term) (a0:num))
                                 (i:num->term)
                                (y:num))
                         then (VARIANT:(num->bool)->num)
                              ((FV:form->num->bool)
                              ((formsubst:(num->term)->form->form)
                               ((valmod:num#term->(num->term)->num->term)
                                ((a0:num),(V:num->term) (a0:num))
                               (i:num->term))
                              (a1:form)))
                         else (a0:num)))
                      (i:num->term))
                     (a1:form)) =
                     (q:form) --> (r:form)) =
                (?(q:form) (r:form).
                     (!! :num->form->form) (a0:num) (a1:form) =
                     (q:form) --> (r:form)) /\
                (?(x:num) (q:form).
                     (!! :num->form->form)
                     (if ?(y:num).
                             (y:num) IN
                             (FV:form->num->bool)
                             ((!! :num->form->form) (a0:num) (a1:form)) /\
                             (a0:num) IN
                             (FVT:term->num->bool)
                             ((valmod:num#term->(num->term)->num->term)
                              ((a0:num),(V:num->term) (a0:num))
                              (i:num->term)
                             (y:num))
                      then (VARIANT:(num->bool)->num)
                           ((FV:form->num->bool)
                           ((formsubst:(num->term)->form->form)
                            ((valmod:num#term->(num->term)->num->term)
                             ((a0:num),(V:num->term) (a0:num))
                            (i:num->term))
                           (a1:form)))
                      else (a0:num))
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((a0:num),
                        (V:num->term)
                        (if ?(y:num).
                                (y:num) IN
                                (FV:form->num->bool)
                                ((!! :num->form->form) (a0:num)
                                (a1:form)) /\
                                (a0:num) IN
                                (FVT:term->num->bool)
                                ((valmod:num#term->(num->term)->num->term)
                                 ((a0:num),(V:num->term) (a0:num))
                                 (i:num->term)
                                (y:num))
                         then (VARIANT:(num->bool)->num)
                              ((FV:form->num->bool)
                              ((formsubst:(num->term)->form->form)
                               ((valmod:num#term->(num->term)->num->term)
                                ((a0:num),(V:num->term) (a0:num))
                               (i:num->term))
                              (a1:form)))
                         else (a0:num)))
                      (i:num->term))
                     (a1:form)) =
                     (!! :num->form->form) (x:num) (q:form)) =
                (?(x:num) (q:form).
                     (!! :num->form->form) (a0:num) (a1:form) =
                     (!! :num->form->form) (x:num) (q:form)))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),8;
  (!(i:num->term).
       ((formsubst:(num->term)->form->form) (i:num->term) (False:form) =
        (False:form)) =
       (False:form) =
       (False:form) /\
       (?(a:num) (l:(term)list).
            (formsubst:(num->term)->form->form) (i:num->term)
            (False:form) =
            (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
       (?(a:num) (l:(term)list).
            (False:form) =
            (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
       (?(q:form) (r:form).
            (formsubst:(num->term)->form->form) (i:num->term)
            (False:form) =
            (q:form) --> (r:form)) =
       (?(q:form) (r:form). (False:form) = (q:form) --> (r:form)) /\
       (?(x:num) (q:form).
            (formsubst:(num->term)->form->form) (i:num->term)
            (False:form) =
            (!! :num->form->form) (x:num) (q:form)) =
       (?(x:num) (q:form).
            (False:form) = (!! :num->form->form) (x:num) (q:form))) /\
  (!(a0:num) (a1:(term)list) (i:num->term).
       ((formsubst:(num->term)->form->form) (i:num->term)
        ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
        (False:form)) =
       (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
       (False:form) /\
       (?(a:num) (l:(term)list).
            (formsubst:(num->term)->form->form) (i:num->term)
            ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
            (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
       (?(a:num) (l:(term)list).
            (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
            (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
       (?(q:form) (r:form).
            (formsubst:(num->term)->form->form) (i:num->term)
            ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
            (q:form) --> (r:form)) =
       (?(q:form) (r:form).
            (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
            (q:form) --> (r:form)) /\
       (?(x:num) (q:form).
            (formsubst:(num->term)->form->form) (i:num->term)
            ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
            (!! :num->form->form) (x:num) (q:form)) =
       (?(x:num) (q:form).
            (Atom:num->(term)list->form) (a0:num) (a1:(term)list) =
            (!! :num->form->form) (x:num) (q:form))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a0:form) =
             (False:form)) =
            (a0:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a0:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a0:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a0:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a0:form) = (!! :num->form->form) (x:num) (q:form))) /\
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a1:form) =
             (False:form)) =
            (a1:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a1:form) = (!! :num->form->form) (x:num) (q:form)))
       ==> (!(i:num->term).
                ((formsubst:(num->term)->form->form) (i:num->term)
                 ((a0:form) --> (a1:form)) =
                 (False:form)) =
                (a0:form) --> (a1:form) =
                (False:form) /\
                (?(a:num) (l:(term)list).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     ((a0:form) --> (a1:form)) =
                     (Atom:num->(term)list->form) (a:num)
                     (l:(term)list)) =
                (?(a:num) (l:(term)list).
                     (a0:form) --> (a1:form) =
                     (Atom:num->(term)list->form) (a:num)
                     (l:(term)list)) /\
                (?(q:form) (r:form).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     ((a0:form) --> (a1:form)) =
                     (q:form) --> (r:form)) =
                (?(q:form) (r:form).
                     (a0:form) --> (a1:form) = (q:form) --> (r:form)) /\
                (?(x:num) (q:form).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     ((a0:form) --> (a1:form)) =
                     (!! :num->form->form) (x:num) (q:form)) =
                (?(x:num) (q:form).
                     (a0:form) --> (a1:form) =
                     (!! :num->form->form) (x:num) (q:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            ((formsubst:(num->term)->form->form) (i:num->term)
             (a1:form) =
             (False:form)) =
            (a1:form) =
            (False:form) /\
            (?(a:num) (l:(term)list).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
            (?(a:num) (l:(term)list).
                 (a1:form) =
                 (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
            (?(q:form) (r:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (q:form) --> (r:form)) =
            (?(q:form) (r:form). (a1:form) = (q:form) --> (r:form)) /\
            (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (a1:form) =
                 (!! :num->form->form) (x:num) (q:form)) =
            (?(x:num) (q:form).
                 (a1:form) = (!! :num->form->form) (x:num) (q:form)))
       ==> (!(i:num->term).
                ((formsubst:(num->term)->form->form) (i:num->term)
                 ((!! :num->form->form) (a0:num) (a1:form)) =
                 (False:form)) =
                (!! :num->form->form) (a0:num) (a1:form) =
                (False:form) /\
                (?(a:num) (l:(term)list).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     ((!! :num->form->form) (a0:num) (a1:form)) =
                     (Atom:num->(term)list->form) (a:num)
                     (l:(term)list)) =
                (?(a:num) (l:(term)list).
                     (!! :num->form->form) (a0:num) (a1:form) =
                     (Atom:num->(term)list->form) (a:num)
                     (l:(term)list)) /\
                (?(q:form) (r:form).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     ((!! :num->form->form) (a0:num) (a1:form)) =
                     (q:form) --> (r:form)) =
                (?(q:form) (r:form).
                     (!! :num->form->form) (a0:num) (a1:form) =
                     (q:form) --> (r:form)) /\
                (?(x:num) (q:form).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     ((!! :num->form->form) (a0:num) (a1:form)) =
                     (!! :num->form->form) (x:num) (q:form)) =
                (?(x:num) (q:form).
                     (!! :num->form->form) (a0:num) (a1:form) =
                     (!! :num->form->form) (x:num) (q:form)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),10;
|miz}));;

let FORMSUBST_STRUCTURE_NOT = Miz3_inline.prove
 (`!p i. (?q. formsubst i p = Not q) <=> (?q. p = Not q)`,
  ("@binding:Logic/prenex.ml:91:4:FORMSUBST_STRUCTURE_NOT:0", {miz|!(p:form) (i:num->term).
    (?(q:form).
         (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
         (Not:form->form) (q:form)) =
    (?(q:form). (p:form) = (Not:form->form) (q:form)) [1]
proof
  !(i:num->term) (p:form).
      (?(q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
           (q:form) --> (False:form)) =
      (?(q:form). (p:form) = (q:form) --> (False:form)) [2]
  proof
    let i be num->term;
    let p be form;
    !(q:form).
        (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
        (q:form) --> (False:form)
        ==> (?(q:form). (p:form) = (q:form) --> (False:form)) [3]
    proof
      let q be form;
      assume (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
             (q:form) --> (False:form) [4];
      !(q':form) (r:form).
          (formsubst:(num->term)->form->form) (i:num->term)
          ((q':form) --> (r:form)) =
          (q:form) --> (False:form)
          ==> (?(q:form).
                   (q':form) --> (r:form) = (q:form) --> (False:form)) [5]
      proof
        let q' r be form;
        assume (formsubst:(num->term)->form->form) (i:num->term)
               ((q':form) --> (r:form)) =
               (q:form) --> (False:form) [6];
        (formsubst:(num->term)->form->form) (i:num->term) (q':form) =
        (q:form) /\
        (r:form) = (False:form)
        ==> (?(q:form).
                 (q':form) = (q:form) /\ (r:form) = (False:form)) [7]
          from MESON_TAC [];
        (formsubst:(num->term)->form->form) (i:num->term)
        ((q':form) --> (r:form)) =
        (q:form) --> (False:form)
        ==> (?(q:form).
                 (q':form) --> (r:form) = (q:form) --> (False:form)) [8]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; FORMSUBST_STRUCTURE_LEMMA; form_INJ]),7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,8;
      (?(q:form) (r:form). (p:form) = (q:form) --> (r:form))
      ==> (?(q:form). (p:form) = (q:form) --> (False:form)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)),4,5;
      ((formsubst:(num->term)->form->form) (i:num->term) (p:form) =
       (q:form) --> (False:form)
       ==> (?(q:form) (r:form). (p:form) = (q:form) --> (r:form)))
      ==> (?(q:form). (p:form) = (q:form) --> (False:form)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,9;
      (!(q:form) (r:form).
           (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
           (q:form) --> (r:form)
           ==> (?(q:form) (r:form). (p:form) = (q:form) --> (r:form)))
      ==> (?(q:form). (p:form) = (q:form) --> (False:form)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "q:form"; parse_term "False"]))),4,10;
      ((?(q:form) (r:form).
            (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
            (q:form) --> (r:form))
       ==> (?(q:form) (r:form). (p:form) = (q:form) --> (r:form)))
      ==> (?(q:form). (p:form) = (q:form) --> (False:form)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,11;
      (?(q:form) (r:form).
           (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
           (q:form) --> (r:form)) =
      (?(q:form) (r:form). (p:form) = (q:form) --> (r:form))
      ==> (?(q:form). (p:form) = (q:form) --> (False:form)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC fst) EQ_IMP_RULE)),4,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (el 2 (CONJUNCTS (SPEC_ALL FORMSUBST_STRUCTURE_LEMMA)))),4,13;
    (?(q:form).
         (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
         (q:form) --> (False:form))
    ==> (?(q:form). (p:form) = (q:form) --> (False:form)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "q:form"))),3;
    !(q:form).
        (p:form) = (q:form) --> (False:form)
        ==> (?(q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form) =
                 (q:form) --> (False:form)) [15]
    proof
      let q be form;
      assume (p:form) = (q:form) --> (False:form) [16];
      ?(q':form).
          (formsubst:(num->term)->form->form) (i:num->term) (q:form) -->
          (False:form) =
          (q':form) --> (False:form) [17]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [formsubst]),16,17;
    (?(q:form). (p:form) = (q:form) --> (False:form))
    ==> (?(q:form).
             (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
             (q:form) --> (False:form)) [18]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "q:form"))),15;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),14,18;
  !(p:form) (i:num->term).
      (?(q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
           (q:form) --> (False:form)) =
      (?(q:form). (p:form) = (q:form) --> (False:form)) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Not_DEF; FORMSUBST_STRUCTURE_LEMMA]),19;
|miz}));;

let FORMSUBST_STRUCTURE_EXISTS = Miz3_inline.prove
 (`!p i. (?x q. formsubst i p = ??x q) <=> (?x q. p = ??x q)`,
  ("@binding:Logic/prenex.ml:106:4:FORMSUBST_STRUCTURE_EXISTS:0", {miz|!(p:form) (i:num->term).
    (?(x:num) (q:form).
         (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
         (?? :num->form->form) (x:num) (q:form)) =
    (?(x:num) (q:form).
         (p:form) = (?? :num->form->form) (x:num) (q:form)) [1]
proof
  !(i:num->term) (p:form).
      (?(x:num) (q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
           (?? :num->form->form) (x:num) (q:form)) =
      (?(x:num) (q:form).
           (p:form) = (?? :num->form->form) (x:num) (q:form)) [2]
  proof
    let i be num->term;
    let p be form;
    !(x:num) (q:form).
        (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
        (Not:form->form)
        ((!! :num->form->form) (x:num) ((Not:form->form) (q:form)))
        ==> (?(x:num) (q:form).
                 (p:form) =
                 (Not:form->form)
                 ((!! :num->form->form) (x:num)
                 ((Not:form->form) (q:form)))) [3]
    proof
      let x be num;
      let q be form;
      assume (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
             (Not:form->form)
             ((!! :num->form->form) (x:num)
             ((Not:form->form) (q:form))) [4];
      !(r:form).
          (formsubst:(num->term)->form->form) (i:num->term)
          ((Not:form->form) (r:form)) =
          (Not:form->form)
          ((!! :num->form->form) (x:num) ((Not:form->form) (q:form)))
          ==> (?(x:num) (q:form).
                   (Not:form->form) (r:form) =
                   (Not:form->form)
                   ((!! :num->form->form) (x:num)
                   ((Not:form->form) (q:form)))) [5]
      proof
        let r be form;
        assume (formsubst:(num->term)->form->form) (i:num->term)
               ((Not:form->form) (r:form)) =
               (Not:form->form)
               ((!! :num->form->form) (x:num)
               ((Not:form->form) (q:form))) [6];
        (formsubst:(num->term)->form->form) (i:num->term) (r:form) =
        (!! :num->form->form) (x:num) ((Not:form->form) (q:form))
        ==> (?(x:num) (q:form).
                 (r:form) =
                 (!! :num->form->form) (x:num)
                 ((Not:form->form) (q:form))) [7]
        proof
          assume (formsubst:(num->term)->form->form) (i:num->term)
                 (r:form) =
                 (!! :num->form->form) (x:num)
                 ((Not:form->form) (q:form)) [8];
          !(y:num) (s:form).
              (formsubst:(num->term)->form->form) (i:num->term)
              ((!! :num->form->form) (y:num) (s:form)) =
              (!! :num->form->form) (x:num) ((Not:form->form) (q:form))
              ==> (?(x:num) (q:form).
                       (!! :num->form->form) (y:num) (s:form) =
                       (!! :num->form->form) (x:num)
                       ((Not:form->form) (q:form))) [9]
          proof
            let y be num;
            let s be form;
            assume (formsubst:(num->term)->form->form) (i:num->term)
                   ((!! :num->form->form) (y:num) (s:form)) =
                   (!! :num->form->form) (x:num)
                   ((Not:form->form) (q:form)) [10];
            (?(y':num).
                 (y':num) IN
                 (FV:form->num->bool)
                 ((!! :num->form->form) (y:num) (s:form)) /\
                 (y:num) IN
                 (FVT:term->num->bool)
                 ((valmod:num#term->(num->term)->num->term)
                  ((y:num),(V:num->term) (y:num))
                  (i:num->term)
                 (y':num)))
            ==> (VARIANT:(num->bool)->num)
                ((FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((y:num),(V:num->term) (y:num))
                 (i:num->term))
                (s:form))) =
                (x:num) /\
                (formsubst:(num->term)->form->form)
                ((valmod:num#term->(num->term)->num->term)
                 ((y:num),
                  (V:num->term)
                  ((VARIANT:(num->bool)->num)
                  ((FV:form->num->bool)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((y:num),(V:num->term) (y:num))
                   (i:num->term))
                  (s:form)))))
                (i:num->term))
                (s:form) =
                (q:form) --> (False:form)
            ==> (?(x:num) (q:form).
                     (y:num) = (x:num) /\
                     (s:form) = (q:form) --> (False:form)) [11]
            proof
              assume ?(y':num).
                       (y':num) IN
                       (FV:form->num->bool)
                       ((!! :num->form->form) (y:num) (s:form)) /\
                       (y:num) IN
                       (FVT:term->num->bool)
                       ((valmod:num#term->(num->term)->num->term)
                        ((y:num),(V:num->term) (y:num))
                        (i:num->term)
                       (y':num)) [12];
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
              ((formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((y:num),(V:num->term) (y:num))
               (i:num->term))
              (s:form))) =
              (x:num) /\
              (formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((y:num),
                (V:num->term)
                ((VARIANT:(num->bool)->num)
                ((FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((y:num),(V:num->term) (y:num))
                 (i:num->term))
                (s:form)))))
              (i:num->term))
              (s:form) =
              (Not:form->form) (q:form)
              ==> (?(x:num) (q:form).
                       (y:num) = (x:num) /\
                       (s:form) = (Not:form->form) (q:form)) [13]
                by MIZ3_HOL_CONTEXT [""] (MESON_TAC [FORMSUBST_STRUCTURE_NOT]),12;
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
              ((formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((y:num),(V:num->term) (y:num))
               (i:num->term))
              (s:form))) =
              (x:num) /\
              (formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((y:num),
                (V:num->term)
                ((VARIANT:(num->bool)->num)
                ((FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((y:num),(V:num->term) (y:num))
                 (i:num->term))
                (s:form)))))
              (i:num->term))
              (s:form) =
              (q:form) --> (False:form)
              ==> (?(x:num) (q:form).
                       (y:num) = (x:num) /\
                       (s:form) = (q:form) --> (False:form)) [14]
                by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM Not_DEF]),12,13;
            qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),12,14;
            ~(?(y':num).
                  (y':num) IN
                  (FV:form->num->bool)
                  ((!! :num->form->form) (y:num) (s:form)) /\
                  (y:num) IN
                  (FVT:term->num->bool)
                  ((valmod:num#term->(num->term)->num->term)
                   ((y:num),(V:num->term) (y:num))
                   (i:num->term)
                  (y':num)))
            ==> (y:num) = (x:num) /\
                (formsubst:(num->term)->form->form)
                ((valmod:num#term->(num->term)->num->term)
                 ((y:num),(V:num->term) (y:num))
                (i:num->term))
                (s:form) =
                (q:form) --> (False:form)
            ==> (?(x:num) (q:form).
                     (y:num) = (x:num) /\
                     (s:form) = (q:form) --> (False:form)) [15]
            proof
              assume ~(?(y':num).
                     (y':num) IN
                     (FV:form->num->bool)
                     ((!! :num->form->form) (y:num) (s:form)) /\
                     (y:num) IN
                     (FVT:term->num->bool)
                     ((valmod:num#term->(num->term)->num->term)
                     ((y:num),(V:num->term) (y:num))
                     (i:num->term)
                     (y':num))) [16];
              (y:num) = (x:num) /\
              (formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((y:num),(V:num->term) (y:num))
              (i:num->term))
              (s:form) =
              (Not:form->form) (q:form)
              ==> (?(x:num) (q:form).
                       (y:num) = (x:num) /\
                       (s:form) = (Not:form->form) (q:form)) [17]
                by MIZ3_HOL_CONTEXT [""] (MESON_TAC [FORMSUBST_STRUCTURE_NOT]),16;
              (y:num) = (x:num) /\
              (formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((y:num),(V:num->term) (y:num))
              (i:num->term))
              (s:form) =
              (q:form) --> (False:form)
              ==> (?(x:num) (q:form).
                       (y:num) = (x:num) /\
                       (s:form) = (q:form) --> (False:form)) [18]
                by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM Not_DEF]),16,17;
            qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),16,18;
            (if ?(y':num).
                    (y':num) IN
                    (FV:form->num->bool)
                    ((!! :num->form->form) (y:num) (s:form)) /\
                    (y:num) IN
                    (FVT:term->num->bool)
                    ((valmod:num#term->(num->term)->num->term)
                     ((y:num),(V:num->term) (y:num))
                     (i:num->term)
                    (y':num))
             then (VARIANT:(num->bool)->num)
                  ((FV:form->num->bool)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((y:num),(V:num->term) (y:num))
                   (i:num->term))
                  (s:form)))
             else (y:num)) =
            (x:num) /\
            (formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((y:num),
              (V:num->term)
              (if ?(y':num).
                      (y':num) IN
                      (FV:form->num->bool)
                      ((!! :num->form->form) (y:num) (s:form)) /\
                      (y:num) IN
                      (FVT:term->num->bool)
                      ((valmod:num#term->(num->term)->num->term)
                       ((y:num),(V:num->term) (y:num))
                       (i:num->term)
                      (y':num))
               then (VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((y:num),(V:num->term) (y:num))
                     (i:num->term))
                    (s:form)))
               else (y:num)))
            (i:num->term))
            (s:form) =
            (q:form) --> (False:form)
            ==> (?(x:num) (q:form).
                     (y:num) = (x:num) /\
                     (s:form) = (q:form) --> (False:form)) [19]
              by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),11,15;
            (formsubst:(num->term)->form->form) (i:num->term)
            ((!! :num->form->form) (y:num) (s:form)) =
            (!! :num->form->form) (x:num) ((Not:form->form) (q:form))
            ==> (?(x:num) (q:form).
                     (!! :num->form->form) (y:num) (s:form) =
                     (!! :num->form->form) (x:num)
                     ((Not:form->form) (q:form))) [20]
              by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; Not_DEF; form_INJ; LET_DEF; LET_END_DEF]),19;
          qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),10,20;
          (?(x:num) (q:form).
               (r:form) = (!! :num->form->form) (x:num) (q:form))
          ==> (?(x:num) (q:form).
                   (r:form) =
                   (!! :num->form->form) (x:num)
                   ((Not:form->form) (q:form))) [21] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "y:num")
     (X_CHOOSE_THEN (parse_term "s:form") SUBST_ALL_TAC))),8,9;
          ((formsubst:(num->term)->form->form) (i:num->term) (r:form) =
           (!! :num->form->form) (x:num) ((Not:form->form) (q:form))
           ==> (?(x:num) (q:form).
                    (r:form) = (!! :num->form->form) (x:num) (q:form)))
          ==> (?(x:num) (q:form).
                   (r:form) =
                   (!! :num->form->form) (x:num)
                   ((Not:form->form) (q:form))) [22]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),8,21;
          (!(x:num) (q:form).
               (formsubst:(num->term)->form->form) (i:num->term)
               (r:form) =
               (!! :num->form->form) (x:num) (q:form)
               ==> (?(x:num) (q:form).
                        (r:form) =
                        (!! :num->form->form) (x:num) (q:form)))
          ==> (?(x:num) (q:form).
                   (r:form) =
                   (!! :num->form->form) (x:num)
                   ((Not:form->form) (q:form))) [23]
            by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:num"; parse_term "Not q"]))),8,22;
          ((?(x:num) (q:form).
                (formsubst:(num->term)->form->form) (i:num->term)
                (r:form) =
                (!! :num->form->form) (x:num) (q:form))
           ==> (?(x:num) (q:form).
                    (r:form) = (!! :num->form->form) (x:num) (q:form)))
          ==> (?(x:num) (q:form).
                   (r:form) =
                   (!! :num->form->form) (x:num)
                   ((Not:form->form) (q:form))) [24]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),8,23;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (fst
     (EQ_IMP_RULE
        (last
           (CONJUNCTS
              (SPEC_ALL
                 (SPEC (parse_term "r:form") FORMSUBST_STRUCTURE_LEMMA))))))),8,24;
        (formsubst:(num->term)->form->form) (i:num->term) (r:form) =
        (!! :num->form->form) (x:num) ((q:form) --> (False:form))
        ==> (?(x:num) (q:form).
                 (r:form) =
                 (!! :num->form->form) (x:num)
                 ((q:form) --> (False:form))) [25]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM Not_DEF]),7;
        (formsubst:(num->term)->form->form) (i:num->term)
        ((Not:form->form) (r:form)) =
        (Not:form->form)
        ((!! :num->form->form) (x:num) ((Not:form->form) (q:form)))
        ==> (?(x:num) (q:form).
                 (Not:form->form) (r:form) =
                 (Not:form->form)
                 ((!! :num->form->form) (x:num)
                 ((Not:form->form) (q:form)))) [26]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; Not_DEF; form_INJ; LET_DEF; LET_END_DEF]),25;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,26;
      (?(q:form). (p:form) = (Not:form->form) (q:form))
      ==> (?(x:num) (q:form).
               (p:form) =
               (Not:form->form)
               ((!! :num->form->form) (x:num)
               ((Not:form->form) (q:form)))) [27]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:form") SUBST_ALL_TAC)),4,5;
      ((formsubst:(num->term)->form->form) (i:num->term) (p:form) =
       (Not:form->form)
       ((!! :num->form->form) (x:num) ((Not:form->form) (q:form)))
       ==> (?(q:form). (p:form) = (Not:form->form) (q:form)))
      ==> (?(x:num) (q:form).
               (p:form) =
               (Not:form->form)
               ((!! :num->form->form) (x:num)
               ((Not:form->form) (q:form)))) [28]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,27;
      (!(q:form).
           (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
           (Not:form->form) (q:form)
           ==> (?(q:form). (p:form) = (Not:form->form) (q:form)))
      ==> (?(x:num) (q:form).
               (p:form) =
               (Not:form->form)
               ((!! :num->form->form) (x:num)
               ((Not:form->form) (q:form)))) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "!! x (Not q)")))),4,28;
      ((?(q:form).
            (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
            (Not:form->form) (q:form))
       ==> (?(q:form). (p:form) = (Not:form->form) (q:form)))
      ==> (?(x:num) (q:form).
               (p:form) =
               (Not:form->form)
               ((!! :num->form->form) (x:num)
               ((Not:form->form) (q:form)))) [30]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,29;
      ?(x:num) (q:form).
          (p:form) =
          (Not:form->form)
          ((!! :num->form->form) (x:num) ((Not:form->form) (q:form))) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (fst (EQ_IMP_RULE (SPEC_ALL FORMSUBST_STRUCTURE_NOT)))),4,30;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,31;
    (?(x:num) (q:form).
         (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
         (Not:form->form)
         ((!! :num->form->form) (x:num) ((Not:form->form) (q:form))))
    ==> (?(x:num) (q:form).
             (p:form) =
             (Not:form->form)
             ((!! :num->form->form) (x:num)
             ((Not:form->form) (q:form)))) [32]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    !(x:num) (q:form).
        (p:form) =
        (Not:form->form)
        ((!! :num->form->form) (x:num) ((Not:form->form) (q:form)))
        ==> (?(x:num) (q:form).
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form) =
                 (Not:form->form)
                 ((!! :num->form->form) (x:num)
                 ((Not:form->form) (q:form)))) [33]
    proof
      let x be num;
      let q be form;
      assume (p:form) =
             (Not:form->form)
             ((!! :num->form->form) (x:num)
             ((Not:form->form) (q:form))) [34];
      ?(x':num) (q':form).
          (!! :num->form->form)
          (if ?(y:num).
                  (y:num) IN
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num)
                  ((q:form) --> (False:form))) /\
                  (x:num) IN
                  (FVT:term->num->bool)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (x:num))
                   (i:num->term)
                  (y:num))
           then (VARIANT:(num->bool)->num)
                ((FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (x:num))
                 (i:num->term))
                 (q:form) -->
                 (False:form)))
           else (x:num))
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),
             (V:num->term)
             (if ?(y:num).
                     (y:num) IN
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num)
                     ((q:form) --> (False:form))) /\
                     (x:num) IN
                     (FVT:term->num->bool)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (x:num))
                      (i:num->term)
                     (y:num))
              then (VARIANT:(num->bool)->num)
                   ((FV:form->num->bool)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (x:num))
                    (i:num->term))
                    (q:form) -->
                    (False:form)))
              else (x:num)))
           (i:num->term))
           (q:form) -->
           (False:form)) -->
          (False:form) =
          (!! :num->form->form) (x':num) ((q':form) --> (False:form)) -->
          (False:form) [35] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),34;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [Not_DEF; formsubst; LET_DEF; LET_END_DEF]),34,35;
    (?(x:num) (q:form).
         (p:form) =
         (Not:form->form)
         ((!! :num->form->form) (x:num) ((Not:form->form) (q:form))))
    ==> (?(x:num) (q:form).
             (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
             (Not:form->form)
             ((!! :num->form->form) (x:num)
             ((Not:form->form) (q:form)))) [36]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),33;
    (?(x:num) (q:form).
         (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
         (Not:form->form)
         ((!! :num->form->form) (x:num) ((Not:form->form) (q:form)))) =
    (?(x:num) (q:form).
         (p:form) =
         (Not:form->form)
         ((!! :num->form->form) (x:num) ((Not:form->form) (q:form)))) [37]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),32,36;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Exists_DEF]),37;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PRENEX_FORMSUBST_LEMMA = Miz3_inline.prove
 (`!p. prenex p ==> !i q. (p = formsubst i q) ==> prenex q`,
  ("@binding:Logic/prenex.ml:130:4:PRENEX_FORMSUBST_LEMMA:0", {miz|!(p:form).
    (prenex:form->bool) (p:form)
    ==> (!(i:num->term) (q:form).
             (p:form) =
             (formsubst:(num->term)->form->form) (i:num->term) (q:form)
             ==> (prenex:form->bool) (q:form)) [1]
proof
  !(p:form).
      (qfree:form->bool) (p:form)
      ==> (!(i:num->term) (q:form).
               (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (q:form)
               ==> (prenex:form->bool) (q:form)) [2]
    by MESON_TAC [QFREE_FORMSUBST; prenex_RULES];
  !(x:num) (i:num->term) (p:form) (q:form).
      (!! :num->form->form) (x:num) (p:form) =
      (formsubst:(num->term)->form->form) (i:num->term) (q:form)
      ==> (!(i:num->term) (q:form).
               (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (q:form)
               ==> (prenex:form->bool) (q:form))
      ==> (prenex:form->bool) (q:form) [3]
  proof
    let x be num;
    let i be num->term;
    let p q be form;
    assume (!! :num->form->form) (x:num) (p:form) =
           (formsubst:(num->term)->form->form) (i:num->term) (q:form) [4];
    assume !(i:num->term) (q:form).
               (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (q:form)
               ==> (prenex:form->bool) (q:form) [5];
    !(y:num) (r:form).
        (!! :num->form->form) (x:num) (p:form) =
        (formsubst:(num->term)->form->form) (i:num->term)
        ((!! :num->form->form) (y:num) (r:form))
        ==> (prenex:form->bool)
            ((!! :num->form->form) (y:num) (r:form)) [6]
    proof
      let y be num;
      let r be form;
      assume (!! :num->form->form) (x:num) (p:form) =
             (formsubst:(num->term)->form->form) (i:num->term)
             ((!! :num->form->form) (y:num) (r:form)) [7];
      (x:num) =
      (if ?(y':num).
              (y':num) IN
              (FV:form->num->bool)
              ((!! :num->form->form) (y:num) (r:form)) /\
              (y:num) IN
              (FVT:term->num->bool)
              ((valmod:num#term->(num->term)->num->term)
               ((y:num),(V:num->term) (y:num))
               (i:num->term)
              (y':num))
       then (VARIANT:(num->bool)->num)
            ((FV:form->num->bool)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((y:num),(V:num->term) (y:num))
             (i:num->term))
            (r:form)))
       else (y:num)) /\
      (p:form) =
      (formsubst:(num->term)->form->form)
      ((valmod:num#term->(num->term)->num->term)
       ((y:num),
        (V:num->term)
        (if ?(y':num).
                (y':num) IN
                (FV:form->num->bool)
                ((!! :num->form->form) (y:num) (r:form)) /\
                (y:num) IN
                (FVT:term->num->bool)
                ((valmod:num#term->(num->term)->num->term)
                 ((y:num),(V:num->term) (y:num))
                 (i:num->term)
                (y':num))
         then (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
              ((formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((y:num),(V:num->term) (y:num))
               (i:num->term))
              (r:form)))
         else (y:num)))
      (i:num->term))
      (r:form)
      ==> (prenex:form->bool) (r:form) [8]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),5;
      (!! :num->form->form) (x:num) (p:form) =
      (formsubst:(num->term)->form->form) (i:num->term)
      ((!! :num->form->form) (y:num) (r:form))
      ==> (prenex:form->bool) ((!! :num->form->form) (y:num) (r:form)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [formsubst; form_INJ; PRENEX; LET_DEF; LET_END_DEF]),5,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "!! x p = formsubst i (!! y r)")),5,7,9;
    (?(x:num) (q':form).
         (q:form) = (!! :num->form->form) (x:num) (q':form))
    ==> (prenex:form->bool) (q:form) [10] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "y:num")
     (X_CHOOSE_THEN (parse_term "r:form") SUBST_ALL_TAC))),5,4,6;
    ((formsubst:(num->term)->form->form) (i:num->term) (q:form) =
     (!! :num->form->form) (x:num) (p:form)
     ==> (?(x:num) (q':form).
              (q:form) = (!! :num->form->form) (x:num) (q':form)))
    ==> (prenex:form->bool) (q:form) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),5,4,10;
    (!(x:num) (q':form).
         (formsubst:(num->term)->form->form) (i:num->term) (q:form) =
         (!! :num->form->form) (x:num) (q':form)
         ==> (?(x:num) (q':form).
                  (q:form) = (!! :num->form->form) (x:num) (q':form)))
    ==> (prenex:form->bool) (q:form) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:num"; parse_term "p:form"]))),5,4,11;
    ((?(x:num) (q':form).
          (formsubst:(num->term)->form->form) (i:num->term) (q:form) =
          (!! :num->form->form) (x:num) (q':form))
     ==> (?(x:num) (q':form).
              (q:form) = (!! :num->form->form) (x:num) (q':form)))
    ==> (prenex:form->bool) (q:form) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,12;
    ((formsubst:(num->term)->form->form) (i:num->term) (q:form) =
     (False:form)) =
    (q:form) =
    (False:form) /\
    (?(a:num) (l:(term)list).
         (formsubst:(num->term)->form->form) (i:num->term) (q:form) =
         (Atom:num->(term)list->form) (a:num) (l:(term)list)) =
    (?(a:num) (l:(term)list).
         (q:form) = (Atom:num->(term)list->form) (a:num) (l:(term)list)) /\
    (?(q':form) (r:form).
         (formsubst:(num->term)->form->form) (i:num->term) (q:form) =
         (q':form) --> (r:form)) =
    (?(q':form) (r:form). (q:form) = (q':form) --> (r:form)) /\
    (?(x:num) (q':form).
         (formsubst:(num->term)->form->form) (i:num->term) (q:form) =
         (!! :num->form->form) (x:num) (q':form)) =
    (?(x:num) (q':form).
         (q:form) = (!! :num->form->form) (x:num) (q':form))
    ==> (prenex:form->bool) (q:form) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) ((o) ((o) MP_TAC fst) EQ_IMP_RULE) last) CONJUNCTS)),5,4,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "q:form"; parse_term "i:num->term"]
     FORMSUBST_STRUCTURE_LEMMA)),5,4,14;
  !(x:num) (p:form).
      (!(i:num->term) (q:form).
           (p:form) =
           (formsubst:(num->term)->form->form) (i:num->term) (q:form)
           ==> (prenex:form->bool) (q:form))
      ==> (!(i:num->term) (q:form).
               (!! :num->form->form) (x:num) (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (q:form)
               ==> (prenex:form->bool) (q:form)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  !(x:num) (i:num->term) (p:form) (q:form).
      (?? :num->form->form) (x:num) (p:form) =
      (formsubst:(num->term)->form->form) (i:num->term) (q:form)
      ==> (!(i:num->term) (q:form).
               (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (q:form)
               ==> (prenex:form->bool) (q:form))
      ==> (prenex:form->bool) (q:form) [16]
  proof
    let x be num;
    let i be num->term;
    let p q be form;
    assume (?? :num->form->form) (x:num) (p:form) =
           (formsubst:(num->term)->form->form) (i:num->term) (q:form) [17];
    assume !(i:num->term) (q:form).
               (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (q:form)
               ==> (prenex:form->bool) (q:form) [18];
    !(y:num) (r:form).
        (?? :num->form->form) (x:num) (p:form) =
        (formsubst:(num->term)->form->form) (i:num->term)
        ((?? :num->form->form) (y:num) (r:form))
        ==> (prenex:form->bool)
            ((?? :num->form->form) (y:num) (r:form)) [19]
    proof
      let y be num;
      let r be form;
      assume (?? :num->form->form) (x:num) (p:form) =
             (formsubst:(num->term)->form->form) (i:num->term)
             ((?? :num->form->form) (y:num) (r:form)) [20];
      (x:num) =
      (if ?(y':num).
              (y':num) IN
              (FV:form->num->bool)
              ((!! :num->form->form) (y:num)
              ((r:form) --> (False:form))) /\
              (y:num) IN
              (FVT:term->num->bool)
              ((valmod:num#term->(num->term)->num->term)
               ((y:num),(V:num->term) (y:num))
               (i:num->term)
              (y':num))
       then (VARIANT:(num->bool)->num)
            ((FV:form->num->bool)
            ((formsubst:(num->term)->form->form)
             ((valmod:num#term->(num->term)->num->term)
              ((y:num),(V:num->term) (y:num))
             (i:num->term))
             (r:form) -->
             (False:form)))
       else (y:num)) /\
      (p:form) =
      (formsubst:(num->term)->form->form)
      ((valmod:num#term->(num->term)->num->term)
       ((y:num),
        (V:num->term)
        (if ?(y':num).
                (y':num) IN
                (FV:form->num->bool)
                ((!! :num->form->form) (y:num)
                ((r:form) --> (False:form))) /\
                (y:num) IN
                (FVT:term->num->bool)
                ((valmod:num#term->(num->term)->num->term)
                 ((y:num),(V:num->term) (y:num))
                 (i:num->term)
                (y':num))
         then (VARIANT:(num->bool)->num)
              ((FV:form->num->bool)
              ((formsubst:(num->term)->form->form)
               ((valmod:num#term->(num->term)->num->term)
                ((y:num),(V:num->term) (y:num))
               (i:num->term))
               (r:form) -->
               (False:form)))
         else (y:num)))
      (i:num->term))
      (r:form)
      ==> (prenex:form->bool) (r:form) [21]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),18;
      (?? :num->form->form) (x:num) (p:form) =
      (formsubst:(num->term)->form->form) (i:num->term)
      ((?? :num->form->form) (y:num) (r:form))
      ==> (prenex:form->bool) (r:form) [22]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Exists_DEF; Not_DEF; formsubst; form_INJ; LET_DEF; LET_END_DEF]),18,21;
      (?? :num->form->form) (x:num) (p:form) =
      (formsubst:(num->term)->form->form) (i:num->term)
      ((?? :num->form->form) (y:num) (r:form))
      ==> (prenex:form->bool) ((?? :num->form->form) (y:num) (r:form)) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PRENEX]),18,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "?? x p = formsubst i (?? y r)")),18,20,23;
    (?(x:num) (q':form).
         (q:form) = (?? :num->form->form) (x:num) (q':form))
    ==> (prenex:form->bool) (q:form) [24] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "y:num")
     (X_CHOOSE_THEN (parse_term "r:form") SUBST_ALL_TAC))),18,17,19;
    ((formsubst:(num->term)->form->form) (i:num->term) (q:form) =
     (?? :num->form->form) (x:num) (p:form)
     ==> (?(x:num) (q':form).
              (q:form) = (?? :num->form->form) (x:num) (q':form)))
    ==> (prenex:form->bool) (q:form) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),18,17,24;
    (!(x:num) (q':form).
         (formsubst:(num->term)->form->form) (i:num->term) (q:form) =
         (?? :num->form->form) (x:num) (q':form)
         ==> (?(x:num) (q':form).
                  (q:form) = (?? :num->form->form) (x:num) (q':form)))
    ==> (prenex:form->bool) (q:form) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "x:num"; parse_term "p:form"]))),18,17,25;
    ((?(x:num) (q':form).
          (formsubst:(num->term)->form->form) (i:num->term) (q:form) =
          (?? :num->form->form) (x:num) (q':form))
     ==> (?(x:num) (q':form).
              (q:form) = (?? :num->form->form) (x:num) (q':form)))
    ==> (prenex:form->bool) (q:form) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),18,17,26;
    (?(x:num) (q':form).
         (formsubst:(num->term)->form->form) (i:num->term) (q:form) =
         (?? :num->form->form) (x:num) (q':form)) =
    (?(x:num) (q':form).
         (q:form) = (?? :num->form->form) (x:num) (q':form))
    ==> (prenex:form->bool) (q:form) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) ((o) ((o) MP_TAC fst) EQ_IMP_RULE) last) CONJUNCTS)),18,17,27;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL [parse_term "q:form"; parse_term "i:num->term"]
     FORMSUBST_STRUCTURE_EXISTS)),18,17,28;
  !(x:num) (p:form).
      (!(i:num->term) (q:form).
           (p:form) =
           (formsubst:(num->term)->form->form) (i:num->term) (q:form)
           ==> (prenex:form->bool) (q:form))
      ==> (!(i:num->term) (q:form).
               (?? :num->form->form) (x:num) (p:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (q:form)
               ==> (prenex:form->bool) (q:form)) [29]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),16;
  (!(p:form).
       (qfree:form->bool) (p:form)
       ==> (!(i:num->term) (q:form).
                (p:form) =
                (formsubst:(num->term)->form->form) (i:num->term)
                (q:form)
                ==> (prenex:form->bool) (q:form))) /\
  (!(x:num) (p:form).
       (!(i:num->term) (q:form).
            (p:form) =
            (formsubst:(num->term)->form->form) (i:num->term) (q:form)
            ==> (prenex:form->bool) (q:form))
       ==> (!(i:num->term) (q:form).
                (!! :num->form->form) (x:num) (p:form) =
                (formsubst:(num->term)->form->form) (i:num->term)
                (q:form)
                ==> (prenex:form->bool) (q:form))) /\
  (!(x:num) (p:form).
       (!(i:num->term) (q:form).
            (p:form) =
            (formsubst:(num->term)->form->form) (i:num->term) (q:form)
            ==> (prenex:form->bool) (q:form))
       ==> (!(i:num->term) (q:form).
                (?? :num->form->form) (x:num) (p:form) =
                (formsubst:(num->term)->form->form) (i:num->term)
                (q:form)
                ==> (prenex:form->bool) (q:form))) [30]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,15,29;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC prenex_INDUCT),30;
|miz}));;

let PRENEX_FORMSUBST = Miz3_inline.prove
 (`!p i. prenex(formsubst i p) = prenex p`,
  ("@binding:Logic/prenex.ml:156:4:PRENEX_FORMSUBST:0", {miz|!(p:form) (i:num->term).
    (prenex:form->bool)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
    (prenex:form->bool) (p:form) [1]
proof
  !(i:num->term) (p:form).
      (prenex:form->bool)
      ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
      (prenex:form->bool) (p:form) [2]
  proof
    let i be num->term;
    let p be form;
    (prenex:form->bool)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form))
    ==> (prenex:form->bool) (p:form) [3]
      by MESON_TAC [PRENEX_FORMSUBST_LEMMA];
    !(i:num->term) (p:form).
        (qfree:form->bool) (p:form)
        ==> (prenex:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (p:form)) [4]
    proof
      let i be num->term;
      let p be form;
      assume (qfree:form->bool) (p:form) [5];
      (prenex:form->bool)
      ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [QFREE_FORMSUBST; prenex_RULES]),5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF]),5,6;
    !(i:num->term) (x:num) (p:form).
        (!(i:num->term).
             (prenex:form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term)
             (p:form)))
        ==> (prenex:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((!! :num->form->form) (x:num) (p:form))) [7]
    proof
      let i be num->term;
      let x be num;
      let p be form;
      assume !(i:num->term).
                 (prenex:form->bool)
                 ((formsubst:(num->term)->form->form) (i:num->term)
                 (p:form)) [8];
      (prenex:form->bool)
      ((!! :num->form->form)
       (if ?(y:num).
               (y:num) IN
               (FV:form->num->bool)
               ((!! :num->form->form) (x:num) (p:form)) /\
               (x:num) IN
               (FVT:term->num->bool)
               ((valmod:num#term->(num->term)->num->term)
                ((x:num),(V:num->term) (x:num))
                (i:num->term)
               (y:num))
        then (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (x:num))
              (i:num->term))
             (p:form)))
        else (x:num))
      ((formsubst:(num->term)->form->form)
       ((valmod:num#term->(num->term)->num->term)
        ((x:num),
         (V:num->term)
         (if ?(y:num).
                 (y:num) IN
                 (FV:form->num->bool)
                 ((!! :num->form->form) (x:num) (p:form)) /\
                 (x:num) IN
                 (FVT:term->num->bool)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (x:num))
                  (i:num->term)
                 (y:num))
          then (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
               ((formsubst:(num->term)->form->form)
                ((valmod:num#term->(num->term)->num->term)
                 ((x:num),(V:num->term) (x:num))
                (i:num->term))
               (p:form)))
          else (x:num)))
       (i:num->term))
      (p:form))) [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRENEX]),8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF]),8,9;
    !(i:num->term) (x:num) (p:form).
        (!(i:num->term).
             (prenex:form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term)
             (p:form)))
        ==> (prenex:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((?? :num->form->form) (x:num) (p:form))) [10]
    proof
      let i be num->term;
      let x be num;
      let p be form;
      assume !(i:num->term).
                 (prenex:form->bool)
                 ((formsubst:(num->term)->form->form) (i:num->term)
                 (p:form)) [11];
      (prenex:form->bool)
      ((?? :num->form->form)
       (if ?(y:num).
               (y:num) IN
               (FV:form->num->bool)
               ((!! :num->form->form) (x:num)
               ((Not:form->form) (p:form))) /\
               (x:num) IN
               (FVT:term->num->bool)
               ((valmod:num#term->(num->term)->num->term)
                ((x:num),(V:num->term) (x:num))
                (i:num->term)
               (y:num))
        then (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
             ((Not:form->form)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (x:num))
              (i:num->term))
             (p:form))))
        else (x:num))
      ((formsubst:(num->term)->form->form)
       ((valmod:num#term->(num->term)->num->term)
        ((x:num),
         (V:num->term)
         (if ?(y:num).
                 (y:num) IN
                 (FV:form->num->bool)
                 ((!! :num->form->form) (x:num)
                 ((Not:form->form) (p:form))) /\
                 (x:num) IN
                 (FVT:term->num->bool)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (x:num))
                  (i:num->term)
                 (y:num))
          then (VARIANT:(num->bool)->num)
               ((FV:form->num->bool)
               ((Not:form->form)
               ((formsubst:(num->term)->form->form)
                ((valmod:num#term->(num->term)->num->term)
                 ((x:num),(V:num->term) (x:num))
                (i:num->term))
               (p:form))))
          else (x:num)))
       (i:num->term))
      (p:form))) [12]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRENEX]),11;
      (prenex:form->bool)
      ((!! :num->form->form)
       (if ?(y:num).
               (y:num) IN
               (FV:form->num->bool)
               ((!! :num->form->form) (x:num)
               ((p:form) --> (False:form))) /\
               (x:num) IN
               (FVT:term->num->bool)
               ((valmod:num#term->(num->term)->num->term)
                ((x:num),(V:num->term) (x:num))
                (i:num->term)
               (y:num))
        then (VARIANT:(num->bool)->num)
             ((FV:form->num->bool)
             ((formsubst:(num->term)->form->form)
              ((valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (x:num))
              (i:num->term))
              (p:form) -->
              (False:form)))
        else (x:num))
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),
          (V:num->term)
          (if ?(y:num).
                  (y:num) IN
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num)
                  ((p:form) --> (False:form))) /\
                  (x:num) IN
                  (FVT:term->num->bool)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (x:num))
                   (i:num->term)
                  (y:num))
           then (VARIANT:(num->bool)->num)
                ((FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (x:num))
                 (i:num->term))
                 (p:form) -->
                 (False:form)))
           else (x:num)))
        (i:num->term))
        (p:form) -->
        (False:form)) -->
       (False:form)) [13]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM Not_DEF; GSYM Exists_DEF]),11,12;
      (prenex:form->bool)
      ((formsubst:(num->term)->form->form) (i:num->term)
      ((?? :num->form->form) (x:num) (p:form))) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [formsubst; Not_DEF; Exists_DEF; LET_DEF; LET_END_DEF]),11,13;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [formsubst; LET_DEF; LET_END_DEF]),11,14;
    (!(p:form).
         (qfree:form->bool) (p:form)
         ==> (!(i:num->term).
                  (prenex:form->bool)
                  ((formsubst:(num->term)->form->form) (i:num->term)
                  (p:form)))) /\
    (!(x:num) (p:form).
         (!(i:num->term).
              (prenex:form->bool)
              ((formsubst:(num->term)->form->form) (i:num->term)
              (p:form)))
         ==> (!(i:num->term).
                  (prenex:form->bool)
                  ((formsubst:(num->term)->form->form) (i:num->term)
                  ((!! :num->form->form) (x:num) (p:form))))) /\
    (!(x:num) (p:form).
         (!(i:num->term).
              (prenex:form->bool)
              ((formsubst:(num->term)->form->form) (i:num->term)
              (p:form)))
         ==> (!(i:num->term).
                  (prenex:form->bool)
                  ((formsubst:(num->term)->form->form) (i:num->term)
                  ((?? :num->form->form) (x:num) (p:form))))) [15]
      by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),4,7,10;
    !(p:form).
        (prenex:form->bool) (p:form)
        ==> (!(i:num->term).
                 (prenex:form->bool)
                 ((formsubst:(num->term)->form->form) (i:num->term)
                 (p:form))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC prenex_INDUCT),15;
    (prenex:form->bool) (p:form)
    ==> (!(i:num->term).
             (prenex:form->bool)
             ((formsubst:(num->term)->form->form) (i:num->term)
             (p:form))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:form"), (parse_term "p:form"))),16;
    !(i:num->term).
        (prenex:form->bool) (p:form)
        ==> (prenex:form->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (p:form)) [18]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),17;
    (prenex:form->bool) (p:form)
    ==> (prenex:form->bool)
        ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) [19]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "i:num->term"), (parse_term "i:num->term"))),18;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,19;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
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
  ("@binding:Logic/prenex.ml:182:4:SIZE:0", {miz|(size:form->num) (False:form) = 1 /\
(size:form->num) (True:form) = 2 /\
(!(a:num) (l:(term)list).
     (size:form->num)
     ((Atom:num->(term)list->form) (a:num) (l:(term)list)) =
     1) /\
(!(p:form).
     (size:form->num) ((Not:form->form) (p:form)) =
     1 + (size:form->num) (p:form)) /\
(!(p:form) (q:form).
     (size:form->num) ((p:form) || (q:form)) =
     (size:form->num) (p:form) + 2 * (size:form->num) (q:form)) /\
(!(p:form) (q:form).
     (size:form->num) ((p:form) && (q:form)) =
     (size:form->num) (p:form) + 2 * (size:form->num) (q:form) + 4) /\
(!(p:form) (q:form).
     (size:form->num) ((p:form) --> (q:form)) =
     (size:form->num) (p:form) + (size:form->num) (q:form)) /\
(!(p:form) (q:form).
     (size:form->num) ((p:form) <-> (q:form)) =
     3 * (size:form->num) (p:form) + 3 * (size:form->num) (q:form) + 4) /\
(!(x:num) (p:form).
     (size:form->num) ((!! :num->form->form) (x:num) (p:form)) =
     1 + (size:form->num) (p:form)) /\
(!(x:num) (p:form).
     (size:form->num) ((?? :num->form->form) (x:num) (p:form)) =
     3 + (size:form->num) (p:form)) [1]
proof
  1 + 1 = 2 [2] by ARITH_TAC;
  !(p:form).
      (size:form->num) (p:form) + 1 = 1 + (size:form->num) (p:form) [3]
  proof
    let p be form;
  qed from ARITH_TAC;
  !(p:form) (q:form).
      ((size:form->num) (p:form) + (size:form->num) (q:form)) +
      (size:form->num) (q:form) =
      (size:form->num) (p:form) + 2 * (size:form->num) (q:form) [4]
  proof
    let p q be form;
  qed from ARITH_TAC;
  !(p:form) (q:form).
      ((((size:form->num) (p:form) + 1) +
        (size:form->num) (q:form) +
        1) +
       (size:form->num) (q:form) +
       1) +
      1 =
      (size:form->num) (p:form) + 2 * (size:form->num) (q:form) + 4 [5]
  proof
    let p q be form;
  qed from ARITH_TAC;
  !(p:form) (q:form).
      (((((size:form->num) (p:form) + (size:form->num) (q:form)) + 1) +
        ((size:form->num) (q:form) + (size:form->num) (p:form)) +
        1) +
       ((size:form->num) (q:form) + (size:form->num) (p:form)) +
       1) +
      1 =
      3 * (size:form->num) (p:form) + 3 * (size:form->num) (q:form) + 4 [6]
  proof
    let p q be form;
  qed from ARITH_TAC;
  !(p:form).
      (1 + (size:form->num) (p:form) + 1) + 1 =
      3 + (size:form->num) (p:form) [7]
  proof
    let p be form;
  qed from ARITH_TAC;
  1 + 1 = 2 /\
  (!(p:form).
       (size:form->num) (p:form) + 1 = 1 + (size:form->num) (p:form)) /\
  (!(p:form) (q:form).
       ((size:form->num) (p:form) + (size:form->num) (q:form)) +
       (size:form->num) (q:form) =
       (size:form->num) (p:form) + 2 * (size:form->num) (q:form)) /\
  (!(p:form) (q:form).
       ((((size:form->num) (p:form) + 1) +
         (size:form->num) (q:form) +
         1) +
        (size:form->num) (q:form) +
        1) +
       1 =
       (size:form->num) (p:form) + 2 * (size:form->num) (q:form) + 4) /\
  (!(p:form) (q:form).
       (((((size:form->num) (p:form) + (size:form->num) (q:form)) + 1) +
         ((size:form->num) (q:form) + (size:form->num) (p:form)) +
         1) +
        ((size:form->num) (q:form) + (size:form->num) (p:form)) +
        1) +
       1 =
       3 * (size:form->num) (p:form) +
       3 * (size:form->num) (q:form) +
       4) /\
  (!(p:form).
       (1 + (size:form->num) (p:form) + 1) + 1 =
       3 + (size:form->num) (p:form)) [8]
    by MIZ3_HOL_BRANCHES [] 6 (REPEAT STRIP_TAC),2,3,4,5,6,7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [True_DEF; Not_DEF; Or_DEF; And_DEF; Iff_DEF; Exists_DEF; size]),8;
|miz}));;

let SIZE_FORMSUBST = Miz3_inline.prove
 (`!p i. size (formsubst i p) = size p`,
  ("@binding:Logic/prenex.ml:196:4:SIZE_FORMSUBST:0", {miz|!(p:form) (i:num->term).
    (size:form->num)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
    (size:form->num) (p:form) [1]
proof
  !(i:num->term) (a0:form) (a1:form).
      (!(i:num->term).
           (size:form->num)
           ((formsubst:(num->term)->form->form) (i:num->term)
           (a1:form)) =
           (size:form->num) (a1:form))
      ==> (!(i:num->term).
               (size:form->num)
               ((formsubst:(num->term)->form->form) (i:num->term)
               (a0:form)) =
               (size:form->num) (a0:form))
      ==> (size:form->num)
          ((formsubst:(num->term)->form->form) (i:num->term) (a0:form)) +
          (size:form->num)
          ((formsubst:(num->term)->form->form) (i:num->term) (a1:form)) =
          (size:form->num) (a0:form) + (size:form->num) (a1:form) [2]
  proof
    let i be num->term;
    let a0 a1 be form;
    assume !(i:num->term).
               (size:form->num)
               ((formsubst:(num->term)->form->form) (i:num->term)
               (a1:form)) =
               (size:form->num) (a1:form) [3];
    assume !(i:num->term).
               (size:form->num)
               ((formsubst:(num->term)->form->form) (i:num->term)
               (a0:form)) =
               (size:form->num) (a0:form) [4];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  !(a0:num) (i:num->term) (a1:form).
      (!(i:num->term).
           (size:form->num)
           ((formsubst:(num->term)->form->form) (i:num->term)
           (a1:form)) =
           (size:form->num) (a1:form))
      ==> 1 +
          (size:form->num)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((a0:num),
             (V:num->term)
             (if ?(y:num).
                     (y:num) IN
                     (FV:form->num->bool)
                     ((!! :num->form->form) (a0:num) (a1:form)) /\
                     (a0:num) IN
                     (FVT:term->num->bool)
                     ((valmod:num#term->(num->term)->num->term)
                      ((a0:num),(V:num->term) (a0:num))
                      (i:num->term)
                     (y:num))
              then (VARIANT:(num->bool)->num)
                   ((FV:form->num->bool)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((a0:num),(V:num->term) (a0:num))
                    (i:num->term))
                   (a1:form)))
              else (a0:num)))
           (i:num->term))
          (a1:form)) =
          1 + (size:form->num) (a1:form) [5]
  proof
    let a0 be num;
    let i be num->term;
    let a1 be form;
    assume !(i:num->term).
               (size:form->num)
               ((formsubst:(num->term)->form->form) (i:num->term)
               (a1:form)) =
               (size:form->num) (a1:form) [6];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  (!(a0:form) (a1:form).
       (!(i:num->term).
            (size:form->num)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a0:form)) =
            (size:form->num) (a0:form)) /\
       (!(i:num->term).
            (size:form->num)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (size:form->num) (a1:form))
       ==> (!(i:num->term).
                (size:form->num)
                ((formsubst:(num->term)->form->form) (i:num->term)
                (a0:form)) +
                (size:form->num)
                ((formsubst:(num->term)->form->form) (i:num->term)
                (a1:form)) =
                (size:form->num) (a0:form) + (size:form->num) (a1:form))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            (size:form->num)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (size:form->num) (a1:form))
       ==> (!(i:num->term).
                1 +
                (size:form->num)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((a0:num),
                   (V:num->term)
                   (if ?(y:num).
                           (y:num) IN
                           (FV:form->num->bool)
                           ((!! :num->form->form) (a0:num) (a1:form)) /\
                           (a0:num) IN
                           (FVT:term->num->bool)
                           ((valmod:num#term->(num->term)->num->term)
                            ((a0:num),(V:num->term) (a0:num))
                            (i:num->term)
                           (y:num))
                    then (VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((a0:num),(V:num->term) (a0:num))
                          (i:num->term))
                         (a1:form)))
                    else (a0:num)))
                 (i:num->term))
                (a1:form)) =
                1 + (size:form->num) (a1:form))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
  (!(i:num->term).
       (size:form->num)
       ((formsubst:(num->term)->form->form) (i:num->term) (False:form)) =
       (size:form->num) (False:form)) /\
  (!(a0:num) (a1:(term)list) (i:num->term).
       (size:form->num)
       ((formsubst:(num->term)->form->form) (i:num->term)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) =
       (size:form->num)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(i:num->term).
            (size:form->num)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a0:form)) =
            (size:form->num) (a0:form)) /\
       (!(i:num->term).
            (size:form->num)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (size:form->num) (a1:form))
       ==> (!(i:num->term).
                (size:form->num)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((a0:form) --> (a1:form))) =
                (size:form->num) ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(i:num->term).
            (size:form->num)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (a1:form)) =
            (size:form->num) (a1:form))
       ==> (!(i:num->term).
                (size:form->num)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((!! :num->form->form) (a0:num) (a1:form))) =
                (size:form->num)
                ((!! :num->form->form) (a0:num) (a1:form)))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [formsubst; size; LET_END_DEF; LET_DEF]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),8;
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
  ("@binding:Logic/prenex.ml:216:4:PRENEX_DISTINCT:0", {miz|!(x:num) (y:num) (p:form) (q:form).
    ((!! :num->form->form) (x:num) (p:form) =
     (!! :num->form->form) (y:num) (q:form)) =
    ((x:num) = (y:num) /\ (p:form) = (q:form)) /\
    ((?? :num->form->form) (x:num) (p:form) =
     (?? :num->form->form) (y:num) (q:form)) =
    ((x:num) = (y:num) /\ (p:form) = (q:form)) /\
    ~((!! :num->form->form) (x:num) (p:form) =
      (?? :num->form->form) (y:num) (q:form)) [1] by REWRITE_TAC [Exists_DEF; Not_DEF; form_DISTINCT; form_INJ];
|miz}));;

let PPAT = Miz3_inline.prove
 (`!A B C. (!x p. PPAT A B C (!!x p) = A x p :A) /\
           (!x p. PPAT A B C (??x p) = B x p) /\
           !r. ~(?x p. r = !!x p) /\ ~(?x p. r = ??x p)
               ==> (PPAT A B C  r = C r)`,
  ("@binding:Logic/prenex.ml:222:4:PPAT:0", {miz|!(A:num->form->A) (B:num->form->A) (C:form->A).
    (!(x:num) (p:form).
         (PPAT:(num->form->A)->(num->form->A)->(form->A)->form->A)
         (A:num->form->A)
         (B:num->form->A)
         (C:form->A)
         ((!! :num->form->form) (x:num) (p:form)) =
         (A:num->form->A) (x:num) (p:form)) /\
    (!(x:num) (p:form).
         (PPAT:(num->form->A)->(num->form->A)->(form->A)->form->A)
         (A:num->form->A)
         (B:num->form->A)
         (C:form->A)
         ((?? :num->form->form) (x:num) (p:form)) =
         (B:num->form->A) (x:num) (p:form)) /\
    (!(r:form).
         ~(?(x:num) (p:form).
               (r:form) = (!! :num->form->form) (x:num) (p:form)) /\
         ~(?(x:num) (p:form).
               (r:form) = (?? :num->form->form) (x:num) (p:form))
         ==> (PPAT:(num->form->A)->(num->form->A)->(form->A)->form->A)
             (A:num->form->A)
             (B:num->form->A)
             (C:form->A)
             (r:form) =
             (C:form->A) (r:form)) [1]
proof
  let A B be num->form->A;
  let C be form->A;
  !(x:num) (p:form).
      (if ?(x':num) (p':form).
              (!! :num->form->form) (x:num) (p:form) =
              (!! :num->form->form) (x':num) (p':form)
       then (A:num->form->A)
            (@(x':num).
                 ?(p':form).
                     (!! :num->form->form) (x:num) (p:form) =
                     (!! :num->form->form) (x':num) (p':form))
            (@(p':form).
                 (!! :num->form->form) (x:num) (p:form) =
                 (!! :num->form->form)
                 (@(x':num).
                      ?(p':form).
                          (!! :num->form->form) (x:num) (p:form) =
                          (!! :num->form->form) (x':num) (p':form))
                 (p':form))
       else if ?(x':num) (p':form).
                   (!! :num->form->form) (x:num) (p:form) =
                   (?? :num->form->form) (x':num) (p':form)
            then (B:num->form->A)
                 (@(x':num).
                      ?(p':form).
                          (!! :num->form->form) (x:num) (p:form) =
                          (?? :num->form->form) (x':num) (p':form))
                 (@(p':form).
                      (!! :num->form->form) (x:num) (p:form) =
                      (?? :num->form->form)
                      (@(x':num).
                           ?(p':form).
                               (!! :num->form->form) (x:num) (p:form) =
                               (?? :num->form->form) (x':num) (p':form))
                      (p':form))
            else (C:form->A) ((!! :num->form->form) (x:num) (p:form))) =
      (A:num->form->A) (x:num) (p:form) [2]
  proof
    let x be num;
    let p be form;
    (?(x':num) (p':form). (x:num) = (x':num) /\ (p:form) = (p':form))
    ==> (A:num->form->A)
        (@(x':num).
             ?(p':form). (x:num) = (x':num) /\ (p:form) = (p':form))
        (@(p':form).
             (x:num) =
             (@(x':num).
                  ?(p':form).
                      (x:num) = (x':num) /\ (p:form) = (p':form)) /\
             (p:form) = (p':form)) =
        (A:num->form->A) (x:num) (p:form) [3]
    proof
      assume ?(x':num) (p':form).
                 (x:num) = (x':num) /\ (p:form) = (p':form) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [RIGHT_EXISTS_AND_THM;
  EXISTS_REFL;
  GSYM EXISTS_REFL;
  SELECT_REFL;
  CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)]),4;
    (if ?(x':num) (p':form). (x:num) = (x':num) /\ (p:form) = (p':form)
     then (A:num->form->A)
          (@(x':num).
               ?(p':form). (x:num) = (x':num) /\ (p:form) = (p':form))
          (@(p':form).
               (x:num) =
               (@(x':num).
                    ?(p':form).
                        (x:num) = (x':num) /\ (p:form) = (p':form)) /\
               (p:form) = (p':form))
     else (C:form->A) ((!! :num->form->form) (x:num) (p:form))) =
    (A:num->form->A) (x:num) (p:form) [5]
      by MIZ3_HOL_BRANCHES [] 1 (thenl_ COND_CASES_TAC [ALL_TAC; ASM_MESON_TAC []]),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [PRENEX_DISTINCT]),5;
  !(x:num) (p:form).
      (if ?(x':num) (p':form).
              (?? :num->form->form) (x:num) (p:form) =
              (!! :num->form->form) (x':num) (p':form)
       then (A:num->form->A)
            (@(x':num).
                 ?(p':form).
                     (?? :num->form->form) (x:num) (p:form) =
                     (!! :num->form->form) (x':num) (p':form))
            (@(p':form).
                 (?? :num->form->form) (x:num) (p:form) =
                 (!! :num->form->form)
                 (@(x':num).
                      ?(p':form).
                          (?? :num->form->form) (x:num) (p:form) =
                          (!! :num->form->form) (x':num) (p':form))
                 (p':form))
       else if ?(x':num) (p':form).
                   (?? :num->form->form) (x:num) (p:form) =
                   (?? :num->form->form) (x':num) (p':form)
            then (B:num->form->A)
                 (@(x':num).
                      ?(p':form).
                          (?? :num->form->form) (x:num) (p:form) =
                          (?? :num->form->form) (x':num) (p':form))
                 (@(p':form).
                      (?? :num->form->form) (x:num) (p:form) =
                      (?? :num->form->form)
                      (@(x':num).
                           ?(p':form).
                               (?? :num->form->form) (x:num) (p:form) =
                               (?? :num->form->form) (x':num) (p':form))
                      (p':form))
            else (C:form->A) ((?? :num->form->form) (x:num) (p:form))) =
      (B:num->form->A) (x:num) (p:form) [6]
  proof
    let x be num;
    let p be form;
    (?(x':num) (p':form). (x:num) = (x':num) /\ (p:form) = (p':form))
    ==> (B:num->form->A)
        (@(x':num).
             ?(p':form). (x:num) = (x':num) /\ (p:form) = (p':form))
        (@(p':form).
             (x:num) =
             (@(x':num).
                  ?(p':form).
                      (x:num) = (x':num) /\ (p:form) = (p':form)) /\
             (p:form) = (p':form)) =
        (B:num->form->A) (x:num) (p:form) [7]
    proof
      assume ?(x':num) (p':form).
                 (x:num) = (x':num) /\ (p:form) = (p':form) [8];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [RIGHT_EXISTS_AND_THM;
  EXISTS_REFL;
  GSYM EXISTS_REFL;
  SELECT_REFL;
  CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)]),8;
    (if ?(x':num) (p':form). (x:num) = (x':num) /\ (p:form) = (p':form)
     then (B:num->form->A)
          (@(x':num).
               ?(p':form). (x:num) = (x':num) /\ (p:form) = (p':form))
          (@(p':form).
               (x:num) =
               (@(x':num).
                    ?(p':form).
                        (x:num) = (x':num) /\ (p:form) = (p':form)) /\
               (p:form) = (p':form))
     else (C:form->A) ((?? :num->form->form) (x:num) (p:form))) =
    (B:num->form->A) (x:num) (p:form) [9]
      by MIZ3_HOL_BRANCHES [] 1 (thenl_ COND_CASES_TAC [ALL_TAC; ASM_MESON_TAC []]),7;
  qed by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [PRENEX_DISTINCT]),9;
  !(r:form).
      ~(?(x:num) (p:form).
            (r:form) = (?? :num->form->form) (x:num) (p:form))
      ==> ~(?(x:num) (p:form).
                (r:form) = (!! :num->form->form) (x:num) (p:form))
      ==> (if ?(x:num) (p:form).
                  (r:form) = (!! :num->form->form) (x:num) (p:form)
           then (A:num->form->A)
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
                     (p:form))
           else if ?(x:num) (p:form).
                       (r:form) =
                       (?? :num->form->form) (x:num) (p:form)
                then (B:num->form->A)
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
                          (p:form))
                else (C:form->A) (r:form)) =
          (C:form->A) (r:form) [10]
  proof
    let r be form;
    assume ~(?(x:num) (p:form).
                 (r:form) = (?? :num->form->form) (x:num) (p:form)) [11];
    assume ~(?(x:num) (p:form).
                 (r:form) = (!! :num->form->form) (x:num) (p:form)) [12];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [PRENEX_DISTINCT]),12,11;
  (!(x:num) (p:form).
       (if ?(x':num) (p':form).
               (!! :num->form->form) (x:num) (p:form) =
               (!! :num->form->form) (x':num) (p':form)
        then (A:num->form->A)
             (@(x':num).
                  ?(p':form).
                      (!! :num->form->form) (x:num) (p:form) =
                      (!! :num->form->form) (x':num) (p':form))
             (@(p':form).
                  (!! :num->form->form) (x:num) (p:form) =
                  (!! :num->form->form)
                  (@(x':num).
                       ?(p':form).
                           (!! :num->form->form) (x:num) (p:form) =
                           (!! :num->form->form) (x':num) (p':form))
                  (p':form))
        else if ?(x':num) (p':form).
                    (!! :num->form->form) (x:num) (p:form) =
                    (?? :num->form->form) (x':num) (p':form)
             then (B:num->form->A)
                  (@(x':num).
                       ?(p':form).
                           (!! :num->form->form) (x:num) (p:form) =
                           (?? :num->form->form) (x':num) (p':form))
                  (@(p':form).
                       (!! :num->form->form) (x:num) (p:form) =
                       (?? :num->form->form)
                       (@(x':num).
                            ?(p':form).
                                (!! :num->form->form) (x:num) (p:form) =
                                (?? :num->form->form) (x':num)
                                (p':form))
                       (p':form))
             else (C:form->A) ((!! :num->form->form) (x:num) (p:form))) =
       (A:num->form->A) (x:num) (p:form)) /\
  (!(x:num) (p:form).
       (if ?(x':num) (p':form).
               (?? :num->form->form) (x:num) (p:form) =
               (!! :num->form->form) (x':num) (p':form)
        then (A:num->form->A)
             (@(x':num).
                  ?(p':form).
                      (?? :num->form->form) (x:num) (p:form) =
                      (!! :num->form->form) (x':num) (p':form))
             (@(p':form).
                  (?? :num->form->form) (x:num) (p:form) =
                  (!! :num->form->form)
                  (@(x':num).
                       ?(p':form).
                           (?? :num->form->form) (x:num) (p:form) =
                           (!! :num->form->form) (x':num) (p':form))
                  (p':form))
        else if ?(x':num) (p':form).
                    (?? :num->form->form) (x:num) (p:form) =
                    (?? :num->form->form) (x':num) (p':form)
             then (B:num->form->A)
                  (@(x':num).
                       ?(p':form).
                           (?? :num->form->form) (x:num) (p:form) =
                           (?? :num->form->form) (x':num) (p':form))
                  (@(p':form).
                       (?? :num->form->form) (x:num) (p:form) =
                       (?? :num->form->form)
                       (@(x':num).
                            ?(p':form).
                                (?? :num->form->form) (x:num) (p:form) =
                                (?? :num->form->form) (x':num)
                                (p':form))
                       (p':form))
             else (C:form->A) ((?? :num->form->form) (x:num) (p:form))) =
       (B:num->form->A) (x:num) (p:form)) /\
  (!(r:form).
       ~(?(x:num) (p:form).
             (r:form) = (!! :num->form->form) (x:num) (p:form)) /\
       ~(?(x:num) (p:form).
             (r:form) = (?? :num->form->form) (x:num) (p:form))
       ==> (if ?(x:num) (p:form).
                   (r:form) = (!! :num->form->form) (x:num) (p:form)
            then (A:num->form->A)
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
                      (p:form))
            else if ?(x:num) (p:form).
                        (r:form) =
                        (?? :num->form->form) (x:num) (p:form)
                 then (B:num->form->A)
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
                           (p:form))
                 else (C:form->A) (r:form)) =
           (C:form->A) (r:form)) [13]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,6,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PPAT_DEF]),13;
|miz}));;

let SIZE_REC = Miz3_inline.prove
 (`!H. (!f g x. (!z. size z < size x ==> (f z = g z)) ==> (H f x = H g x))
       ==> (?f. !x. f x = H f x)`,
  ("@binding:Logic/prenex.ml:234:4:SIZE_REC:0", {miz|!(H:(form->?191075)->form->?191075).
    (!(f:form->?191075) (g:form->?191075) (x:form).
         (!(z:form).
              (size:form->num) (z:form) < (size:form->num) (x:form)
              ==> (f:form->?191075) (z:form) =
                  (g:form->?191075) (z:form))
         ==> (H:(form->?191075)->form->?191075) (f:form->?191075)
             (x:form) =
             (H:(form->?191075)->form->?191075) (g:form->?191075)
             (x:form))
    ==> (?(f:form->?191075).
             !(x:form).
                 (f:form->?191075) (x:form) =
                 (H:(form->?191075)->form->?191075) (f:form->?191075)
                 (x:form)) [1]
proof
  (WF:(form->form->bool)->bool)
  (\(z:form) (x:form).
       (size:form->num) (z:form) < (size:form->num) (x:form)) [2]
    by REWRITE_TAC [REWRITE_RULE [MEASURE] WF_MEASURE];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WF_REC),2;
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
~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
  {})
==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((p:form) --> (!! :num->form->form) (x:num) (q:form)) =
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((!! :num->form->form)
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
     (q:form))) [1]
proof
  assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) [2];
  !(y:num).
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form))) =
      (y:num)
      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((p:form) --> (!! :num->form->form) (x:num) (q:form)) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((!! :num->form->form) (y:num)
          ((p:form) -->
           (formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
           (q:form))) [3]
  proof
    let y be num;
    assume (VARIANT:(num->bool)->num)
           ((FV:form->num->bool) (p:form) UNION
            (FV:form->num->bool)
            ((!! :num->form->form) (x:num) (q:form))) =
           (y:num) [4];
    ~((VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form))) IN
      (FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [VARIANT_THM; GSYM FV]),2,4;
    ~((y:num) IN
      (FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "y"),2,4,5;
    ~((y:num) IN (FV:form->num->bool) (p:form)) /\
    ~((y:num) IN
      (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM DE_MORGAN_THM; GSYM IN_UNION]),2,4,6;
    ~((y:num) IN
      (FV:form->num->bool) ((!! :num->form->form) (x:num) (q:form)))
    ==> ~((y:num) IN (FV:form->num->bool) (p:form))
    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((p:form) --> (!! :num->form->form) (x:num) (q:form)) =
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((p:form) -->
         (!! :num->form->form) (y:num)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form))) /\
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((p:form) -->
         (!! :num->form->form) (y:num)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form))) =
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((!! :num->form->form) (y:num)
        ((p:form) -->
         (formsubst:(num->term)->form->form)
         ((valmod:num#term->(num->term)->num->term)
          ((x:num),(V:num->term) (y:num))
         (V:num->term))
         (q:form))) [8]
    proof
      assume ~((y:num) IN
               (FV:form->num->bool)
               ((!! :num->form->form) (x:num) (q:form))) [9];
      assume ~((y:num) IN (FV:form->num->bool) (p:form)) [10];
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      (p:form)
      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((!! :num->form->form) (x:num) (q:form)) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((!! :num->form->form) (y:num)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
          (q:form))) [11]
      proof
        assume (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form) [12];
        !(a:A).
            ((a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 ((valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                 (v:num->A))
                 (q:form)) =
            ((a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                  (v:num->A)) o
                  (valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form)) [13]
        proof
          let a be A;
          (a:A) IN
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ((valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
              (v:num->A))
              (q:form) =
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
               (v:num->A)) o
               (valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
               (V:num->term))
              (q:form) [14]
          proof
            assume (a:A) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [15];
            !(z:num).
                (z:num) IN (FV:form->num->bool) (q:form)
                ==> (valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                    (v:num->A)
                    (z:num) =
                    ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                     (v:num->A)) o
                     (valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (z:num) [16]
            proof
              let z be num;
              (z:num) IN (FV:form->num->bool) (q:form)
              ==> (valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                  (v:num->A)
                  (z:num) =
                  ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                   (v:num->A)) o
                   (valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (z:num) [17]
              proof
                assume (z:num) IN (FV:form->num->bool) (q:form) [18];
                (z:num) = (x:num)
                ==> (a:A) =
                    (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (\(y':num).
                         if (y':num) = (y:num)
                         then (a:A)
                         else (v:num->A) (y':num))
                    (if (T:bool)
                     then (V:num->term) (y:num)
                     else (V:num->term) (z:num)) [19]
                proof
                  assume (z:num) = (x:num) [20];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [termval]),2,4,10,9,12,15,18,20;
                ~((z:num) = (x:num))
                ==> (v:num->A) (z:num) =
                    (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (\(y':num).
                         if (y':num) = (y:num)
                         then (a:A)
                         else (v:num->A) (y':num))
                    (if (F:bool)
                     then (V:num->term) (y:num)
                     else (V:num->term) (z:num)) [21]
                proof
                  assume ~((z:num) = (x:num)) [22];
                  (z:num) = (y:num) ==> (v:num->A) (z:num) = (a:A) [23]
                  proof
                    assume (z:num) = (y:num) [24];
                    ~((y:num) IN (FV:form->num->bool) (q:form) /\
                      ~((y:num) = (x:num)))
                    ==> (v:num->A) (y:num) = (a:A) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,4,10,12,15,18,22,24;
                    ~((y:num) IN
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (q:form)))
                    ==> (v:num->A) (z:num) = (a:A) [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; IN_DELETE]),2,4,10,12,15,18,22,24,25;
                    (v:num->A) (z:num) = (a:A) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(y IN FV(!!x q))")),2,4,10,9,12,15,18,22,24,26;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),2,4,10,9,12,15,18,22,24,27;
                  ~((z:num) = (y:num))
                  ==> (v:num->A) (z:num) = (v:num->A) (z:num) [28]
                  proof
                    assume ~((z:num) = (y:num)) [29];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),2,4,10,9,12,15,18,22,29;
                  (v:num->A) (z:num) =
                  (if (z:num) = (y:num)
                   then (a:A)
                   else (v:num->A) (z:num)) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,12,15,18,22,23,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),2,4,10,9,12,15,18,22,30;
                (if (z:num) = (x:num)
                 then (a:A)
                 else (v:num->A) (z:num)) =
                (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (\(y':num).
                     if (y':num) = (y:num)
                     then (a:A)
                     else (v:num->A) (y':num))
                (if (z:num) = (x:num)
                 then (V:num->term) (y:num)
                 else (V:num->term) (z:num)) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,12,15,18,19,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod; o_THM]),2,4,10,9,12,15,18,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,4,10,9,12,15,17;
            !(x':num).
                (x':num) IN (FV:form->num->bool) (q:form)
                ==> (valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                    (v:num->A)
                    (x':num) =
                    ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                     (v:num->A)) o
                     (valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (x':num) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:num")),2,4,10,9,12,15,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),2,4,10,9,12,15,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),2,4,10,9,12,14;
        (\(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 ((valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                 (v:num->A))
                 (q:form)) =
        (\(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                  (v:num->A)) o
                  (valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABS_TAC),2,4,10,9,12,13;
        (!(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 ((valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                 (v:num->A))
                 (q:form)) =
        (!(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                  (v:num->A)) o
                  (valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (q:form)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,4,10,9,12,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS; HOLDS_FORMSUBST]),2,4,10,9,12,34;
      ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((!! :num->form->form) (x:num) (q:form))) =
      ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((!! :num->form->form) (y:num)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form)))) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),2,4,10,9,11;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) --> (!! :num->form->form) (x:num) (q:form)) =
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) -->
       (!! :num->form->form) (y:num)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form))) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [holds]),2,4,10,9,35;
      !(a:A) (v:num->A).
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A)) (v:num->A))
          (p:form) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          (p:form) [37]
      proof
        let a be A;
        let v be num->A;
        !(x':num).
            (x':num) IN (FV:form->num->bool) (p:form)
            ==> (valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                (v:num->A)
                (x':num) =
                (v:num->A) (x':num) [38]
        proof
          let x' be num;
          (x':num) = (y:num)
          ==> (x':num) IN (FV:form->num->bool) (p:form)
          ==> (a:A) = (v:num->A) (x':num) [39]
          proof
            assume (x':num) = (y:num) [40];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,40;
          ~((x':num) = (y:num))
          ==> (x':num) IN (FV:form->num->bool) (p:form)
          ==> (v:num->A) (x':num) = (v:num->A) (x':num) [41]
          proof
            assume ~((x':num) = (y:num)) [42];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,42;
          (x':num) IN (FV:form->num->bool) (p:form)
          ==> (if (x':num) = (y:num)
               then (a:A)
               else (v:num->A) (x':num)) =
              (v:num->A) (x':num) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,39,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),2,4,10,9,43;
        !(x:num).
            (x:num) IN (FV:form->num->bool) (p:form)
            ==> (valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                (v:num->A)
                (x:num) =
                (v:num->A) (x:num) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),2,4,10,9,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),2,4,10,9,44;
      !(v:num->A) (a:A).
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A)) (v:num->A))
          (p:form) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          (p:form) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),2,4,10,9,37;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      (p:form)
      ==> ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form)
           ==> (!(a:A).
                    (a:A) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        ((valmod:num#A->(num->A)->num->A)
                         ((y:num),(a:A))
                        (v:num->A))
                        ((formsubst:(num->term)->form->form)
                         ((valmod:num#term->(num->term)->num->term)
                          ((x:num),(V:num->term) (y:num))
                         (V:num->term))
                        (q:form)))) =
          (!(a:A).
               (a:A) IN
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (p:form)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                   (v:num->A))
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                    (V:num->term))
                   (q:form))) [46]
      proof
        assume (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form) [47];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,47;
      ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
      ==> ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form)
           ==> (!(a:A).
                    (a:A) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        ((valmod:num#A->(num->A)->num->A)
                         ((y:num),(a:A))
                        (v:num->A))
                        ((formsubst:(num->term)->form->form)
                         ((valmod:num#term->(num->term)->num->term)
                          ((x:num),(V:num->term) (y:num))
                         (V:num->term))
                        (q:form)))) =
          (!(a:A).
               (a:A) IN
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (p:form)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                   (v:num->A))
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                    (V:num->term))
                   (q:form))) [48]
      proof
        assume ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (p:form) [49];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,49;
      ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
       ==> (!(a:A).
                (a:A) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                    (v:num->A))
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form)))) =
      (!(a:A).
           (a:A) IN
           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
               (v:num->A))
               ((formsubst:(num->term)->form->form)
                ((valmod:num#term->(num->term)->num->term)
                 ((x:num),(V:num->term) (y:num))
                (V:num->term))
               (q:form))) [50]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "holds M (v:num->A) p")),2,4,10,9,46,48;
      ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
       ==> (!(a:A).
                (a:A) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                    (v:num->A))
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form)))) =
      (!(a:A).
           (a:A) IN
           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
               (v:num->A))
               (p:form)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
               (v:num->A))
               ((formsubst:(num->term)->form->form)
                ((valmod:num#term->(num->term)->num->term)
                 ((x:num),(V:num->term) (y:num))
                (V:num->term))
               (q:form))) [51] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!v a:A. holds M (valmod (y,a) v) p = holds M v p")
  (fun th -> REWRITE_TAC [th])),2,4,10,9,45,50;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) -->
       (!! :num->form->form) (y:num)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form))) =
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((!! :num->form->form) (y:num)
      ((p:form) -->
       (formsubst:(num->term)->form->form)
       ((valmod:num#term->(num->term)->num->term)
        ((x:num),(V:num->term) (y:num))
       (V:num->term))
       (q:form))) [52]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),2,4,10,9,51;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) --> (!! :num->form->form) (x:num) (q:form)) =
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) -->
       (!! :num->form->form) (y:num)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form))) /\
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) -->
       (!! :num->form->form) (y:num)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form))) =
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((!! :num->form->form) (y:num)
      ((p:form) -->
       (formsubst:(num->term)->form->form)
       ((valmod:num#term->(num->term)->num->term)
        ((x:num),(V:num->term) (y:num))
       (V:num->term))
       (q:form))) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,4,10,9,36,52;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),2,4,10,9,53;
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((p:form) --> (!! :num->form->form) (x:num) (q:form)) =
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((p:form) -->
     (!! :num->form->form) (y:num)
     ((formsubst:(num->term)->form->form)
      ((valmod:num#term->(num->term)->num->term)
       ((x:num),(V:num->term) (y:num))
      (V:num->term))
     (q:form))) /\
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((p:form) -->
     (!! :num->form->form) (y:num)
     ((formsubst:(num->term)->form->form)
      ((valmod:num#term->(num->term)->num->term)
       ((x:num),(V:num->term) (y:num))
      (V:num->term))
     (q:form))) =
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((!! :num->form->form) (y:num)
    ((p:form) -->
     (formsubst:(num->term)->form->form)
     ((valmod:num#term->(num->term)->num->term)
      ((x:num),(V:num->term) (y:num))
     (V:num->term))
     (q:form))) [54] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(y IN FV(p)) /\\ ~(y IN FV(!!x q))")
  STRIP_ASSUME_TAC),2,4,7,8;
    ?(y':bool).
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((p:form) --> (!! :num->form->form) (x:num) (q:form)) =
        (y':bool) /\
        (y':bool) =
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((!! :num->form->form) (y:num)
        ((p:form) -->
         (formsubst:(num->term)->form->form)
         ((valmod:num#term->(num->term)->num->term)
          ((x:num),(V:num->term) (y:num))
         (V:num->term))
         (q:form))) [55]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "holds M (v:num->A)\n                    (p --> !!y (formsubst (valmod (x,V y) V) q))")),2,4,54;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),2,4,55;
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
~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
  {})
==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((p:form) --> (?? :num->form->form) (x:num) (q:form)) =
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((?? :num->form->form)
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
     (q:form))) [1]
proof
  assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) [2];
  !(y:num).
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) ((?? :num->form->form) (x:num) (q:form))) =
      (y:num)
      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((p:form) --> (?? :num->form->form) (x:num) (q:form)) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((?? :num->form->form) (y:num)
          ((p:form) -->
           (formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
           (q:form))) [3]
  proof
    let y be num;
    assume (VARIANT:(num->bool)->num)
           ((FV:form->num->bool) (p:form) UNION
            (FV:form->num->bool)
            ((?? :num->form->form) (x:num) (q:form))) =
           (y:num) [4];
    ~((VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) ((?? :num->form->form) (x:num) (q:form))) IN
      (FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool) ((?? :num->form->form) (x:num) (q:form))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [VARIANT_THM; GSYM FV]),2,4;
    ~((y:num) IN
      (FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool) ((?? :num->form->form) (x:num) (q:form))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "y"),2,4,5;
    ~((y:num) IN (FV:form->num->bool) (p:form)) /\
    ~((y:num) IN
      (FV:form->num->bool) ((?? :num->form->form) (x:num) (q:form))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM DE_MORGAN_THM; GSYM IN_UNION]),2,4,6;
    ~((y:num) IN
      (FV:form->num->bool) ((?? :num->form->form) (x:num) (q:form)))
    ==> ~((y:num) IN (FV:form->num->bool) (p:form))
    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((p:form) --> (?? :num->form->form) (x:num) (q:form)) =
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((p:form) -->
         (?? :num->form->form) (y:num)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form))) /\
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((p:form) -->
         (?? :num->form->form) (y:num)
         ((formsubst:(num->term)->form->form)
          ((valmod:num#term->(num->term)->num->term)
           ((x:num),(V:num->term) (y:num))
          (V:num->term))
         (q:form))) =
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((?? :num->form->form) (y:num)
        ((p:form) -->
         (formsubst:(num->term)->form->form)
         ((valmod:num#term->(num->term)->num->term)
          ((x:num),(V:num->term) (y:num))
         (V:num->term))
         (q:form))) [8]
    proof
      assume ~((y:num) IN
               (FV:form->num->bool)
               ((?? :num->form->form) (x:num) (q:form))) [9];
      assume ~((y:num) IN (FV:form->num->bool) (p:form)) [10];
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      (p:form)
      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((?? :num->form->form) (x:num) (q:form)) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((?? :num->form->form) (y:num)
          ((formsubst:(num->term)->form->form)
           ((valmod:num#term->(num->term)->num->term)
            ((x:num),(V:num->term) (y:num))
           (V:num->term))
          (q:form))) [11]
      proof
        assume (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form) [12];
        !(a:A).
            ((a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ((valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
             (v:num->A))
             (q:form)) =
            ((a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
              (v:num->A)) o
              (valmod:num#term->(num->term)->num->term)
              ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (q:form)) [13]
        proof
          let a be A;
          (a:A) IN
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ((valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
              (v:num->A))
              (q:form) =
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
               (v:num->A)) o
               (valmod:num#term->(num->term)->num->term)
               ((x:num),(V:num->term) (y:num))
               (V:num->term))
              (q:form) [14]
          proof
            assume (a:A) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [15];
            !(z:num).
                (z:num) IN (FV:form->num->bool) (q:form)
                ==> (valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                    (v:num->A)
                    (z:num) =
                    ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                     (v:num->A)) o
                     (valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (z:num) [16]
            proof
              let z be num;
              (z:num) IN (FV:form->num->bool) (q:form)
              ==> (valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                  (v:num->A)
                  (z:num) =
                  ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                   (v:num->A)) o
                   (valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (z:num) [17]
              proof
                assume (z:num) IN (FV:form->num->bool) (q:form) [18];
                (z:num) = (x:num)
                ==> (a:A) =
                    (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (\(y':num).
                         if (y':num) = (y:num)
                         then (a:A)
                         else (v:num->A) (y':num))
                    (if (T:bool)
                     then (V:num->term) (y:num)
                     else (V:num->term) (z:num)) [19]
                proof
                  assume (z:num) = (x:num) [20];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [termval]),2,4,10,9,12,15,18,20;
                ~((z:num) = (x:num))
                ==> (v:num->A) (z:num) =
                    (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (\(y':num).
                         if (y':num) = (y:num)
                         then (a:A)
                         else (v:num->A) (y':num))
                    (if (F:bool)
                     then (V:num->term) (y:num)
                     else (V:num->term) (z:num)) [21]
                proof
                  assume ~((z:num) = (x:num)) [22];
                  (z:num) = (y:num) ==> (v:num->A) (z:num) = (a:A) [23]
                  proof
                    assume (z:num) = (y:num) [24];
                    ~((y:num) IN (FV:form->num->bool) (q:form) /\
                      ~((y:num) = (x:num)))
                    ==> (v:num->A) (y:num) = (a:A) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,4,10,12,15,18,22,24;
                    ~((y:num) IN
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (q:form)))
                    ==> (v:num->A) (z:num) = (a:A) [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; Not_DEF; Exists_DEF; UNION_EMPTY; IN_DELETE]),2,4,10,12,15,18,22,24,25;
                    (v:num->A) (z:num) = (a:A) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(y IN FV(??x q))")),2,4,10,9,12,15,18,22,24,26;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),2,4,10,9,12,15,18,22,24,27;
                  ~((z:num) = (y:num))
                  ==> (v:num->A) (z:num) = (v:num->A) (z:num) [28]
                  proof
                    assume ~((z:num) = (y:num)) [29];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),2,4,10,9,12,15,18,22,29;
                  (v:num->A) (z:num) =
                  (if (z:num) = (y:num)
                   then (a:A)
                   else (v:num->A) (z:num)) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,12,15,18,22,23,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),2,4,10,9,12,15,18,22,30;
                (if (z:num) = (x:num)
                 then (a:A)
                 else (v:num->A) (z:num)) =
                (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (\(y':num).
                     if (y':num) = (y:num)
                     then (a:A)
                     else (v:num->A) (y':num))
                (if (z:num) = (x:num)
                 then (V:num->term) (y:num)
                 else (V:num->term) (z:num)) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,12,15,18,19,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod; o_THM]),2,4,10,9,12,15,18,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,4,10,9,12,15,17;
            !(x':num).
                (x':num) IN (FV:form->num->bool) (q:form)
                ==> (valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
                    (v:num->A)
                    (x':num) =
                    ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                     (v:num->A)) o
                     (valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (x':num) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:num")),2,4,10,9,12,15,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),2,4,10,9,12,15,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a /\\ b) <=> (a /\\ c))"))),2,4,10,9,12,14;
        (\(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ((valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
             (v:num->A))
             (q:form)) =
        (\(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
              (v:num->A)) o
              (valmod:num#term->(num->term)->num->term)
              ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (q:form)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABS_TAC),2,4,10,9,12,13;
        (?(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ((valmod:num#A->(num->A)->num->A) ((x:num),(a:A))
             (v:num->A))
             (q:form)) =
        (?(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
              (v:num->A)) o
              (valmod:num#term->(num->term)->num->term)
              ((x:num),(V:num->term) (y:num))
              (V:num->term))
             (q:form)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,4,10,9,12,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS; HOLDS_FORMSUBST]),2,4,10,9,12,34;
      ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((?? :num->form->form) (x:num) (q:form))) =
      ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((?? :num->form->form) (y:num)
           ((formsubst:(num->term)->form->form)
            ((valmod:num#term->(num->term)->num->term)
             ((x:num),(V:num->term) (y:num))
            (V:num->term))
           (q:form)))) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),2,4,10,9,11;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) --> (?? :num->form->form) (x:num) (q:form)) =
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) -->
       (?? :num->form->form) (y:num)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form))) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [holds]),2,4,10,9,35;
      !(a:A) (v:num->A).
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A)) (v:num->A))
          (p:form) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          (p:form) [37]
      proof
        let a be A;
        let v be num->A;
        !(x':num).
            (x':num) IN (FV:form->num->bool) (p:form)
            ==> (valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                (v:num->A)
                (x':num) =
                (v:num->A) (x':num) [38]
        proof
          let x' be num;
          (x':num) = (y:num)
          ==> (x':num) IN (FV:form->num->bool) (p:form)
          ==> (a:A) = (v:num->A) (x':num) [39]
          proof
            assume (x':num) = (y:num) [40];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,40;
          ~((x':num) = (y:num))
          ==> (x':num) IN (FV:form->num->bool) (p:form)
          ==> (v:num->A) (x':num) = (v:num->A) (x':num) [41]
          proof
            assume ~((x':num) = (y:num)) [42];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,42;
          (x':num) IN (FV:form->num->bool) (p:form)
          ==> (if (x':num) = (y:num)
               then (a:A)
               else (v:num->A) (x':num)) =
              (v:num->A) (x':num) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),2,4,10,9,39,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),2,4,10,9,43;
        !(x:num).
            (x:num) IN (FV:form->num->bool) (p:form)
            ==> (valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                (v:num->A)
                (x:num) =
                (v:num->A) (x:num) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),2,4,10,9,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),2,4,10,9,44;
      !(v:num->A) (a:A).
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A)) (v:num->A))
          (p:form) =
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          (p:form) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),2,4,10,9,37;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      (p:form)
      ==> ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form)
           ==> (?(a:A).
                    (a:A) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                    (v:num->A))
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form)))) =
          (?(a:A).
               (a:A) IN
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (p:form)
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                    (v:num->A))
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form)))) [46]
      proof
        assume (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form) [47];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,10,9,47;
      ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
      ==> ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form)
           ==> (?(a:A).
                    (a:A) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                    (v:num->A))
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form)))) =
          (?(a:A).
               (a:A) IN
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (p:form)
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                    (v:num->A))
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),(V:num->term) (y:num))
                     (V:num->term))
                    (q:form)))) [48]
      proof
        assume ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (p:form) [49];
        ?(a:A).
            (a:A) IN
            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [50]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),2,4,10,9,49;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,4,10,9,49,50;
      ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
       ==> (?(a:A).
                (a:A) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                (v:num->A))
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form)))) =
      (?(a:A).
           (a:A) IN
           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
           ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                (v:num->A))
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form)))) [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "holds M (v:num->A) p")),2,4,10,9,46,48;
      ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A)
       (p:form)
       ==> (?(a:A).
                (a:A) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                (v:num->A))
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form)))) =
      (?(a:A).
           (a:A) IN
           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
           ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
            (v:num->A))
            (p:form)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ((valmod:num#A->(num->A)->num->A) ((y:num),(a:A))
                (v:num->A))
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),(V:num->term) (y:num))
                 (V:num->term))
                (q:form)))) [52] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!v a:A. holds M (valmod (y,a) v) p = holds M v p")
  (fun th -> REWRITE_TAC [th])),2,4,10,9,45,51;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) -->
       (?? :num->form->form) (y:num)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form))) =
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((?? :num->form->form) (y:num)
      ((p:form) -->
       (formsubst:(num->term)->form->form)
       ((valmod:num#term->(num->term)->num->term)
        ((x:num),(V:num->term) (y:num))
       (V:num->term))
       (q:form))) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),2,4,10,9,52;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) --> (?? :num->form->form) (x:num) (q:form)) =
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) -->
       (?? :num->form->form) (y:num)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form))) /\
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((p:form) -->
       (?? :num->form->form) (y:num)
       ((formsubst:(num->term)->form->form)
        ((valmod:num#term->(num->term)->num->term)
         ((x:num),(V:num->term) (y:num))
        (V:num->term))
       (q:form))) =
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((?? :num->form->form) (y:num)
      ((p:form) -->
       (formsubst:(num->term)->form->form)
       ((valmod:num#term->(num->term)->num->term)
        ((x:num),(V:num->term) (y:num))
       (V:num->term))
       (q:form))) [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,4,10,9,36,53;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),2,4,10,9,54;
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((p:form) --> (?? :num->form->form) (x:num) (q:form)) =
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((p:form) -->
     (?? :num->form->form) (y:num)
     ((formsubst:(num->term)->form->form)
      ((valmod:num#term->(num->term)->num->term)
       ((x:num),(V:num->term) (y:num))
      (V:num->term))
     (q:form))) /\
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((p:form) -->
     (?? :num->form->form) (y:num)
     ((formsubst:(num->term)->form->form)
      ((valmod:num#term->(num->term)->num->term)
       ((x:num),(V:num->term) (y:num))
      (V:num->term))
     (q:form))) =
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((?? :num->form->form) (y:num)
    ((p:form) -->
     (formsubst:(num->term)->form->form)
     ((valmod:num#term->(num->term)->num->term)
      ((x:num),(V:num->term) (y:num))
     (V:num->term))
     (q:form))) [55] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "~(y IN FV(p)) /\\ ~(y IN FV(??x q))")
  STRIP_ASSUME_TAC),2,4,7,8;
    ?(y':bool).
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((p:form) --> (?? :num->form->form) (x:num) (q:form)) =
        (y':bool) /\
        (y':bool) =
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ((?? :num->form->form) (y:num)
        ((p:form) -->
         (formsubst:(num->term)->form->form)
         ((valmod:num#term->(num->term)->num->term)
          ((x:num),(V:num->term) (y:num))
         (V:num->term))
         (q:form))) [56]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "holds M (v:num->A)\n                    (p --> ??y (formsubst (valmod (x,V y) V) q))")),2,4,55;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),2,4,56;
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
~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
  {})
==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((!! :num->form->form) (x:num) (p:form) --> (q:form)) =
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((?? :num->form->form)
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
     (q:form))) [1]
proof
  assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) [2];
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((!! :num->form->form)
   ((VARIANT:(num->bool)->num)
   ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
    (FV:form->num->bool) (q:form)))
   ((((q:form) --> (False:form)) -->
     (formsubst:(num->term)->form->form)
     ((valmod:num#term->(num->term)->num->term)
      ((x:num),
       (V:num->term)
       ((VARIANT:(num->bool)->num)
       ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
        (FV:form->num->bool) (q:form))))
     (V:num->term))
     ((p:form) --> (False:form))) -->
    (False:form)) -->
   (False:form)) =
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((!! :num->form->form)
   ((VARIANT:(num->bool)->num)
   ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
    (FV:form->num->bool) (q:form)))
   (((formsubst:(num->term)->form->form)
     ((valmod:num#term->(num->term)->num->term)
      ((x:num),
       (V:num->term)
       ((VARIANT:(num->bool)->num)
       ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
        (FV:form->num->bool) (q:form))))
     (V:num->term))
     (p:form) -->
     (q:form)) -->
    (False:form)) -->
   (False:form)) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [holds; formsubst; TAUT (parse_term "(~a ==> ~b) <=> (b ==> a)")]),2;
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((?? :num->form->form)
   ((VARIANT:(num->bool)->num)
   ((FV:form->num->bool) ((Not:form->form) (q:form)) UNION
    (FV:form->num->bool)
    ((?? :num->form->form) (x:num) ((Not:form->form) (p:form)))))
  ((Not:form->form) (q:form) -->
   (formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) ((Not:form->form) (q:form)) UNION
      (FV:form->num->bool)
      ((?? :num->form->form) (x:num) ((Not:form->form) (p:form))))))
   (V:num->term))
   ((Not:form->form) (p:form)))) =
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((?? :num->form->form)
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
   (q:form))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Exists_DEF; Not_DEF; FV; UNION_EMPTY; UNION_COMM]),2,3;
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((Not:form->form) (q:form) -->
   (?? :num->form->form) (x:num) ((Not:form->form) (p:form))) =
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((?? :num->form->form)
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
   (q:form))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP PRENEX_RIGHT_EXISTS th])),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PRENEX_DUALITY_LEMMAS]),2,5;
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
~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
  {})
==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((?? :num->form->form) (x:num) (p:form) --> (q:form)) =
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((!! :num->form->form)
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
     (q:form))) [1]
proof
  assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) [2];
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((!! :num->form->form)
   ((VARIANT:(num->bool)->num)
   ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
    (FV:form->num->bool) (q:form)))
  (((q:form) --> (False:form)) -->
   (formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
      (FV:form->num->bool) (q:form))))
   (V:num->term))
   ((p:form) --> (False:form)))) =
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((!! :num->form->form)
   ((VARIANT:(num->bool)->num)
   ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
    (FV:form->num->bool) (q:form)))
  ((formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
      (FV:form->num->bool) (q:form))))
   (V:num->term))
   (p:form) -->
   (q:form))) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [holds; formsubst; TAUT (parse_term "(~a ==> ~b) <=> (b ==> a)")]),2;
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((!! :num->form->form)
   ((VARIANT:(num->bool)->num)
   ((FV:form->num->bool) ((Not:form->form) (q:form)) UNION
    (FV:form->num->bool)
    ((!! :num->form->form) (x:num) ((Not:form->form) (p:form)))))
  ((Not:form->form) (q:form) -->
   (formsubst:(num->term)->form->form)
   ((valmod:num#term->(num->term)->num->term)
    ((x:num),
     (V:num->term)
     ((VARIANT:(num->bool)->num)
     ((FV:form->num->bool) ((Not:form->form) (q:form)) UNION
      (FV:form->num->bool)
      ((!! :num->form->form) (x:num) ((Not:form->form) (p:form))))))
   (V:num->term))
   ((Not:form->form) (p:form)))) =
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((!! :num->form->form)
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
   (q:form))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Exists_DEF; Not_DEF; FV; UNION_EMPTY; UNION_COMM]),2,3;
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((Not:form->form) (q:form) -->
   (!! :num->form->form) (x:num) ((Not:form->form) (p:form))) =
  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
  (v:num->A)
  ((!! :num->form->form)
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
   (q:form))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP PRENEX_RIGHT_FORALL th])),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PRENEX_DUALITY_LEMMAS]),2,5;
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
(FV:form->num->bool)
((p:form) --> (!! :num->form->form) (x:num) (q:form)) =
(FV:form->num->bool)
((!! :num->form->form)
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
 (q:form))) [1]
proof
  ~((VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) UNION
     (FV:form->num->bool) (q:form) DELETE (x:num)) IN
    (FV:form->num->bool) (p:form) \/
    (VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) UNION
     (FV:form->num->bool) (q:form) DELETE (x:num)) IN
    (FV:form->num->bool) (q:form) /\
    ~((VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) (q:form) DELETE (x:num)) =
      (x:num)))
  ==> (!(x':num).
           ((x':num) IN (FV:form->num->bool) (p:form) \/
            (x':num) IN (FV:form->num->bool) (q:form) /\
            ~((x':num) = (x:num))) =
           ((x':num) IN (FV:form->num->bool) (p:form) /\
            ~((x':num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) UNION
               (FV:form->num->bool) (q:form) DELETE (x:num))) \/
            ((x':num) IN (FV:form->num->bool) (q:form) /\
             ~((x':num) = (x:num))) /\
            ~((x':num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) UNION
               (FV:form->num->bool) (q:form) DELETE (x:num))))) [2]
    by MESON_TAC [];
  ~((VARIANT:(num->bool)->num)
    ((FV:form->num->bool)
    ((p:form) --> (!! :num->form->form) (x:num) (q:form))) IN
    (FV:form->num->bool)
    ((p:form) --> (!! :num->form->form) (x:num) (q:form)))
  ==> (FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool) (q:form) DELETE (x:num) =
      (FV:form->num->bool) (p:form) DELETE
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) (q:form) DELETE (x:num)) UNION
      (FV:form->num->bool) (q:form) DELETE
      (x:num) DELETE
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) (q:form) DELETE (x:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; FV; IN_UNION; IN_DELETE]),2;
  (FV:form->num->bool) (p:form) UNION
  (FV:form->num->bool) (q:form) DELETE (x:num) =
  (FV:form->num->bool) (p:form) DELETE
  (VARIANT:(num->bool)->num)
  ((FV:form->num->bool) (p:form) UNION
   (FV:form->num->bool) (q:form) DELETE (x:num)) UNION
  (FV:form->num->bool) (q:form) DELETE
  (x:num) DELETE
  (VARIANT:(num->bool)->num)
  ((FV:form->num->bool) (p:form) UNION
   (FV:form->num->bool) (q:form) DELETE (x:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "p --> !!x q") VARIANT_THM)),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(s UNION t) DELETE x = (s DELETE x) UNION (t DELETE x)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FV; FORMSUBST_RENAME; lemma]"),4;
|miz}));;

let PRENEX_RIGHT_EXISTS_FV = Miz3_inline.prove
 (`FV(p --> ??x q) =
   FV(?? (VARIANT (FV(p) UNION FV(??x q)))
           (p --> formsubst (valmod
                   (x,V(VARIANT (FV(p) UNION FV(??x q)))) V) q))`,
  ("@binding:Logic/prenex.ml:470:4:PRENEX_RIGHT_EXISTS_FV:0", {miz|parameter p q be form;
parameter x be num;
(FV:form->num->bool)
((p:form) --> (?? :num->form->form) (x:num) (q:form)) =
(FV:form->num->bool)
((?? :num->form->form)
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
 (q:form))) [1]
proof
  ~((VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) UNION
     (FV:form->num->bool) (q:form) DELETE (x:num)) IN
    (FV:form->num->bool) (p:form) \/
    (VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) UNION
     (FV:form->num->bool) (q:form) DELETE (x:num)) IN
    (FV:form->num->bool) (q:form) /\
    ~((VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) (q:form) DELETE (x:num)) =
      (x:num)))
  ==> (!(x':num).
           ((x':num) IN (FV:form->num->bool) (p:form) \/
            (x':num) IN (FV:form->num->bool) (q:form) /\
            ~((x':num) = (x:num))) =
           ((x':num) IN (FV:form->num->bool) (p:form) /\
            ~((x':num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) UNION
               (FV:form->num->bool) (q:form) DELETE (x:num))) \/
            ((x':num) IN (FV:form->num->bool) (q:form) /\
             ~((x':num) = (x:num))) /\
            ~((x':num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) UNION
               (FV:form->num->bool) (q:form) DELETE (x:num))))) [2]
    by MESON_TAC [];
  ~((VARIANT:(num->bool)->num)
    ((FV:form->num->bool)
    ((p:form) --> (?? :num->form->form) (x:num) (q:form))) IN
    (FV:form->num->bool)
    ((p:form) --> (?? :num->form->form) (x:num) (q:form)))
  ==> (FV:form->num->bool) (p:form) UNION
      (FV:form->num->bool) (q:form) DELETE (x:num) =
      (FV:form->num->bool) (p:form) DELETE
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) (q:form) DELETE (x:num)) UNION
      (FV:form->num->bool) (q:form) DELETE
      (x:num) DELETE
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) UNION
       (FV:form->num->bool) (q:form) DELETE (x:num)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; FV; FV_EXISTS; IN_UNION; IN_DELETE]),2;
  (FV:form->num->bool) (p:form) UNION
  (FV:form->num->bool) (q:form) DELETE (x:num) =
  (FV:form->num->bool) (p:form) DELETE
  (VARIANT:(num->bool)->num)
  ((FV:form->num->bool) (p:form) UNION
   (FV:form->num->bool) (q:form) DELETE (x:num)) UNION
  (FV:form->num->bool) (q:form) DELETE
  (x:num) DELETE
  (VARIANT:(num->bool)->num)
  ((FV:form->num->bool) (p:form) UNION
   (FV:form->num->bool) (q:form) DELETE (x:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "p --> ??x q") VARIANT_THM)),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(s UNION t) DELETE x = (s DELETE x) UNION (t DELETE x)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FV; FV_EXISTS; FORMSUBST_RENAME; lemma]"),4;
|miz}));;

let PRENEX_LEFT_FORALL_FV = Miz3_inline.prove
 (`FV(!!x p --> q) =
   FV(?? (VARIANT (FV(!!x p) UNION FV(q)))
                      (formsubst (valmod
                        (x,V(VARIANT (FV(!!x p) UNION FV(q)))) V) p --> q))`,
  ("@binding:Logic/prenex.ml:482:4:PRENEX_LEFT_FORALL_FV:0", {miz|parameter x be num;
parameter p q be form;
(FV:form->num->bool)
((!! :num->form->form) (x:num) (p:form) --> (q:form)) =
(FV:form->num->bool)
((?? :num->form->form)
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
 (q:form))) [1]
proof
  ~((VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
     (FV:form->num->bool) (q:form)) IN
    (FV:form->num->bool) (p:form) /\
    ~((VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
       (FV:form->num->bool) (q:form)) =
      (x:num)) \/
    (VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
     (FV:form->num->bool) (q:form)) IN
    (FV:form->num->bool) (q:form))
  ==> (!(x':num).
           ((x':num) IN (FV:form->num->bool) (p:form) /\
            ~((x':num) = (x:num)) \/
            (x':num) IN (FV:form->num->bool) (q:form)) =
           (((x':num) IN (FV:form->num->bool) (p:form) /\
             ~((x':num) = (x:num))) /\
            ~((x':num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
               (FV:form->num->bool) (q:form))) \/
            (x':num) IN (FV:form->num->bool) (q:form) /\
            ~((x':num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
               (FV:form->num->bool) (q:form))))) [2] by MESON_TAC [];
  ~((VARIANT:(num->bool)->num)
    ((FV:form->num->bool)
    ((!! :num->form->form) (x:num) (p:form) --> (q:form))) IN
    (FV:form->num->bool)
    ((!! :num->form->form) (x:num) (p:form) --> (q:form)))
  ==> (FV:form->num->bool) (p:form) DELETE (x:num) UNION
      (FV:form->num->bool) (q:form) =
      (FV:form->num->bool) (p:form) DELETE
      (x:num) DELETE
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
       (FV:form->num->bool) (q:form)) UNION
      (FV:form->num->bool) (q:form) DELETE
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
       (FV:form->num->bool) (q:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; FV; FV_EXISTS; IN_UNION; IN_DELETE]),2;
  (FV:form->num->bool) (p:form) DELETE (x:num) UNION
  (FV:form->num->bool) (q:form) =
  (FV:form->num->bool) (p:form) DELETE
  (x:num) DELETE
  (VARIANT:(num->bool)->num)
  ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
   (FV:form->num->bool) (q:form)) UNION
  (FV:form->num->bool) (q:form) DELETE
  (VARIANT:(num->bool)->num)
  ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
   (FV:form->num->bool) (q:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "!!x p --> q") VARIANT_THM)),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(s UNION t) DELETE x = (s DELETE x) UNION (t DELETE x)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FV; FV_EXISTS; FORMSUBST_RENAME; lemma]"),4;
|miz}));;

let PRENEX_LEFT_EXISTS_FV = Miz3_inline.prove
 (`FV(??x p --> q) =
   FV(!! (VARIANT (FV(??x p) UNION FV(q)))
                      (formsubst (valmod
                        (x,V(VARIANT (FV(??x p) UNION FV(q)))) V) p --> q))`,
  ("@binding:Logic/prenex.ml:494:4:PRENEX_LEFT_EXISTS_FV:0", {miz|parameter x be num;
parameter p q be form;
(FV:form->num->bool)
((?? :num->form->form) (x:num) (p:form) --> (q:form)) =
(FV:form->num->bool)
((!! :num->form->form)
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
 (q:form))) [1]
proof
  ~((VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
     (FV:form->num->bool) (q:form)) IN
    (FV:form->num->bool) (p:form) /\
    ~((VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
       (FV:form->num->bool) (q:form)) =
      (x:num)) \/
    (VARIANT:(num->bool)->num)
    ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
     (FV:form->num->bool) (q:form)) IN
    (FV:form->num->bool) (q:form))
  ==> (!(x':num).
           ((x':num) IN (FV:form->num->bool) (p:form) /\
            ~((x':num) = (x:num)) \/
            (x':num) IN (FV:form->num->bool) (q:form)) =
           (((x':num) IN (FV:form->num->bool) (p:form) /\
             ~((x':num) = (x:num))) /\
            ~((x':num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
               (FV:form->num->bool) (q:form))) \/
            (x':num) IN (FV:form->num->bool) (q:form) /\
            ~((x':num) =
              (VARIANT:(num->bool)->num)
              ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
               (FV:form->num->bool) (q:form))))) [2] by MESON_TAC [];
  ~((VARIANT:(num->bool)->num)
    ((FV:form->num->bool)
    ((?? :num->form->form) (x:num) (p:form) --> (q:form))) IN
    (FV:form->num->bool)
    ((?? :num->form->form) (x:num) (p:form) --> (q:form)))
  ==> (FV:form->num->bool) (p:form) DELETE (x:num) UNION
      (FV:form->num->bool) (q:form) =
      (FV:form->num->bool) (p:form) DELETE
      (x:num) DELETE
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
       (FV:form->num->bool) (q:form)) UNION
      (FV:form->num->bool) (q:form) DELETE
      (VARIANT:(num->bool)->num)
      ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
       (FV:form->num->bool) (q:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; FV; FV_EXISTS; IN_UNION; IN_DELETE]),2;
  (FV:form->num->bool) (p:form) DELETE (x:num) UNION
  (FV:form->num->bool) (q:form) =
  (FV:form->num->bool) (p:form) DELETE
  (x:num) DELETE
  (VARIANT:(num->bool)->num)
  ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
   (FV:form->num->bool) (q:form)) UNION
  (FV:form->num->bool) (q:form) DELETE
  (VARIANT:(num->bool)->num)
  ((FV:form->num->bool) (p:form) DELETE (x:num) UNION
   (FV:form->num->bool) (q:form)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "??x p --> q") VARIANT_THM)),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(s UNION t) DELETE x = (s DELETE x) UNION (t DELETE x)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [FV; FV_EXISTS; FORMSUBST_RENAME; lemma]"),4;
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
(P:bool) /\
(FV:form->num->bool) (r1:form) = (FV:form->num->bool) (r2:form) /\
(language:(form->bool)->(num#num->bool)#(num#num->bool)) {(r1:form)} =
(language:(form->bool)->(num#num->bool)#(num#num->bool)) {(r2:form)} /\
(!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
     (v:num->A).
     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
       {})
     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         (p:form) =
         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         (q:form))
==> (P:bool) /\
    (FV:form->num->bool) ((!! :num->form->form) (z:num) (r1:form)) =
    (FV:form->num->bool) ((!! :num->form->form) (z:num) (r2:form)) /\
    (language:(form->bool)->(num#num->bool)#(num#num->bool))
    {(!! :num->form->form) (z:num) (r1:form)} =
    (language:(form->bool)->(num#num->bool)#(num#num->bool))
    {(!! :num->form->form) (z:num) (r2:form)} /\
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
         (v:num->A).
         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {})
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((!! :num->form->form) (x:num) (p:form)) =
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((!! :num->form->form) (x:num) (q:form))) [1]
proof
  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
       (v:num->A).
       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {})
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form) =
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (q:form))
  ==> (predicates_form:form->num#num->bool) (r1:form) =
      (predicates_form:form->num#num->bool) (r2:form)
  ==> (functions_form:form->num#num->bool) (r1:form) =
      (functions_form:form->num#num->bool) (r2:form)
  ==> (FV:form->num->bool) (r1:form) = (FV:form->num->bool) (r2:form)
  ==> (P:bool)
  ==> (P:bool) /\
      (FV:form->num->bool) ((!! :num->form->form) (z:num) (r1:form)) =
      (FV:form->num->bool) ((!! :num->form->form) (z:num) (r2:form)) /\
      ((functions_form:form->num#num->bool)
       ((!! :num->form->form) (z:num) (r1:form)) =
       (functions_form:form->num#num->bool)
       ((!! :num->form->form) (z:num) (r2:form)) /\
       (predicates_form:form->num#num->bool)
       ((!! :num->form->form) (z:num) (r1:form)) =
       (predicates_form:form->num#num->bool)
       ((!! :num->form->form) (z:num) (r2:form))) /\
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
           (v:num->A).
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {})
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((!! :num->form->form) (x:num) (p:form)) =
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((!! :num->form->form) (x:num) (q:form))) [2]
  proof
    assume !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
               (v:num->A).
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {})
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (p:form) =
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (q:form) [3];
    assume (predicates_form:form->num#num->bool) (r1:form) =
           (predicates_form:form->num#num->bool) (r2:form) [4];
    assume (functions_form:form->num#num->bool) (r1:form) =
           (functions_form:form->num#num->bool) (r2:form) [5];
    assume (FV:form->num->bool) (r1:form) =
           (FV:form->num->bool) (r2:form) [6];
    assume (P:bool) [7];
    !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
        (v:num->A).
        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {})
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((!! :num->form->form) (x:num) (p:form)) =
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((!! :num->form->form) (x:num) (q:form)) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [HOLDS]),7,6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; functions_form; predicates_form]),7,6,5,4,3,8;
  (P:bool) /\
  (FV:form->num->bool) (r1:form) = (FV:form->num->bool) (r2:form) /\
  ((functions_form:form->num#num->bool) (r1:form) =
   (functions_form:form->num#num->bool) (r2:form) /\
   (predicates_form:form->num#num->bool) (r1:form) =
   (predicates_form:form->num#num->bool) (r2:form)) /\
  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
       (v:num->A).
       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {})
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form) =
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (q:form))
  ==> (P:bool) /\
      (FV:form->num->bool) ((!! :num->form->form) (z:num) (r1:form)) =
      (FV:form->num->bool) ((!! :num->form->form) (z:num) (r2:form)) /\
      ((functions_form:form->num#num->bool)
       ((!! :num->form->form) (z:num) (r1:form)) =
       (functions_form:form->num#num->bool)
       ((!! :num->form->form) (z:num) (r2:form)) /\
       (predicates_form:form->num#num->bool)
       ((!! :num->form->form) (z:num) (r1:form)) =
       (predicates_form:form->num#num->bool)
       ((!! :num->form->form) (z:num) (r2:form))) /\
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
           (v:num->A).
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {})
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((!! :num->form->form) (x:num) (p:form)) =
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((!! :num->form->form) (x:num) (q:form))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LANGUAGE_1; PAIR_EQ]),9;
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
(P:bool) /\
(FV:form->num->bool) (r1:form) = (FV:form->num->bool) (r2:form) /\
(language:(form->bool)->(num#num->bool)#(num#num->bool)) {(r1:form)} =
(language:(form->bool)->(num#num->bool)#(num#num->bool)) {(r2:form)} /\
(!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
     (v:num->A).
     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
       {})
     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         (p:form) =
         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         (q:form))
==> (P:bool) /\
    (FV:form->num->bool) ((?? :num->form->form) (z:num) (r1:form)) =
    (FV:form->num->bool) ((?? :num->form->form) (z:num) (r2:form)) /\
    (language:(form->bool)->(num#num->bool)#(num#num->bool))
    {(?? :num->form->form) (z:num) (r1:form)} =
    (language:(form->bool)->(num#num->bool)#(num#num->bool))
    {(?? :num->form->form) (z:num) (r2:form)} /\
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
         (v:num->A).
         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {})
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((?? :num->form->form) (x:num) (p:form)) =
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((?? :num->form->form) (x:num) (q:form))) [1]
proof
  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
       (v:num->A).
       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {})
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form) =
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (q:form))
  ==> (predicates_form:form->num#num->bool) (r1:form) =
      (predicates_form:form->num#num->bool) (r2:form)
  ==> (functions_form:form->num#num->bool) (r1:form) =
      (functions_form:form->num#num->bool) (r2:form)
  ==> (FV:form->num->bool) (r1:form) = (FV:form->num->bool) (r2:form)
  ==> (P:bool)
  ==> (P:bool) /\
      (FV:form->num->bool) ((?? :num->form->form) (z:num) (r1:form)) =
      (FV:form->num->bool) ((?? :num->form->form) (z:num) (r2:form)) /\
      ((functions_form:form->num#num->bool)
       ((?? :num->form->form) (z:num) (r1:form)) =
       (functions_form:form->num#num->bool)
       ((?? :num->form->form) (z:num) (r2:form)) /\
       (predicates_form:form->num#num->bool)
       ((?? :num->form->form) (z:num) (r1:form)) =
       (predicates_form:form->num#num->bool)
       ((?? :num->form->form) (z:num) (r2:form))) /\
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
           (v:num->A).
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {})
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((?? :num->form->form) (x:num) (p:form)) =
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((?? :num->form->form) (x:num) (q:form))) [2]
  proof
    assume !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
               (v:num->A).
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {})
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (p:form) =
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (q:form) [3];
    assume (predicates_form:form->num#num->bool) (r1:form) =
           (predicates_form:form->num#num->bool) (r2:form) [4];
    assume (functions_form:form->num#num->bool) (r1:form) =
           (functions_form:form->num#num->bool) (r2:form) [5];
    assume (FV:form->num->bool) (r1:form) =
           (FV:form->num->bool) (r2:form) [6];
    assume (P:bool) [7];
    (functions_form:form->num#num->bool)
    ((?? :num->form->form) (z:num) (r1:form)) =
    (functions_form:form->num#num->bool)
    ((?? :num->form->form) (z:num) (r2:form)) /\
    (predicates_form:form->num#num->bool)
    ((?? :num->form->form) (z:num) (r1:form)) =
    (predicates_form:form->num#num->bool)
    ((?? :num->form->form) (z:num) (r2:form)) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [Exists_DEF; Not_DEF; functions_form; predicates_form]),7,6,5,4,3;
    ((functions_form:form->num#num->bool)
     ((?? :num->form->form) (z:num) (r1:form)) =
     (functions_form:form->num#num->bool)
     ((?? :num->form->form) (z:num) (r2:form)) /\
     (predicates_form:form->num#num->bool)
     ((?? :num->form->form) (z:num) (r1:form)) =
     (predicates_form:form->num#num->bool)
     ((?? :num->form->form) (z:num) (r2:form))) /\
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
         (v:num->A).
         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {})
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((?? :num->form->form) (x:num) (p:form)) =
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((?? :num->form->form) (x:num) (q:form))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HOLDS]),7,6,5,4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; FV_EXISTS]),7,6,5,4,3,9;
  (P:bool) /\
  (FV:form->num->bool) (r1:form) = (FV:form->num->bool) (r2:form) /\
  ((functions_form:form->num#num->bool) (r1:form) =
   (functions_form:form->num#num->bool) (r2:form) /\
   (predicates_form:form->num#num->bool) (r1:form) =
   (predicates_form:form->num#num->bool) (r2:form)) /\
  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
       (v:num->A).
       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {})
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form) =
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (q:form))
  ==> (P:bool) /\
      (FV:form->num->bool) ((?? :num->form->form) (z:num) (r1:form)) =
      (FV:form->num->bool) ((?? :num->form->form) (z:num) (r2:form)) /\
      ((functions_form:form->num#num->bool)
       ((?? :num->form->form) (z:num) (r1:form)) =
       (functions_form:form->num#num->bool)
       ((?? :num->form->form) (z:num) (r2:form)) /\
       (predicates_form:form->num#num->bool)
       ((?? :num->form->form) (z:num) (r1:form)) =
       (predicates_form:form->num#num->bool)
       ((?? :num->form->form) (z:num) (r2:form))) /\
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
           (v:num->A).
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {})
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((?? :num->form->form) (x:num) (p:form)) =
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((?? :num->form->form) (x:num) (q:form))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LANGUAGE_1; PAIR_EQ]),10;
|miz}));;

let PRENEX_RIGHT_THM = Miz3_inline.prove
 (`!p q. qfree p /\ prenex q
         ==> prenex (Prenex_right p q) /\
             (FV(Prenex_right p q) = FV(p --> q)) /\
             (language {(Prenex_right p q)} = language {(p --> q)}) /\
             (!M v. ~(Dom M :A->bool = EMPTY)
                    ==> (holds M v (Prenex_right p q) <=>
                         holds M v (p --> q)))`,
  ("@binding:Logic/prenex.ml:578:4:PRENEX_RIGHT_THM:0", {miz|!(p:form) (q:form).
    (qfree:form->bool) (p:form) /\ (prenex:form->bool) (q:form)
    ==> (prenex:form->bool)
        ((Prenex_right:form->form->form) (p:form) (q:form)) /\
        (FV:form->num->bool)
        ((Prenex_right:form->form->form) (p:form) (q:form)) =
        (FV:form->num->bool) ((p:form) --> (q:form)) /\
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(Prenex_right:form->form->form) (p:form) (q:form)} =
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {((p:form) --> (q:form))} /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
             (v:num->A).
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {})
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((Prenex_right:form->form->form) (p:form) (q:form)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((p:form) --> (q:form))) [1]
proof
  !(p:form).
      (qfree:form->bool) (p:form)
      ==> (!(n:num) (q:form).
               (prenex:form->bool) (q:form) /\
               (size:form->num) (q:form) = (n:num)
               ==> (prenex:form->bool)
                   ((Prenex_right:form->form->form) (p:form) (q:form)) /\
                   (FV:form->num->bool)
                   ((Prenex_right:form->form->form) (p:form) (q:form)) =
                   (FV:form->num->bool) ((p:form) --> (q:form)) /\
                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(Prenex_right:form->form->form) (p:form) (q:form)} =
                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {((p:form) --> (q:form))} /\
                   (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                        (v:num->A).
                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                          {})
                        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (v:num->A)
                            ((Prenex_right:form->form->form) (p:form)
                            (q:form)) =
                            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (v:num->A)
                            ((p:form) --> (q:form)))) [2]
  proof
    let p be form;
    (qfree:form->bool) (p:form)
    ==> (!(n:num) (q:form).
             (prenex:form->bool) (q:form) /\
             (size:form->num) (q:form) = (n:num)
             ==> (prenex:form->bool)
                 ((Prenex_right:form->form->form) (p:form) (q:form)) /\
                 (FV:form->num->bool)
                 ((Prenex_right:form->form->form) (p:form) (q:form)) =
                 (FV:form->num->bool) ((p:form) --> (q:form)) /\
                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(Prenex_right:form->form->form) (p:form) (q:form)} =
                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {((p:form) --> (q:form))} /\
                 (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                      (v:num->A).
                      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                        {})
                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (v:num->A)
                          ((Prenex_right:form->form->form) (p:form)
                          (q:form)) =
                          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (v:num->A)
                          ((p:form) --> (q:form)))) [3]
    proof
      assume (qfree:form->bool) (p:form) [4];
      !(n:num).
          (!(m:num).
               (m:num) < (n:num)
               ==> (!(q:form).
                        (prenex:form->bool) (q:form) /\
                        (size:form->num) (q:form) = (m:num)
                        ==> (prenex:form->bool)
                            ((Prenex_right:form->form->form) (p:form)
                            (q:form)) /\
                            (FV:form->num->bool)
                            ((Prenex_right:form->form->form) (p:form)
                            (q:form)) =
                            (FV:form->num->bool)
                            ((p:form) --> (q:form)) /\
                            (language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(Prenex_right:form->form->form) (p:form)
                             (q:form)} =
                            (language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {((p:form) --> (q:form))} /\
                            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                 (v:num->A).
                                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                   {})
                                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     (v:num->A)
                                     ((Prenex_right:form->form->form)
                                      (p:form)
                                     (q:form)) =
                                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     (v:num->A)
                                     ((p:form) --> (q:form)))))
          ==> (!(q:form).
                   (prenex:form->bool) (q:form) /\
                   (size:form->num) (q:form) = (n:num)
                   ==> (prenex:form->bool)
                       ((Prenex_right:form->form->form) (p:form)
                       (q:form)) /\
                       (FV:form->num->bool)
                       ((Prenex_right:form->form->form) (p:form)
                       (q:form)) =
                       (FV:form->num->bool) ((p:form) --> (q:form)) /\
                       (language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(Prenex_right:form->form->form) (p:form)
                        (q:form)} =
                       (language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {((p:form) --> (q:form))} /\
                       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                            (v:num->A).
                            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                              {})
                            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                (v:num->A)
                                ((Prenex_right:form->form->form)
                                 (p:form)
                                (q:form)) =
                                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                (v:num->A)
                                ((p:form) --> (q:form)))) [5]
      proof
        let n be num;
        (!(m:num).
             (m:num) < (n:num)
             ==> (!(q:form).
                      (prenex:form->bool) (q:form) /\
                      (size:form->num) (q:form) = (m:num)
                      ==> (prenex:form->bool)
                          ((Prenex_right:form->form->form) (p:form)
                          (q:form)) /\
                          (FV:form->num->bool)
                          ((Prenex_right:form->form->form) (p:form)
                          (q:form)) =
                          (FV:form->num->bool) ((p:form) --> (q:form)) /\
                          (language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(Prenex_right:form->form->form) (p:form)
                           (q:form)} =
                          (language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {((p:form) --> (q:form))} /\
                          (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                               (v:num->A).
                               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                 {})
                               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                   (v:num->A)
                                   ((Prenex_right:form->form->form)
                                    (p:form)
                                   (q:form)) =
                                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                   (v:num->A)
                                   ((p:form) --> (q:form)))))
        ==> (!(q:form).
                 (prenex:form->bool) (q:form) /\
                 (size:form->num) (q:form) = (n:num)
                 ==> (prenex:form->bool)
                     ((Prenex_right:form->form->form) (p:form)
                     (q:form)) /\
                     (FV:form->num->bool)
                     ((Prenex_right:form->form->form) (p:form)
                     (q:form)) =
                     (FV:form->num->bool) ((p:form) --> (q:form)) /\
                     (language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {(Prenex_right:form->form->form) (p:form) (q:form)} =
                     (language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {((p:form) --> (q:form))} /\
                     (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                          (v:num->A).
                          ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                            {})
                          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (v:num->A)
                              ((Prenex_right:form->form->form) (p:form)
                              (q:form)) =
                              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (v:num->A)
                              ((p:form) --> (q:form)))) [6]
        proof
          assume !(m:num).
                     (m:num) < (n:num)
                     ==> (!(q:form).
                              (prenex:form->bool) (q:form) /\
                              (size:form->num) (q:form) = (m:num)
                              ==> (prenex:form->bool)
                                  ((Prenex_right:form->form->form)
                                   (p:form)
                                  (q:form)) /\
                                  (FV:form->num->bool)
                                  ((Prenex_right:form->form->form)
                                   (p:form)
                                  (q:form)) =
                                  (FV:form->num->bool)
                                  ((p:form) --> (q:form)) /\
                                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {(Prenex_right:form->form->form)
                                   (p:form)
                                   (q:form)} =
                                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {((p:form) --> (q:form))} /\
                                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                       (v:num->A).
                                       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                         {})
                                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                           (v:num->A)
                                           ((Prenex_right:form->form->form)
                                            (p:form)
                                           (q:form)) =
                                           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                           (v:num->A)
                                           ((p:form) --> (q:form)))) [7];
          !(q:form).
              (prenex:form->bool) (q:form) /\
              (size:form->num) (q:form) = (n:num)
              ==> (prenex:form->bool)
                  ((Prenex_right:form->form->form) (p:form) (q:form)) /\
                  (FV:form->num->bool)
                  ((Prenex_right:form->form->form) (p:form) (q:form)) =
                  (FV:form->num->bool) ((p:form) --> (q:form)) /\
                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(Prenex_right:form->form->form) (p:form) (q:form)} =
                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {((p:form) --> (q:form))} /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                         {})
                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((Prenex_right:form->form->form) (p:form)
                           (q:form)) =
                           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((p:form) --> (q:form))) [8]
          proof
            let q be form;
            (size:form->num) (q:form) = (n:num)
            ==> (prenex:form->bool) (q:form)
            ==> (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form) (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_right:form->form->form) (p:form) (q:form)) =
                (FV:form->num->bool) ((p:form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_right:form->form->form) (p:form) (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_right:form->form->form) (p:form)
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) --> (q:form))) [9]
            proof
              assume (size:form->num) (q:form) = (n:num) [10];
              assume (prenex:form->bool) (q:form) [11];
              (qfree:form->bool) (q:form)
              ==> (prenex:form->bool)
                  ((Prenex_right:form->form->form) (p:form) (q:form)) /\
                  (FV:form->num->bool)
                  ((Prenex_right:form->form->form) (p:form) (q:form)) =
                  (FV:form->num->bool) ((p:form) --> (q:form)) /\
                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(Prenex_right:form->form->form) (p:form) (q:form)} =
                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {((p:form) --> (q:form))} /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                         {})
                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((Prenex_right:form->form->form) (p:form)
                           (q:form)) =
                           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((p:form) --> (q:form))) [12]
              proof
                assume (qfree:form->bool) (q:form) [13];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [PRENEX_RIGHT; PRENEX]),4,7,10,13;
              !(x:num) (p':form).
                  (prenex:form->bool) (p':form)
                  ==> (q:form) =
                      (!! :num->form->form) (x:num) (p':form)
                  ==> (prenex:form->bool)
                      ((Prenex_right:form->form->form) (p:form)
                      (q:form)) /\
                      (FV:form->num->bool)
                      ((Prenex_right:form->form->form) (p:form)
                      (q:form)) =
                      (FV:form->num->bool) ((p:form) --> (q:form)) /\
                      (language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(Prenex_right:form->form->form) (p:form)
                       (q:form)} =
                      (language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {((p:form) --> (q:form))} /\
                      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                           (v:num->A).
                           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                             {})
                           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (v:num->A)
                               ((Prenex_right:form->form->form)
                                (p:form)
                               (q:form)) =
                               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (v:num->A)
                               ((p:form) --> (q:form))) [14]
              proof
                let x be num;
                let p' be form;
                assume (prenex:form->bool) (p':form) [15];
                assume (q:form) =
                       (!! :num->form->form) (x:num) (p':form) [16];
                (prenex:form->bool) (p':form)
                ==> (q:form) = (!! :num->form->form) (x:num) (p':form)
                ==> (size:form->num) (q:form) = (n:num)
                ==> (!(m:num) (q:form).
                         (m:num) < (n:num) /\
                         (prenex:form->bool) (q:form) /\
                         (size:form->num) (q:form) = (m:num)
                         ==> (prenex:form->bool)
                             ((Prenex_right:form->form->form) (p:form)
                             (q:form)) /\
                             (FV:form->num->bool)
                             ((Prenex_right:form->form->form) (p:form)
                             (q:form)) =
                             (FV:form->num->bool)
                             ((p:form) --> (q:form)) /\
                             (language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(Prenex_right:form->form->form) (p:form)
                              (q:form)} =
                             (language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {((p:form) --> (q:form))} /\
                             (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                  (v:num->A).
                                  ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                    {})
                                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      (v:num->A)
                                      ((Prenex_right:form->form->form)
                                       (p:form)
                                      (q:form)) =
                                      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      (v:num->A)
                                      ((p:form) --> (q:form))))
                ==> (prenex:form->bool)
                    ((Prenex_right:form->form->form) (p:form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),
                       (V:num->term)
                       ((VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((!! :num->form->form) (x:num) (p':form)))))
                     (V:num->term))
                    (p':form))) /\
                    (FV:form->num->bool)
                    ((Prenex_right:form->form->form) (p:form)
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
                    (FV:form->num->bool)
                    ((p:form) -->
                     (formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),
                       (V:num->term)
                       ((VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((!! :num->form->form) (x:num) (p':form)))))
                     (V:num->term))
                     (p':form)) /\
                    (language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(Prenex_right:form->form->form) (p:form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (p':form)))))
                      (V:num->term))
                     (p':form))} =
                    (language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {((p:form) -->
                      (formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (p':form)))))
                      (V:num->term))
                      (p':form))} /\
                    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                         (v:num->A).
                         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                           {})
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             ((Prenex_right:form->form->form) (p:form)
                             ((formsubst:(num->term)->form->form)
                              ((valmod:num#term->(num->term)->num->term)
                               ((x:num),
                                (V:num->term)
                                ((VARIANT:(num->bool)->num)
                                ((FV:form->num->bool) (p:form) UNION
                                 (FV:form->num->bool)
                                 ((!! :num->form->form) (x:num)
                                 (p':form)))))
                              (V:num->term))
                             (p':form))) =
                             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             ((p:form) -->
                              (formsubst:(num->term)->form->form)
                              ((valmod:num#term->(num->term)->num->term)
                               ((x:num),
                                (V:num->term)
                                ((VARIANT:(num->bool)->num)
                                ((FV:form->num->bool) (p:form) UNION
                                 (FV:form->num->bool)
                                 ((!! :num->form->form) (x:num)
                                 (p':form)))))
                              (V:num->term))
                              (p':form))) [17]
                proof
                  assume (prenex:form->bool) (p':form) [18];
                  assume (q:form) =
                         (!! :num->form->form) (x:num) (p':form) [19];
                  assume (size:form->num) (q:form) = (n:num) [20];
                  assume !(m:num) (q:form).
                           (m:num) < (n:num) /\
                           (prenex:form->bool) (q:form) /\
                           (size:form->num) (q:form) = (m:num)
                           ==> (prenex:form->bool)
                               ((Prenex_right:form->form->form)
                                (p:form)
                               (q:form)) /\
                               (FV:form->num->bool)
                               ((Prenex_right:form->form->form)
                                (p:form)
                               (q:form)) =
                               (FV:form->num->bool)
                               ((p:form) --> (q:form)) /\
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(Prenex_right:form->form->form)
                                (p:form)
                                (q:form)} =
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {((p:form) --> (q:form))} /\
                               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                    (v:num->A).
                                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                      {})
                                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((Prenex_right:form->form->form)
                                         (p:form)
                                        (q:form)) =
                                        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((p:form) --> (q:form))) [21];
                  (prenex:form->bool) (p':form)
                  ==> (q:form) =
                      (!! :num->form->form) (x:num) (p':form)
                  ==> (!(m:num) (q':form).
                           (m:num) < (size:form->num) (q:form) /\
                           (prenex:form->bool) (q':form) /\
                           (size:form->num) (q':form) = (m:num)
                           ==> (prenex:form->bool)
                               ((Prenex_right:form->form->form)
                                (p:form)
                               (q':form)) /\
                               (FV:form->num->bool)
                               ((Prenex_right:form->form->form)
                                (p:form)
                               (q':form)) =
                               (FV:form->num->bool)
                               ((p:form) --> (q':form)) /\
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(Prenex_right:form->form->form)
                                (p:form)
                                (q':form)} =
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {((p:form) --> (q':form))} /\
                               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                    (v:num->A).
                                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                      {})
                                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((Prenex_right:form->form->form)
                                         (p:form)
                                        (q':form)) =
                                        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((p:form) --> (q':form))))
                  ==> (size:form->num) (p':form) <
                      (size:form->num) (q:form) /\
                      (prenex:form->bool) (p':form) [22]
                  proof
                    assume (prenex:form->bool) (p':form) [23];
                    assume (q:form) =
                           (!! :num->form->form) (x:num) (p':form) [24];
                    assume !(m:num) (q':form).
                               (m:num) < (size:form->num) (q:form) /\
                               (prenex:form->bool) (q':form) /\
                               (size:form->num) (q':form) = (m:num)
                               ==> (prenex:form->bool)
                                   ((Prenex_right:form->form->form)
                                    (p:form)
                                   (q':form)) /\
                                   (FV:form->num->bool)
                                   ((Prenex_right:form->form->form)
                                    (p:form)
                                   (q':form)) =
                                   (FV:form->num->bool)
                                   ((p:form) --> (q':form)) /\
                                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(Prenex_right:form->form->form)
                                    (p:form)
                                    (q':form)} =
                                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {((p:form) --> (q':form))} /\
                                   (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                        (v:num->A).
                                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                          {})
                                        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            (v:num->A)
                                            ((Prenex_right:form->form->form)
                                             (p:form)
                                            (q':form)) =
                                            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            (v:num->A)
                                            ((p:form) --> (q':form))) [25];
                    (size:form->num) (p':form) <
                    1 + (size:form->num) (p':form) [26]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,25,24,23;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE]),4,25,24,23,26;
                  (size:form->num) (q:form) = (n:num)
                  ==> (size:form->num) (p':form) < (n:num) /\
                      (prenex:form->bool) (p':form) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,21,19,18,22;
                  (size:form->num) (p':form) < (n:num) /\
                  (prenex:form->bool) (p':form) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "size q = n")),4,21,20,19,18,27;
                  (size:form->num) (p':form) < (n:num) /\
                  (prenex:form->bool)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form)))))
                   (V:num->term))
                  (p':form)) /\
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
                  (p':form)) =
                  (size:form->num) (p':form) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_FORMSUBST; SIZE_FORMSUBST]),4,21,20,19,18,28;
                  ?(m:num).
                      (m:num) < (n:num) /\
                      (prenex:form->bool)
                      ((formsubst:(num->term)->form->form)
                       ((valmod:num#term->(num->term)->num->term)
                        ((x:num),
                         (V:num->term)
                         ((VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((!! :num->form->form) (x:num) (p':form)))))
                       (V:num->term))
                      (p':form)) /\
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
                      (p':form)) =
                      (m:num) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "size p'")),4,21,20,19,18,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,21,20,19,18,30;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form))) /\
                (FV:form->num->bool)
                ((Prenex_right:form->form->form) (p:form)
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
                (FV:form->num->bool)
                ((p:form) -->
                 (formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                 (p':form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                 (p':form))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) -->
                  (formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                  (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_right:form->form->form) (p:form)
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
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) -->
                          (formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                          (p':form))) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),4,7,10,16,15,17;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form))) /\
                (FV:form->num->bool)
                ((!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form))))
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form)))) =
                (FV:form->num->bool)
                ((!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form))))
                ((p:form) -->
                 (formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                 (p':form))) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form))))
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                 (p':form)))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form))))
                 ((p:form) -->
                  (formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                  (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form))))
                         ((Prenex_right:form->form->form) (p:form)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                         (p':form)))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form))))
                         ((p:form) -->
                          (formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                          (p':form)))) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_LEMMA_FORALL),4,7,10,16,15,31;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form))) /\
                (FV:form->num->bool)
                ((!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form))))
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form)))) =
                (FV:form->num->bool)
                ((p:form) --> (!! :num->form->form) (x:num) (p':form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form))))
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                 (p':form)))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (!! :num->form->form) (x:num) (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form))))
                         ((Prenex_right:form->form->form) (p:form)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                         (p':form)))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form))))
                         ((p:form) -->
                          (formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                          (p':form)))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_RIGHT_FORALL_FV; PRENEX_RIGHT_FORALL_LANGUAGE]),4,7,10,16,15,32;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form))) /\
                (FV:form->num->bool)
                ((!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form))))
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form)))) =
                (FV:form->num->bool)
                ((p:form) --> (!! :num->form->form) (x:num) (p':form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form))))
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                 (p':form)))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (!! :num->form->form) (x:num) (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form))))
                         ((Prenex_right:form->form->form) (p:form)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                         (p':form)))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) -->
                          (!! :num->form->form) (x:num) (p':form))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PRENEX_RIGHT_FORALL; PRENEX_RIGHT_EXISTS]),4,7,10,16,15,33;
                (prenex:form->bool)
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form))) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (p':form)))) /\
                (FV:form->num->bool)
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form))) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (p':form)))) =
                (FV:form->num->bool)
                ((p:form) --> (!! :num->form->form) (x:num) (p':form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool) (p:form) UNION
                       (FV:form->num->bool)
                       ((!! :num->form->form) (x:num) (p':form))) in
                  (!! :num->form->form) (y:num)
                  ((Prenex_right:form->form->form) (p:form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (p':form))))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (!! :num->form->form) (x:num) (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (let (y:num) =
                              (VARIANT:(num->bool)->num)
                              ((FV:form->num->bool) (p:form) UNION
                               (FV:form->num->bool)
                               ((!! :num->form->form) (x:num)
                               (p':form))) in
                          (!! :num->form->form) (y:num)
                          ((Prenex_right:form->form->form) (p:form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),(V:num->term) (y:num))
                           (V:num->term))
                          (p':form)))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) -->
                          (!! :num->form->form) (x:num) (p':form))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; PRENEX]),4,7,10,16,15,34;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form) (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_right:form->form->form) (p:form) (q:form)) =
                (FV:form->num->bool) ((p:form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_right:form->form->form) (p:form) (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_right:form->form->form) (p:form)
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) --> (q:form))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_RIGHT]),4,7,10,16,15,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,7,10,16,15,36;
              !(x:num) (p':form).
                  (prenex:form->bool) (p':form)
                  ==> (q:form) =
                      (?? :num->form->form) (x:num) (p':form)
                  ==> (prenex:form->bool)
                      ((Prenex_right:form->form->form) (p:form)
                      (q:form)) /\
                      (FV:form->num->bool)
                      ((Prenex_right:form->form->form) (p:form)
                      (q:form)) =
                      (FV:form->num->bool) ((p:form) --> (q:form)) /\
                      (language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(Prenex_right:form->form->form) (p:form)
                       (q:form)} =
                      (language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {((p:form) --> (q:form))} /\
                      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                           (v:num->A).
                           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                             {})
                           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (v:num->A)
                               ((Prenex_right:form->form->form)
                                (p:form)
                               (q:form)) =
                               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (v:num->A)
                               ((p:form) --> (q:form))) [37]
              proof
                let x be num;
                let p' be form;
                assume (prenex:form->bool) (p':form) [38];
                assume (q:form) =
                       (?? :num->form->form) (x:num) (p':form) [39];
                (prenex:form->bool) (p':form)
                ==> (q:form) = (?? :num->form->form) (x:num) (p':form)
                ==> (size:form->num) (q:form) = (n:num)
                ==> (!(m:num) (q:form).
                         (m:num) < (n:num) /\
                         (prenex:form->bool) (q:form) /\
                         (size:form->num) (q:form) = (m:num)
                         ==> (prenex:form->bool)
                             ((Prenex_right:form->form->form) (p:form)
                             (q:form)) /\
                             (FV:form->num->bool)
                             ((Prenex_right:form->form->form) (p:form)
                             (q:form)) =
                             (FV:form->num->bool)
                             ((p:form) --> (q:form)) /\
                             (language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(Prenex_right:form->form->form) (p:form)
                              (q:form)} =
                             (language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {((p:form) --> (q:form))} /\
                             (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                  (v:num->A).
                                  ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                    {})
                                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      (v:num->A)
                                      ((Prenex_right:form->form->form)
                                       (p:form)
                                      (q:form)) =
                                      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      (v:num->A)
                                      ((p:form) --> (q:form))))
                ==> (prenex:form->bool)
                    ((Prenex_right:form->form->form) (p:form)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),
                       (V:num->term)
                       ((VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((?? :num->form->form) (x:num) (p':form)))))
                     (V:num->term))
                    (p':form))) /\
                    (FV:form->num->bool)
                    ((Prenex_right:form->form->form) (p:form)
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
                    (FV:form->num->bool)
                    ((p:form) -->
                     (formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),
                       (V:num->term)
                       ((VARIANT:(num->bool)->num)
                       ((FV:form->num->bool) (p:form) UNION
                        (FV:form->num->bool)
                        ((?? :num->form->form) (x:num) (p':form)))))
                     (V:num->term))
                     (p':form)) /\
                    (language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(Prenex_right:form->form->form) (p:form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (p':form)))))
                      (V:num->term))
                     (p':form))} =
                    (language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {((p:form) -->
                      (formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool) (p:form) UNION
                         (FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (p':form)))))
                      (V:num->term))
                      (p':form))} /\
                    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                         (v:num->A).
                         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                           {})
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             ((Prenex_right:form->form->form) (p:form)
                             ((formsubst:(num->term)->form->form)
                              ((valmod:num#term->(num->term)->num->term)
                               ((x:num),
                                (V:num->term)
                                ((VARIANT:(num->bool)->num)
                                ((FV:form->num->bool) (p:form) UNION
                                 (FV:form->num->bool)
                                 ((?? :num->form->form) (x:num)
                                 (p':form)))))
                              (V:num->term))
                             (p':form))) =
                             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             ((p:form) -->
                              (formsubst:(num->term)->form->form)
                              ((valmod:num#term->(num->term)->num->term)
                               ((x:num),
                                (V:num->term)
                                ((VARIANT:(num->bool)->num)
                                ((FV:form->num->bool) (p:form) UNION
                                 (FV:form->num->bool)
                                 ((?? :num->form->form) (x:num)
                                 (p':form)))))
                              (V:num->term))
                              (p':form))) [40]
                proof
                  assume (prenex:form->bool) (p':form) [41];
                  assume (q:form) =
                         (?? :num->form->form) (x:num) (p':form) [42];
                  assume (size:form->num) (q:form) = (n:num) [43];
                  assume !(m:num) (q:form).
                             (m:num) < (n:num) /\
                             (prenex:form->bool) (q:form) /\
                             (size:form->num) (q:form) = (m:num)
                             ==> (prenex:form->bool)
                                 ((Prenex_right:form->form->form)
                                  (p:form)
                                 (q:form)) /\
                                 (FV:form->num->bool)
                                 ((Prenex_right:form->form->form)
                                  (p:form)
                                 (q:form)) =
                                 (FV:form->num->bool)
                                 ((p:form) --> (q:form)) /\
                                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(Prenex_right:form->form->form)
                                  (p:form)
                                  (q:form)} =
                                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {((p:form) --> (q:form))} /\
                                 (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                      (v:num->A).
                                      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                        {})
                                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          (v:num->A)
                                          ((Prenex_right:form->form->form)
                                           (p:form)
                                          (q:form)) =
                                          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          (v:num->A)
                                          ((p:form) --> (q:form))) [44];
                  (prenex:form->bool) (p':form)
                  ==> (q:form) =
                      (?? :num->form->form) (x:num) (p':form)
                  ==> (!(m:num) (q':form).
                           (m:num) < (size:form->num) (q:form) /\
                           (prenex:form->bool) (q':form) /\
                           (size:form->num) (q':form) = (m:num)
                           ==> (prenex:form->bool)
                               ((Prenex_right:form->form->form)
                                (p:form)
                               (q':form)) /\
                               (FV:form->num->bool)
                               ((Prenex_right:form->form->form)
                                (p:form)
                               (q':form)) =
                               (FV:form->num->bool)
                               ((p:form) --> (q':form)) /\
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(Prenex_right:form->form->form)
                                (p:form)
                                (q':form)} =
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {((p:form) --> (q':form))} /\
                               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                    (v:num->A).
                                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                      {})
                                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((Prenex_right:form->form->form)
                                         (p:form)
                                        (q':form)) =
                                        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((p:form) --> (q':form))))
                  ==> (size:form->num) (p':form) <
                      (size:form->num) (q:form) /\
                      (prenex:form->bool) (p':form) [45]
                  proof
                    assume (prenex:form->bool) (p':form) [46];
                    assume (q:form) =
                           (?? :num->form->form) (x:num) (p':form) [47];
                    assume !(m:num) (q':form).
                               (m:num) < (size:form->num) (q:form) /\
                               (prenex:form->bool) (q':form) /\
                               (size:form->num) (q':form) = (m:num)
                               ==> (prenex:form->bool)
                                   ((Prenex_right:form->form->form)
                                    (p:form)
                                   (q':form)) /\
                                   (FV:form->num->bool)
                                   ((Prenex_right:form->form->form)
                                    (p:form)
                                   (q':form)) =
                                   (FV:form->num->bool)
                                   ((p:form) --> (q':form)) /\
                                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(Prenex_right:form->form->form)
                                    (p:form)
                                    (q':form)} =
                                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {((p:form) --> (q':form))} /\
                                   (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                        (v:num->A).
                                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                          {})
                                        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            (v:num->A)
                                            ((Prenex_right:form->form->form)
                                             (p:form)
                                            (q':form)) =
                                            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            (v:num->A)
                                            ((p:form) --> (q':form))) [48];
                    (size:form->num) (p':form) <
                    3 + (size:form->num) (p':form) [49]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,48,47,46;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE]),4,48,47,46,49;
                  (size:form->num) (q:form) = (n:num)
                  ==> (size:form->num) (p':form) < (n:num) /\
                      (prenex:form->bool) (p':form) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,44,42,41,45;
                  (size:form->num) (p':form) < (n:num) /\
                  (prenex:form->bool) (p':form) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "size q = n")),4,44,43,42,41,50;
                  (size:form->num) (p':form) < (n:num) /\
                  (prenex:form->bool)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form)))))
                   (V:num->term))
                  (p':form)) /\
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
                  (p':form)) =
                  (size:form->num) (p':form) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_FORMSUBST; SIZE_FORMSUBST]),4,44,43,42,41,51;
                  ?(m:num).
                      (m:num) < (n:num) /\
                      (prenex:form->bool)
                      ((formsubst:(num->term)->form->form)
                       ((valmod:num#term->(num->term)->num->term)
                        ((x:num),
                         (V:num->term)
                         ((VARIANT:(num->bool)->num)
                         ((FV:form->num->bool) (p:form) UNION
                          (FV:form->num->bool)
                          ((?? :num->form->form) (x:num) (p':form)))))
                       (V:num->term))
                      (p':form)) /\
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
                      (p':form)) =
                      (m:num) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "size p'")),4,44,43,42,41,52;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,44,43,42,41,53;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form))) /\
                (FV:form->num->bool)
                ((Prenex_right:form->form->form) (p:form)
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
                (FV:form->num->bool)
                ((p:form) -->
                 (formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                 (p':form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                 (p':form))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) -->
                  (formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                  (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_right:form->form->form) (p:form)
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
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) -->
                          (formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                          (p':form))) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),4,7,10,39,38,40;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form))) /\
                (FV:form->num->bool)
                ((?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))))
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form)))) =
                (FV:form->num->bool)
                ((?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))))
                ((p:form) -->
                 (formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                 (p':form))) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))))
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                 (p':form)))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))))
                 ((p:form) -->
                  (formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                  (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form))))
                         ((Prenex_right:form->form->form) (p:form)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                         (p':form)))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form))))
                         ((p:form) -->
                          (formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                          (p':form)))) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_LEMMA_EXISTS),4,7,10,39,38,54;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form))) /\
                (FV:form->num->bool)
                ((?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))))
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form)))) =
                (FV:form->num->bool)
                ((p:form) --> (?? :num->form->form) (x:num) (p':form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))))
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                 (p':form)))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (?? :num->form->form) (x:num) (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form))))
                         ((Prenex_right:form->form->form) (p:form)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                         (p':form)))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form))))
                         ((p:form) -->
                          (formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                          (p':form)))) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_RIGHT_EXISTS_FV; PRENEX_RIGHT_EXISTS_LANGUAGE]),4,7,10,39,38,55;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form))) /\
                (FV:form->num->bool)
                ((?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))))
                ((Prenex_right:form->form->form) (p:form)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool) (p:form) UNION
                    (FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)))))
                 (V:num->term))
                (p':form)))) =
                (FV:form->num->bool)
                ((p:form) --> (?? :num->form->form) (x:num) (p':form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool) (p:form) UNION
                  (FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form))))
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool) (p:form) UNION
                     (FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)))))
                  (V:num->term))
                 (p':form)))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (?? :num->form->form) (x:num) (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool) (p:form) UNION
                           (FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form))))
                         ((Prenex_right:form->form->form) (p:form)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool) (p:form) UNION
                             (FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)))))
                          (V:num->term))
                         (p':form)))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) -->
                          (?? :num->form->form) (x:num) (p':form))) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PRENEX_RIGHT_FORALL; PRENEX_RIGHT_EXISTS]),4,7,10,39,38,56;
                (prenex:form->bool)
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form))) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (p':form)))) /\
                (FV:form->num->bool)
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool) (p:form) UNION
                      (FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form))) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_right:form->form->form) (p:form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),(V:num->term) (y:num))
                  (V:num->term))
                 (p':form)))) =
                (FV:form->num->bool)
                ((p:form) --> (?? :num->form->form) (x:num) (p':form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool) (p:form) UNION
                       (FV:form->num->bool)
                       ((?? :num->form->form) (x:num) (p':form))) in
                  (?? :num->form->form) (y:num)
                  ((Prenex_right:form->form->form) (p:form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (p':form))))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (?? :num->form->form) (x:num) (p':form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (let (y:num) =
                              (VARIANT:(num->bool)->num)
                              ((FV:form->num->bool) (p:form) UNION
                               (FV:form->num->bool)
                               ((?? :num->form->form) (x:num)
                               (p':form))) in
                          (?? :num->form->form) (y:num)
                          ((Prenex_right:form->form->form) (p:form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),(V:num->term) (y:num))
                           (V:num->term))
                          (p':form)))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) -->
                          (?? :num->form->form) (x:num) (p':form))) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; PRENEX]),4,7,10,39,38,57;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form) (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_right:form->form->form) (p:form) (q:form)) =
                (FV:form->num->bool) ((p:form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_right:form->form->form) (p:form) (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_right:form->form->form) (p:form)
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) --> (q:form))) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_RIGHT]),4,7,10,39,38,58;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,7,10,39,38,59;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [prenex_CASES]))),4,7,11,10,12,14,37;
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
  ("@binding:Logic/prenex.ml:614:4:PRENEX_LEFT_THM:0", {miz|!(p:form) (q:form).
    (prenex:form->bool) (p:form) /\ (prenex:form->bool) (q:form)
    ==> (prenex:form->bool)
        ((Prenex_left:form->form->form) (p:form) (q:form)) /\
        (FV:form->num->bool)
        ((Prenex_left:form->form->form) (p:form) (q:form)) =
        (FV:form->num->bool) ((p:form) --> (q:form)) /\
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(Prenex_left:form->form->form) (p:form) (q:form)} =
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {((p:form) --> (q:form))} /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
             (v:num->A).
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {})
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((Prenex_left:form->form->form) (p:form) (q:form)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((p:form) --> (q:form))) [1]
proof
  !(q:form).
      (prenex:form->bool) (q:form)
      ==> (!(n:num) (p:form).
               (prenex:form->bool) (p:form) /\
               (size:form->num) (p:form) = (n:num)
               ==> (prenex:form->bool)
                   ((Prenex_left:form->form->form) (p:form) (q:form)) /\
                   (FV:form->num->bool)
                   ((Prenex_left:form->form->form) (p:form) (q:form)) =
                   (FV:form->num->bool) ((p:form) --> (q:form)) /\
                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(Prenex_left:form->form->form) (p:form) (q:form)} =
                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {((p:form) --> (q:form))} /\
                   (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                        (v:num->A).
                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                          {})
                        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (v:num->A)
                            ((Prenex_left:form->form->form) (p:form)
                            (q:form)) =
                            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (v:num->A)
                            ((p:form) --> (q:form)))) [2]
  proof
    let q be form;
    (prenex:form->bool) (q:form)
    ==> (!(n:num) (p:form).
             (prenex:form->bool) (p:form) /\
             (size:form->num) (p:form) = (n:num)
             ==> (prenex:form->bool)
                 ((Prenex_left:form->form->form) (p:form) (q:form)) /\
                 (FV:form->num->bool)
                 ((Prenex_left:form->form->form) (p:form) (q:form)) =
                 (FV:form->num->bool) ((p:form) --> (q:form)) /\
                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(Prenex_left:form->form->form) (p:form) (q:form)} =
                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {((p:form) --> (q:form))} /\
                 (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                      (v:num->A).
                      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                        {})
                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (v:num->A)
                          ((Prenex_left:form->form->form) (p:form)
                          (q:form)) =
                          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (v:num->A)
                          ((p:form) --> (q:form)))) [3]
    proof
      assume (prenex:form->bool) (q:form) [4];
      !(n:num).
          (!(m:num).
               (m:num) < (n:num)
               ==> (!(p:form).
                        (prenex:form->bool) (p:form) /\
                        (size:form->num) (p:form) = (m:num)
                        ==> (prenex:form->bool)
                            ((Prenex_left:form->form->form) (p:form)
                            (q:form)) /\
                            (FV:form->num->bool)
                            ((Prenex_left:form->form->form) (p:form)
                            (q:form)) =
                            (FV:form->num->bool)
                            ((p:form) --> (q:form)) /\
                            (language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(Prenex_left:form->form->form) (p:form)
                             (q:form)} =
                            (language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {((p:form) --> (q:form))} /\
                            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                 (v:num->A).
                                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                   {})
                                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     (v:num->A)
                                     ((Prenex_left:form->form->form)
                                      (p:form)
                                     (q:form)) =
                                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     (v:num->A)
                                     ((p:form) --> (q:form)))))
          ==> (!(p:form).
                   (prenex:form->bool) (p:form) /\
                   (size:form->num) (p:form) = (n:num)
                   ==> (prenex:form->bool)
                       ((Prenex_left:form->form->form) (p:form)
                       (q:form)) /\
                       (FV:form->num->bool)
                       ((Prenex_left:form->form->form) (p:form)
                       (q:form)) =
                       (FV:form->num->bool) ((p:form) --> (q:form)) /\
                       (language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(Prenex_left:form->form->form) (p:form)
                        (q:form)} =
                       (language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {((p:form) --> (q:form))} /\
                       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                            (v:num->A).
                            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                              {})
                            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                (v:num->A)
                                ((Prenex_left:form->form->form)
                                 (p:form)
                                (q:form)) =
                                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                (v:num->A)
                                ((p:form) --> (q:form)))) [5]
      proof
        let n be num;
        (!(m:num).
             (m:num) < (n:num)
             ==> (!(p:form).
                      (prenex:form->bool) (p:form) /\
                      (size:form->num) (p:form) = (m:num)
                      ==> (prenex:form->bool)
                          ((Prenex_left:form->form->form) (p:form)
                          (q:form)) /\
                          (FV:form->num->bool)
                          ((Prenex_left:form->form->form) (p:form)
                          (q:form)) =
                          (FV:form->num->bool) ((p:form) --> (q:form)) /\
                          (language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(Prenex_left:form->form->form) (p:form)
                           (q:form)} =
                          (language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {((p:form) --> (q:form))} /\
                          (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                               (v:num->A).
                               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                 {})
                               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                   (v:num->A)
                                   ((Prenex_left:form->form->form)
                                    (p:form)
                                   (q:form)) =
                                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                   (v:num->A)
                                   ((p:form) --> (q:form)))))
        ==> (!(p:form).
                 (prenex:form->bool) (p:form) /\
                 (size:form->num) (p:form) = (n:num)
                 ==> (prenex:form->bool)
                     ((Prenex_left:form->form->form) (p:form) (q:form)) /\
                     (FV:form->num->bool)
                     ((Prenex_left:form->form->form) (p:form) (q:form)) =
                     (FV:form->num->bool) ((p:form) --> (q:form)) /\
                     (language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {(Prenex_left:form->form->form) (p:form) (q:form)} =
                     (language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {((p:form) --> (q:form))} /\
                     (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                          (v:num->A).
                          ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                            {})
                          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (v:num->A)
                              ((Prenex_left:form->form->form) (p:form)
                              (q:form)) =
                              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (v:num->A)
                              ((p:form) --> (q:form)))) [6]
        proof
          assume !(m:num).
                     (m:num) < (n:num)
                     ==> (!(p:form).
                              (prenex:form->bool) (p:form) /\
                              (size:form->num) (p:form) = (m:num)
                              ==> (prenex:form->bool)
                                  ((Prenex_left:form->form->form)
                                   (p:form)
                                  (q:form)) /\
                                  (FV:form->num->bool)
                                  ((Prenex_left:form->form->form)
                                   (p:form)
                                  (q:form)) =
                                  (FV:form->num->bool)
                                  ((p:form) --> (q:form)) /\
                                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {(Prenex_left:form->form->form)
                                   (p:form)
                                   (q:form)} =
                                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {((p:form) --> (q:form))} /\
                                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                       (v:num->A).
                                       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                         {})
                                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                           (v:num->A)
                                           ((Prenex_left:form->form->form)
                                            (p:form)
                                           (q:form)) =
                                           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                           (v:num->A)
                                           ((p:form) --> (q:form)))) [7];
          !(p:form).
              (prenex:form->bool) (p:form) /\
              (size:form->num) (p:form) = (n:num)
              ==> (prenex:form->bool)
                  ((Prenex_left:form->form->form) (p:form) (q:form)) /\
                  (FV:form->num->bool)
                  ((Prenex_left:form->form->form) (p:form) (q:form)) =
                  (FV:form->num->bool) ((p:form) --> (q:form)) /\
                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(Prenex_left:form->form->form) (p:form) (q:form)} =
                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {((p:form) --> (q:form))} /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                         {})
                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((Prenex_left:form->form->form) (p:form)
                           (q:form)) =
                           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((p:form) --> (q:form))) [8]
          proof
            let p be form;
            (size:form->num) (p:form) = (n:num)
            ==> (prenex:form->bool) (p:form)
            ==> (prenex:form->bool)
                ((Prenex_left:form->form->form) (p:form) (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_left:form->form->form) (p:form) (q:form)) =
                (FV:form->num->bool) ((p:form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_left:form->form->form) (p:form) (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_left:form->form->form) (p:form)
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) --> (q:form))) [9]
            proof
              assume (size:form->num) (p:form) = (n:num) [10];
              assume (prenex:form->bool) (p:form) [11];
              (qfree:form->bool) (p:form)
              ==> (prenex:form->bool)
                  ((Prenex_left:form->form->form) (p:form) (q:form)) /\
                  (FV:form->num->bool)
                  ((Prenex_left:form->form->form) (p:form) (q:form)) =
                  (FV:form->num->bool) ((p:form) --> (q:form)) /\
                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(Prenex_left:form->form->form) (p:form) (q:form)} =
                  (language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {((p:form) --> (q:form))} /\
                  (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                       (v:num->A).
                       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                         {})
                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((Prenex_left:form->form->form) (p:form)
                           (q:form)) =
                           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((p:form) --> (q:form))) [12]
              proof
                assume (qfree:form->bool) (p:form) [13];
                (qfree:form->bool) (p:form) /\
                (prenex:form->bool) (q:form) [14]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,7,10,13;
                (prenex:form->bool)
                ((Prenex_right:form->form->form) (p:form) (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_right:form->form->form) (p:form) (q:form)) =
                (FV:form->num->bool) ((p:form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_right:form->form->form) (p:form) (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_right:form->form->form) (p:form)
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) --> (q:form))) [15]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_RIGHT_THM),4,7,10,13,14;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRENEX_LEFT; PRENEX]),4,7,10,13,15;
              !(x:num) (p':form).
                  (prenex:form->bool) (p':form)
                  ==> (p:form) =
                      (!! :num->form->form) (x:num) (p':form)
                  ==> (prenex:form->bool)
                      ((Prenex_left:form->form->form) (p:form)
                      (q:form)) /\
                      (FV:form->num->bool)
                      ((Prenex_left:form->form->form) (p:form)
                      (q:form)) =
                      (FV:form->num->bool) ((p:form) --> (q:form)) /\
                      (language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(Prenex_left:form->form->form) (p:form) (q:form)} =
                      (language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {((p:form) --> (q:form))} /\
                      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                           (v:num->A).
                           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                             {})
                           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (v:num->A)
                               ((Prenex_left:form->form->form) (p:form)
                               (q:form)) =
                               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (v:num->A)
                               ((p:form) --> (q:form))) [16]
              proof
                let x be num;
                let p' be form;
                assume (prenex:form->bool) (p':form) [17];
                assume (p:form) =
                       (!! :num->form->form) (x:num) (p':form) [18];
                (prenex:form->bool) (p':form)
                ==> (p:form) = (!! :num->form->form) (x:num) (p':form)
                ==> (size:form->num) (p:form) = (n:num)
                ==> (!(m:num) (p:form).
                         (m:num) < (n:num) /\
                         (prenex:form->bool) (p:form) /\
                         (size:form->num) (p:form) = (m:num)
                         ==> (prenex:form->bool)
                             ((Prenex_left:form->form->form) (p:form)
                             (q:form)) /\
                             (FV:form->num->bool)
                             ((Prenex_left:form->form->form) (p:form)
                             (q:form)) =
                             (FV:form->num->bool)
                             ((p:form) --> (q:form)) /\
                             (language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(Prenex_left:form->form->form) (p:form)
                              (q:form)} =
                             (language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {((p:form) --> (q:form))} /\
                             (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                  (v:num->A).
                                  ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                    {})
                                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      (v:num->A)
                                      ((Prenex_left:form->form->form)
                                       (p:form)
                                      (q:form)) =
                                      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      (v:num->A)
                                      ((p:form) --> (q:form))))
                ==> (prenex:form->bool)
                    ((Prenex_left:form->form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (p':form)) UNION
                         (FV:form->num->bool) (q:form))))
                      (V:num->term))
                     (p':form))
                    (q:form)) /\
                    (FV:form->num->bool)
                    ((Prenex_left:form->form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (p':form)) UNION
                         (FV:form->num->bool) (q:form))))
                      (V:num->term))
                     (p':form))
                    (q:form)) =
                    (FV:form->num->bool)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),
                       (V:num->term)
                       ((VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                        ((!! :num->form->form) (x:num) (p':form)) UNION
                        (FV:form->num->bool) (q:form))))
                     (V:num->term))
                     (p':form) -->
                     (q:form)) /\
                    (language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(Prenex_left:form->form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (p':form)) UNION
                         (FV:form->num->bool) (q:form))))
                      (V:num->term))
                     (p':form))
                     (q:form)} =
                    (language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((!! :num->form->form) (x:num) (p':form)) UNION
                         (FV:form->num->bool) (q:form))))
                      (V:num->term))
                      (p':form) -->
                      (q:form))} /\
                    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                         (v:num->A).
                         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                           {})
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             ((Prenex_left:form->form->form)
                              ((formsubst:(num->term)->form->form)
                               ((valmod:num#term->(num->term)->num->term)
                                ((x:num),
                                 (V:num->term)
                                 ((VARIANT:(num->bool)->num)
                                 ((FV:form->num->bool)
                                  ((!! :num->form->form) (x:num)
                                  (p':form)) UNION
                                  (FV:form->num->bool) (q:form))))
                               (V:num->term))
                              (p':form))
                             (q:form)) =
                             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             ((formsubst:(num->term)->form->form)
                              ((valmod:num#term->(num->term)->num->term)
                               ((x:num),
                                (V:num->term)
                                ((VARIANT:(num->bool)->num)
                                ((FV:form->num->bool)
                                 ((!! :num->form->form) (x:num)
                                 (p':form)) UNION
                                 (FV:form->num->bool) (q:form))))
                              (V:num->term))
                              (p':form) -->
                              (q:form))) [19]
                proof
                  assume (prenex:form->bool) (p':form) [20];
                  assume (p:form) =
                         (!! :num->form->form) (x:num) (p':form) [21];
                  assume (size:form->num) (p:form) = (n:num) [22];
                  assume !(m:num) (p:form).
                             (m:num) < (n:num) /\
                             (prenex:form->bool) (p:form) /\
                             (size:form->num) (p:form) = (m:num)
                             ==> (prenex:form->bool)
                                 ((Prenex_left:form->form->form)
                                  (p:form)
                                 (q:form)) /\
                                 (FV:form->num->bool)
                                 ((Prenex_left:form->form->form)
                                  (p:form)
                                 (q:form)) =
                                 (FV:form->num->bool)
                                 ((p:form) --> (q:form)) /\
                                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(Prenex_left:form->form->form)
                                  (p:form)
                                  (q:form)} =
                                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {((p:form) --> (q:form))} /\
                                 (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                      (v:num->A).
                                      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                        {})
                                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          (v:num->A)
                                          ((Prenex_left:form->form->form)
                                           (p:form)
                                          (q:form)) =
                                          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          (v:num->A)
                                          ((p:form) --> (q:form))) [23];
                  (prenex:form->bool) (p':form)
                  ==> (p:form) =
                      (!! :num->form->form) (x:num) (p':form)
                  ==> (!(m:num) (p':form).
                           (m:num) < (size:form->num) (p:form) /\
                           (prenex:form->bool) (p':form) /\
                           (size:form->num) (p':form) = (m:num)
                           ==> (prenex:form->bool)
                               ((Prenex_left:form->form->form)
                                (p':form)
                               (q:form)) /\
                               (FV:form->num->bool)
                               ((Prenex_left:form->form->form)
                                (p':form)
                               (q:form)) =
                               (FV:form->num->bool)
                               ((p':form) --> (q:form)) /\
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(Prenex_left:form->form->form)
                                (p':form)
                                (q:form)} =
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {((p':form) --> (q:form))} /\
                               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                    (v:num->A).
                                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                      {})
                                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((Prenex_left:form->form->form)
                                         (p':form)
                                        (q:form)) =
                                        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((p':form) --> (q:form))))
                  ==> (size:form->num) (p':form) <
                      (size:form->num) (p:form) /\
                      (prenex:form->bool) (p':form) [24]
                  proof
                    assume (prenex:form->bool) (p':form) [25];
                    assume (p:form) =
                           (!! :num->form->form) (x:num) (p':form) [26];
                    assume !(m:num) (p':form).
                               (m:num) < (size:form->num) (p:form) /\
                               (prenex:form->bool) (p':form) /\
                               (size:form->num) (p':form) = (m:num)
                               ==> (prenex:form->bool)
                                   ((Prenex_left:form->form->form)
                                    (p':form)
                                   (q:form)) /\
                                   (FV:form->num->bool)
                                   ((Prenex_left:form->form->form)
                                    (p':form)
                                   (q:form)) =
                                   (FV:form->num->bool)
                                   ((p':form) --> (q:form)) /\
                                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(Prenex_left:form->form->form)
                                    (p':form)
                                    (q:form)} =
                                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {((p':form) --> (q:form))} /\
                                   (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                        (v:num->A).
                                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                          {})
                                        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            (v:num->A)
                                            ((Prenex_left:form->form->form)
                                             (p':form)
                                            (q:form)) =
                                            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            (v:num->A)
                                            ((p':form) --> (q:form))) [27];
                    (size:form->num) (p':form) <
                    1 + (size:form->num) (p':form) [28]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,27,26,25;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE]),4,27,26,25,28;
                  (size:form->num) (p:form) = (n:num)
                  ==> (size:form->num) (p':form) < (n:num) /\
                      (prenex:form->bool) (p':form) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,23,21,20,24;
                  (size:form->num) (p':form) < (n:num) /\
                  (prenex:form->bool) (p':form) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "size p = n")),4,23,22,21,20,29;
                  (size:form->num) (p':form) < (n:num) /\
                  (prenex:form->bool)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form)) /\
                  (size:form->num)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form)) =
                  (size:form->num) (p':form) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_FORMSUBST; SIZE_FORMSUBST]),4,23,22,21,20,30;
                  ?(m:num).
                      (m:num) < (n:num) /\
                      (prenex:form->bool)
                      ((formsubst:(num->term)->form->form)
                       ((valmod:num#term->(num->term)->num->term)
                        ((x:num),
                         (V:num->term)
                         ((VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((!! :num->form->form) (x:num) (p':form)) UNION
                          (FV:form->num->bool) (q:form))))
                       (V:num->term))
                      (p':form)) /\
                      (size:form->num)
                      ((formsubst:(num->term)->form->form)
                       ((valmod:num#term->(num->term)->num->term)
                        ((x:num),
                         (V:num->term)
                         ((VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((!! :num->form->form) (x:num) (p':form)) UNION
                          (FV:form->num->bool) (q:form))))
                       (V:num->term))
                      (p':form)) =
                      (m:num) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "size p'")),4,23,22,21,20,31;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,23,22,21,20,32;
                (prenex:form->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) =
                (FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)) UNION
                    (FV:form->num->bool) (q:form))))
                 (V:num->term))
                 (p':form) -->
                 (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                 (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                  (p':form) -->
                  (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_left:form->form->form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),
                             (V:num->term)
                             ((VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                              ((!! :num->form->form) (x:num) (p':form)) UNION
                              (FV:form->num->bool) (q:form))))
                           (V:num->term))
                          (p':form))
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)) UNION
                             (FV:form->num->bool) (q:form))))
                          (V:num->term))
                          (p':form) -->
                          (q:form))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),4,7,10,18,17,19;
                (prenex:form->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) /\
                (FV:form->num->bool)
                ((?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form))) =
                (FV:form->num->bool)
                ((?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool)
                    ((!! :num->form->form) (x:num) (p':form)) UNION
                    (FV:form->num->bool) (q:form))))
                 (V:num->term))
                 (p':form) -->
                 (q:form))) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form))
                 (q:form))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                  (p':form) -->
                  (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((Prenex_left:form->form->form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),
                             (V:num->term)
                             ((VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                              ((!! :num->form->form) (x:num) (p':form)) UNION
                              (FV:form->num->bool) (q:form))))
                           (V:num->term))
                          (p':form))
                         (q:form))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)) UNION
                             (FV:form->num->bool) (q:form))))
                          (V:num->term))
                          (p':form) -->
                          (q:form)))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_LEMMA_EXISTS),4,7,10,18,17,33;
                (prenex:form->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) /\
                (FV:form->num->bool)
                ((?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form))) =
                (FV:form->num->bool)
                ((!! :num->form->form) (x:num) (p':form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form))
                 (q:form))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((!! :num->form->form) (x:num) (p':form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((Prenex_left:form->form->form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),
                             (V:num->term)
                             ((VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                              ((!! :num->form->form) (x:num) (p':form)) UNION
                              (FV:form->num->bool) (q:form))))
                           (V:num->term))
                          (p':form))
                         (q:form))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool)
                             ((!! :num->form->form) (x:num) (p':form)) UNION
                             (FV:form->num->bool) (q:form))))
                          (V:num->term))
                          (p':form) -->
                          (q:form)))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_LEFT_FORALL_FV; PRENEX_LEFT_FORALL_LANGUAGE]),4,7,10,18,17,34;
                (prenex:form->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) /\
                (FV:form->num->bool)
                ((?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((!! :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form))) =
                (FV:form->num->bool)
                ((!! :num->form->form) (x:num) (p':form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(?? :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((!! :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form))
                 (q:form))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((!! :num->form->form) (x:num) (p':form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((!! :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((Prenex_left:form->form->form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),
                             (V:num->term)
                             ((VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                              ((!! :num->form->form) (x:num) (p':form)) UNION
                              (FV:form->num->bool) (q:form))))
                           (V:num->term))
                          (p':form))
                         (q:form))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form) (x:num) (p':form) -->
                          (q:form))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PRENEX_LEFT_FORALL; PRENEX_LEFT_EXISTS]),4,7,10,18,17,35;
                (prenex:form->bool)
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form)) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (p':form))
                 (q:form))) /\
                (FV:form->num->bool)
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((!! :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form)) in
                 (?? :num->form->form) (y:num)
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (p':form))
                 (q:form))) =
                (FV:form->num->bool)
                ((!! :num->form->form) (x:num) (p':form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool)
                       ((!! :num->form->form) (x:num) (p':form)) UNION
                       (FV:form->num->bool) (q:form)) in
                  (?? :num->form->form) (y:num)
                  ((Prenex_left:form->form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                    (V:num->term))
                   (p':form))
                  (q:form)))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((!! :num->form->form) (x:num) (p':form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (let (y:num) =
                              (VARIANT:(num->bool)->num)
                              ((FV:form->num->bool)
                               ((!! :num->form->form) (x:num)
                               (p':form)) UNION
                               (FV:form->num->bool) (q:form)) in
                          (?? :num->form->form) (y:num)
                          ((Prenex_left:form->form->form)
                           ((formsubst:(num->term)->form->form)
                            ((valmod:num#term->(num->term)->num->term)
                             ((x:num),(V:num->term) (y:num))
                            (V:num->term))
                           (p':form))
                          (q:form))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form) (x:num) (p':form) -->
                          (q:form))) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; PRENEX]),4,7,10,18,17,36;
                (prenex:form->bool)
                ((Prenex_left:form->form->form) (p:form) (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_left:form->form->form) (p:form) (q:form)) =
                (FV:form->num->bool) ((p:form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_left:form->form->form) (p:form) (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_left:form->form->form) (p:form)
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) --> (q:form))) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_LEFT]),4,7,10,18,17,37;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,7,10,18,17,38;
              !(x:num) (p':form).
                  (prenex:form->bool) (p':form)
                  ==> (p:form) =
                      (?? :num->form->form) (x:num) (p':form)
                  ==> (prenex:form->bool)
                      ((Prenex_left:form->form->form) (p:form)
                      (q:form)) /\
                      (FV:form->num->bool)
                      ((Prenex_left:form->form->form) (p:form)
                      (q:form)) =
                      (FV:form->num->bool) ((p:form) --> (q:form)) /\
                      (language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(Prenex_left:form->form->form) (p:form) (q:form)} =
                      (language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {((p:form) --> (q:form))} /\
                      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                           (v:num->A).
                           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                             {})
                           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (v:num->A)
                               ((Prenex_left:form->form->form) (p:form)
                               (q:form)) =
                               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (v:num->A)
                               ((p:form) --> (q:form))) [39]
              proof
                let x be num;
                let p' be form;
                assume (prenex:form->bool) (p':form) [40];
                assume (p:form) =
                       (?? :num->form->form) (x:num) (p':form) [41];
                (prenex:form->bool) (p':form)
                ==> (p:form) = (?? :num->form->form) (x:num) (p':form)
                ==> (size:form->num) (p:form) = (n:num)
                ==> (!(m:num) (p:form).
                         (m:num) < (n:num) /\
                         (prenex:form->bool) (p:form) /\
                         (size:form->num) (p:form) = (m:num)
                         ==> (prenex:form->bool)
                             ((Prenex_left:form->form->form) (p:form)
                             (q:form)) /\
                             (FV:form->num->bool)
                             ((Prenex_left:form->form->form) (p:form)
                             (q:form)) =
                             (FV:form->num->bool)
                             ((p:form) --> (q:form)) /\
                             (language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(Prenex_left:form->form->form) (p:form)
                              (q:form)} =
                             (language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {((p:form) --> (q:form))} /\
                             (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                  (v:num->A).
                                  ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                    {})
                                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      (v:num->A)
                                      ((Prenex_left:form->form->form)
                                       (p:form)
                                      (q:form)) =
                                      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      (v:num->A)
                                      ((p:form) --> (q:form))))
                ==> (prenex:form->bool)
                    ((Prenex_left:form->form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (p':form)) UNION
                         (FV:form->num->bool) (q:form))))
                      (V:num->term))
                     (p':form))
                    (q:form)) /\
                    (FV:form->num->bool)
                    ((Prenex_left:form->form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (p':form)) UNION
                         (FV:form->num->bool) (q:form))))
                      (V:num->term))
                     (p':form))
                    (q:form)) =
                    (FV:form->num->bool)
                    ((formsubst:(num->term)->form->form)
                     ((valmod:num#term->(num->term)->num->term)
                      ((x:num),
                       (V:num->term)
                       ((VARIANT:(num->bool)->num)
                       ((FV:form->num->bool)
                        ((?? :num->form->form) (x:num) (p':form)) UNION
                        (FV:form->num->bool) (q:form))))
                     (V:num->term))
                     (p':form) -->
                     (q:form)) /\
                    (language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(Prenex_left:form->form->form)
                     ((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (p':form)) UNION
                         (FV:form->num->bool) (q:form))))
                      (V:num->term))
                     (p':form))
                     (q:form)} =
                    (language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {((formsubst:(num->term)->form->form)
                      ((valmod:num#term->(num->term)->num->term)
                       ((x:num),
                        (V:num->term)
                        ((VARIANT:(num->bool)->num)
                        ((FV:form->num->bool)
                         ((?? :num->form->form) (x:num) (p':form)) UNION
                         (FV:form->num->bool) (q:form))))
                      (V:num->term))
                      (p':form) -->
                      (q:form))} /\
                    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                         (v:num->A).
                         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                           {})
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             ((Prenex_left:form->form->form)
                              ((formsubst:(num->term)->form->form)
                               ((valmod:num#term->(num->term)->num->term)
                                ((x:num),
                                 (V:num->term)
                                 ((VARIANT:(num->bool)->num)
                                 ((FV:form->num->bool)
                                  ((?? :num->form->form) (x:num)
                                  (p':form)) UNION
                                  (FV:form->num->bool) (q:form))))
                               (V:num->term))
                              (p':form))
                             (q:form)) =
                             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             ((formsubst:(num->term)->form->form)
                              ((valmod:num#term->(num->term)->num->term)
                               ((x:num),
                                (V:num->term)
                                ((VARIANT:(num->bool)->num)
                                ((FV:form->num->bool)
                                 ((?? :num->form->form) (x:num)
                                 (p':form)) UNION
                                 (FV:form->num->bool) (q:form))))
                              (V:num->term))
                              (p':form) -->
                              (q:form))) [42]
                proof
                  assume (prenex:form->bool) (p':form) [43];
                  assume (p:form) =
                         (?? :num->form->form) (x:num) (p':form) [44];
                  assume (size:form->num) (p:form) = (n:num) [45];
                  assume !(m:num) (p:form).
                             (m:num) < (n:num) /\
                             (prenex:form->bool) (p:form) /\
                             (size:form->num) (p:form) = (m:num)
                             ==> (prenex:form->bool)
                                 ((Prenex_left:form->form->form)
                                  (p:form)
                                 (q:form)) /\
                                 (FV:form->num->bool)
                                 ((Prenex_left:form->form->form)
                                  (p:form)
                                 (q:form)) =
                                 (FV:form->num->bool)
                                 ((p:form) --> (q:form)) /\
                                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(Prenex_left:form->form->form)
                                  (p:form)
                                  (q:form)} =
                                 (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {((p:form) --> (q:form))} /\
                                 (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                      (v:num->A).
                                      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                        {})
                                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          (v:num->A)
                                          ((Prenex_left:form->form->form)
                                           (p:form)
                                          (q:form)) =
                                          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          (v:num->A)
                                          ((p:form) --> (q:form))) [46];
                  (prenex:form->bool) (p':form)
                  ==> (p:form) =
                      (?? :num->form->form) (x:num) (p':form)
                  ==> (!(m:num) (p':form).
                           (m:num) < (size:form->num) (p:form) /\
                           (prenex:form->bool) (p':form) /\
                           (size:form->num) (p':form) = (m:num)
                           ==> (prenex:form->bool)
                               ((Prenex_left:form->form->form)
                                (p':form)
                               (q:form)) /\
                               (FV:form->num->bool)
                               ((Prenex_left:form->form->form)
                                (p':form)
                               (q:form)) =
                               (FV:form->num->bool)
                               ((p':form) --> (q:form)) /\
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(Prenex_left:form->form->form)
                                (p':form)
                                (q:form)} =
                               (language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {((p':form) --> (q:form))} /\
                               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                    (v:num->A).
                                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                      {})
                                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((Prenex_left:form->form->form)
                                         (p':form)
                                        (q:form)) =
                                        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (v:num->A)
                                        ((p':form) --> (q:form))))
                  ==> (size:form->num) (p':form) <
                      (size:form->num) (p:form) /\
                      (prenex:form->bool) (p':form) [47]
                  proof
                    assume (prenex:form->bool) (p':form) [48];
                    assume (p:form) =
                           (?? :num->form->form) (x:num) (p':form) [49];
                    assume !(m:num) (p':form).
                               (m:num) < (size:form->num) (p:form) /\
                               (prenex:form->bool) (p':form) /\
                               (size:form->num) (p':form) = (m:num)
                               ==> (prenex:form->bool)
                                   ((Prenex_left:form->form->form)
                                    (p':form)
                                   (q:form)) /\
                                   (FV:form->num->bool)
                                   ((Prenex_left:form->form->form)
                                    (p':form)
                                   (q:form)) =
                                   (FV:form->num->bool)
                                   ((p':form) --> (q:form)) /\
                                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(Prenex_left:form->form->form)
                                    (p':form)
                                    (q:form)} =
                                   (language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {((p':form) --> (q:form))} /\
                                   (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                                        (v:num->A).
                                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                          {})
                                        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            (v:num->A)
                                            ((Prenex_left:form->form->form)
                                             (p':form)
                                            (q:form)) =
                                            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            (v:num->A)
                                            ((p':form) --> (q:form))) [50];
                    (size:form->num) (p':form) <
                    3 + (size:form->num) (p':form) [51]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,50,49,48;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE]),4,50,49,48,51;
                  (size:form->num) (p:form) = (n:num)
                  ==> (size:form->num) (p':form) < (n:num) /\
                      (prenex:form->bool) (p':form) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,46,44,43,47;
                  (size:form->num) (p':form) < (n:num) /\
                  (prenex:form->bool) (p':form) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "size p = n")),4,46,45,44,43,52;
                  (size:form->num) (p':form) < (n:num) /\
                  (prenex:form->bool)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form)) /\
                  (size:form->num)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form)) =
                  (size:form->num) (p':form) [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_FORMSUBST; SIZE_FORMSUBST]),4,46,45,44,43,53;
                  ?(m:num).
                      (m:num) < (n:num) /\
                      (prenex:form->bool)
                      ((formsubst:(num->term)->form->form)
                       ((valmod:num#term->(num->term)->num->term)
                        ((x:num),
                         (V:num->term)
                         ((VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((?? :num->form->form) (x:num) (p':form)) UNION
                          (FV:form->num->bool) (q:form))))
                       (V:num->term))
                      (p':form)) /\
                      (size:form->num)
                      ((formsubst:(num->term)->form->form)
                       ((valmod:num#term->(num->term)->num->term)
                        ((x:num),
                         (V:num->term)
                         ((VARIANT:(num->bool)->num)
                         ((FV:form->num->bool)
                          ((?? :num->form->form) (x:num) (p':form)) UNION
                          (FV:form->num->bool) (q:form))))
                       (V:num->term))
                      (p':form)) =
                      (m:num) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "size p'")),4,46,45,44,43,54;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,46,45,44,43,55;
                (prenex:form->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) =
                (FV:form->num->bool)
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)) UNION
                    (FV:form->num->bool) (q:form))))
                 (V:num->term))
                 (p':form) -->
                 (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                 (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                  (p':form) -->
                  (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_left:form->form->form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),
                             (V:num->term)
                             ((VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                              ((?? :num->form->form) (x:num) (p':form)) UNION
                              (FV:form->num->bool) (q:form))))
                           (V:num->term))
                          (p':form))
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)) UNION
                             (FV:form->num->bool) (q:form))))
                          (V:num->term))
                          (p':form) -->
                          (q:form))) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),4,7,10,41,40,42;
                (prenex:form->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) /\
                (FV:form->num->bool)
                ((!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form))) =
                (FV:form->num->bool)
                ((!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                ((formsubst:(num->term)->form->form)
                 ((valmod:num#term->(num->term)->num->term)
                  ((x:num),
                   (V:num->term)
                   ((VARIANT:(num->bool)->num)
                   ((FV:form->num->bool)
                    ((?? :num->form->form) (x:num) (p':form)) UNION
                    (FV:form->num->bool) (q:form))))
                 (V:num->term))
                 (p':form) -->
                 (q:form))) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form))
                 (q:form))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                  (p':form) -->
                  (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((Prenex_left:form->form->form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),
                             (V:num->term)
                             ((VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                              ((?? :num->form->form) (x:num) (p':form)) UNION
                              (FV:form->num->bool) (q:form))))
                           (V:num->term))
                          (p':form))
                         (q:form))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)) UNION
                             (FV:form->num->bool) (q:form))))
                          (V:num->term))
                          (p':form) -->
                          (q:form)))) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRENEX_LEMMA_FORALL),4,7,10,41,40,56;
                (prenex:form->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) /\
                (FV:form->num->bool)
                ((!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form))) =
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form))
                 (q:form))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((?? :num->form->form) (x:num) (p':form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((Prenex_left:form->form->form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),
                             (V:num->term)
                             ((VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                              ((?? :num->form->form) (x:num) (p':form)) UNION
                              (FV:form->num->bool) (q:form))))
                           (V:num->term))
                          (p':form))
                         (q:form))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((formsubst:(num->term)->form->form)
                          ((valmod:num#term->(num->term)->num->term)
                           ((x:num),
                            (V:num->term)
                            ((VARIANT:(num->bool)->num)
                            ((FV:form->num->bool)
                             ((?? :num->form->form) (x:num) (p':form)) UNION
                             (FV:form->num->bool) (q:form))))
                          (V:num->term))
                          (p':form) -->
                          (q:form)))) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRENEX_LEFT_EXISTS_FV; PRENEX_LEFT_EXISTS_LANGUAGE]),4,7,10,41,40,57;
                (prenex:form->bool)
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form)) /\
                (FV:form->num->bool)
                ((!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                ((Prenex_left:form->form->form)
                 ((formsubst:(num->term)->form->form)
                  ((valmod:num#term->(num->term)->num->term)
                   ((x:num),
                    (V:num->term)
                    ((VARIANT:(num->bool)->num)
                    ((FV:form->num->bool)
                     ((?? :num->form->form) (x:num) (p':form)) UNION
                     (FV:form->num->bool) (q:form))))
                  (V:num->term))
                 (p':form))
                (q:form))) =
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(!! :num->form->form)
                 ((VARIANT:(num->bool)->num)
                 ((FV:form->num->bool)
                  ((?? :num->form->form) (x:num) (p':form)) UNION
                  (FV:form->num->bool) (q:form)))
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),
                     (V:num->term)
                     ((VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form))))
                   (V:num->term))
                  (p':form))
                 (q:form))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((?? :num->form->form) (x:num) (p':form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((!! :num->form->form)
                          ((VARIANT:(num->bool)->num)
                          ((FV:form->num->bool)
                           ((?? :num->form->form) (x:num) (p':form)) UNION
                           (FV:form->num->bool) (q:form)))
                         ((Prenex_left:form->form->form)
                          ((formsubst:(num->term)->form->form)
                           ((valmod:num#term->(num->term)->num->term)
                            ((x:num),
                             (V:num->term)
                             ((VARIANT:(num->bool)->num)
                             ((FV:form->num->bool)
                              ((?? :num->form->form) (x:num) (p':form)) UNION
                              (FV:form->num->bool) (q:form))))
                           (V:num->term))
                          (p':form))
                         (q:form))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form) (x:num) (p':form) -->
                          (q:form))) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [PRENEX_LEFT_FORALL; PRENEX_LEFT_EXISTS]),4,7,10,41,40,58;
                (prenex:form->bool)
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form)) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (p':form))
                 (q:form))) /\
                (FV:form->num->bool)
                (let (y:num) =
                     (VARIANT:(num->bool)->num)
                     ((FV:form->num->bool)
                      ((?? :num->form->form) (x:num) (p':form)) UNION
                      (FV:form->num->bool) (q:form)) in
                 (!! :num->form->form) (y:num)
                 ((Prenex_left:form->form->form)
                  ((formsubst:(num->term)->form->form)
                   ((valmod:num#term->(num->term)->num->term)
                    ((x:num),(V:num->term) (y:num))
                   (V:num->term))
                  (p':form))
                 (q:form))) =
                (FV:form->num->bool)
                ((?? :num->form->form) (x:num) (p':form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(let (y:num) =
                      (VARIANT:(num->bool)->num)
                      ((FV:form->num->bool)
                       ((?? :num->form->form) (x:num) (p':form)) UNION
                       (FV:form->num->bool) (q:form)) in
                  (!! :num->form->form) (y:num)
                  ((Prenex_left:form->form->form)
                   ((formsubst:(num->term)->form->form)
                    ((valmod:num#term->(num->term)->num->term)
                     ((x:num),(V:num->term) (y:num))
                    (V:num->term))
                   (p':form))
                  (q:form)))} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((?? :num->form->form) (x:num) (p':form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (let (y:num) =
                              (VARIANT:(num->bool)->num)
                              ((FV:form->num->bool)
                               ((?? :num->form->form) (x:num)
                               (p':form)) UNION
                               (FV:form->num->bool) (q:form)) in
                          (!! :num->form->form) (y:num)
                          ((Prenex_left:form->form->form)
                           ((formsubst:(num->term)->form->form)
                            ((valmod:num#term->(num->term)->num->term)
                             ((x:num),(V:num->term) (y:num))
                            (V:num->term))
                           (p':form))
                          (q:form))) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((?? :num->form->form) (x:num) (p':form) -->
                          (q:form))) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF; PRENEX]),4,7,10,41,40,59;
                (prenex:form->bool)
                ((Prenex_left:form->form->form) (p:form) (q:form)) /\
                (FV:form->num->bool)
                ((Prenex_left:form->form->form) (p:form) (q:form)) =
                (FV:form->num->bool) ((p:form) --> (q:form)) /\
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(Prenex_left:form->form->form) (p:form) (q:form)} =
                (language:(form->bool)->(num#num->bool)#(num#num->bool))
                {((p:form) --> (q:form))} /\
                (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
                     (v:num->A).
                     ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {})
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Prenex_left:form->form->form) (p:form)
                         (q:form)) =
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((p:form) --> (q:form))) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_LEFT]),4,7,10,41,40,60;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,7,10,41,40,61;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [prenex_CASES]))),4,7,11,10,12,16,39;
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
  ("@binding:Logic/prenex.ml:651:4:PRENEX_THM:0", {miz|!(p:form).
    (prenex:form->bool) ((Prenex:form->form) (p:form)) /\
    (FV:form->num->bool) ((Prenex:form->form) (p:form)) =
    (FV:form->num->bool) (p:form) /\
    (language:(form->bool)->(num#num->bool)#(num#num->bool))
    {(Prenex:form->form) (p:form)} =
    (language:(form->bool)->(num#num->bool)#(num#num->bool)) {(p:form)} /\
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {})
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((Prenex:form->form) (p:form)) =
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form)) [1]
proof
  (!(p:form) (q:form).
       (prenex:form->bool) (p:form) /\ (prenex:form->bool) (q:form)
       ==> (prenex:form->bool)
           ((Prenex_left:form->form->form) (p:form) (q:form)) /\
           (FV:form->num->bool)
           ((Prenex_left:form->form->form) (p:form) (q:form)) =
           (FV:form->num->bool) (p:form) UNION
           (FV:form->num->bool) (q:form) /\
           ((functions_form:form->num#num->bool)
            ((Prenex_left:form->form->form) (p:form) (q:form)) =
            (functions_form:form->num#num->bool) (p:form) UNION
            (functions_form:form->num#num->bool) (q:form) /\
            (predicates_form:form->num#num->bool)
            ((Prenex_left:form->form->form) (p:form) (q:form)) =
            (predicates_form:form->num#num->bool) (p:form) UNION
            (predicates_form:form->num#num->bool) (q:form)) /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex_left:form->form->form) (p:form) (q:form)) =
                    ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (q:form))))
  ==> (!(a0:form) (a1:form).
           ((prenex:form->bool) ((Prenex:form->form) (a0:form)) /\
            (FV:form->num->bool) ((Prenex:form->form) (a0:form)) =
            (FV:form->num->bool) (a0:form) /\
            ((functions_form:form->num#num->bool)
             ((Prenex:form->form) (a0:form)) =
             (functions_form:form->num#num->bool) (a0:form) /\
             (predicates_form:form->num#num->bool)
             ((Prenex:form->form) (a0:form)) =
             (predicates_form:form->num#num->bool) (a0:form)) /\
            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {})
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((Prenex:form->form) (a0:form)) =
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (a0:form))) /\
           (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
           (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
           (FV:form->num->bool) (a1:form) /\
           ((functions_form:form->num#num->bool)
            ((Prenex:form->form) (a1:form)) =
            (functions_form:form->num#num->bool) (a1:form) /\
            (predicates_form:form->num#num->bool)
            ((Prenex:form->form) (a1:form)) =
            (predicates_form:form->num#num->bool) (a1:form)) /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex:form->form) (a1:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    (a1:form))
           ==> (prenex:form->bool)
               ((Prenex_left:form->form->form)
                ((Prenex:form->form) (a0:form))
               ((Prenex:form->form) (a1:form))) /\
               (FV:form->num->bool)
               ((Prenex_left:form->form->form)
                ((Prenex:form->form) (a0:form))
               ((Prenex:form->form) (a1:form))) =
               (FV:form->num->bool) (a0:form) UNION
               (FV:form->num->bool) (a1:form) /\
               ((functions_form:form->num#num->bool)
                ((Prenex_left:form->form->form)
                 ((Prenex:form->form) (a0:form))
                ((Prenex:form->form) (a1:form))) =
                (functions_form:form->num#num->bool) (a0:form) UNION
                (functions_form:form->num#num->bool) (a1:form) /\
                (predicates_form:form->num#num->bool)
                ((Prenex_left:form->form->form)
                 ((Prenex:form->form) (a0:form))
                ((Prenex:form->form) (a1:form))) =
                (predicates_form:form->num#num->bool) (a0:form) UNION
                (predicates_form:form->num#num->bool) (a1:form)) /\
               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {})
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A)
                        ((Prenex_left:form->form->form)
                         ((Prenex:form->form) (a0:form))
                        ((Prenex:form->form) (a1:form))) =
                        ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (a0:form)
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             (a1:form)))) /\
      (!(a0:num) (a1:form).
           (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
           (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
           (FV:form->num->bool) (a1:form) /\
           ((functions_form:form->num#num->bool)
            ((Prenex:form->form) (a1:form)) =
            (functions_form:form->num#num->bool) (a1:form) /\
            (predicates_form:form->num#num->bool)
            ((Prenex:form->form) (a1:form)) =
            (predicates_form:form->num#num->bool) (a1:form)) /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex:form->form) (a1:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    (a1:form))
           ==> (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
               (FV:form->num->bool) ((Prenex:form->form) (a1:form)) DELETE
               (a0:num) =
               (FV:form->num->bool) (a1:form) DELETE (a0:num) /\
               ((functions_form:form->num#num->bool)
                ((Prenex:form->form) (a1:form)) =
                (functions_form:form->num#num->bool) (a1:form) /\
                (predicates_form:form->num#num->bool)
                ((Prenex:form->form) (a1:form)) =
                (predicates_form:form->num#num->bool) (a1:form)) /\
               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {})
                    ==> (!(a:A).
                             (a:A) IN
                             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 ((valmod:num#A->(num->A)->num->A)
                                  ((a0:num),(a:A))
                                 (v:num->A))
                                 ((Prenex:form->form) (a1:form))) =
                        (!(a:A).
                             (a:A) IN
                             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 ((valmod:num#A->(num->A)->num->A)
                                  ((a0:num),(a:A))
                                 (v:num->A))
                                 (a1:form)))) [2] by MESON_TAC [];
  (!(p:form) (q:form).
       (prenex:form->bool) (p:form) /\ (prenex:form->bool) (q:form)
       ==> (prenex:form->bool)
           ((Prenex_left:form->form->form) (p:form) (q:form)) /\
           (FV:form->num->bool)
           ((Prenex_left:form->form->form) (p:form) (q:form)) =
           (FV:form->num->bool) (p:form) UNION
           (FV:form->num->bool) (q:form) /\
           ((functions_form:form->num#num->bool)
            ((Prenex_left:form->form->form) (p:form) (q:form)) =
            (functions_form:form->num#num->bool)
            ((p:form) --> (q:form)) /\
            (predicates_form:form->num#num->bool)
            ((Prenex_left:form->form->form) (p:form) (q:form)) =
            (predicates_form:form->num#num->bool)
            ((p:form) --> (q:form))) /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex_left:form->form->form) (p:form) (q:form)) =
                    ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (q:form))))
  ==> (!(a0:form) (a1:form).
           ((prenex:form->bool) ((Prenex:form->form) (a0:form)) /\
            (FV:form->num->bool) ((Prenex:form->form) (a0:form)) =
            (FV:form->num->bool) (a0:form) /\
            ((functions_form:form->num#num->bool)
             ((Prenex:form->form) (a0:form)) =
             (functions_form:form->num#num->bool) (a0:form) /\
             (predicates_form:form->num#num->bool)
             ((Prenex:form->form) (a0:form)) =
             (predicates_form:form->num#num->bool) (a0:form)) /\
            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {})
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((Prenex:form->form) (a0:form)) =
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (a0:form))) /\
           (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
           (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
           (FV:form->num->bool) (a1:form) /\
           ((functions_form:form->num#num->bool)
            ((Prenex:form->form) (a1:form)) =
            (functions_form:form->num#num->bool) (a1:form) /\
            (predicates_form:form->num#num->bool)
            ((Prenex:form->form) (a1:form)) =
            (predicates_form:form->num#num->bool) (a1:form)) /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex:form->form) (a1:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    (a1:form))
           ==> (prenex:form->bool)
               ((Prenex_left:form->form->form)
                ((Prenex:form->form) (a0:form))
               ((Prenex:form->form) (a1:form))) /\
               (FV:form->num->bool)
               ((Prenex_left:form->form->form)
                ((Prenex:form->form) (a0:form))
               ((Prenex:form->form) (a1:form))) =
               (FV:form->num->bool) (a0:form) UNION
               (FV:form->num->bool) (a1:form) /\
               ((functions_form:form->num#num->bool)
                ((Prenex_left:form->form->form)
                 ((Prenex:form->form) (a0:form))
                ((Prenex:form->form) (a1:form))) =
                (functions_form:form->num#num->bool)
                ((a0:form) --> (a1:form)) /\
                (predicates_form:form->num#num->bool)
                ((Prenex_left:form->form->form)
                 ((Prenex:form->form) (a0:form))
                ((Prenex:form->form) (a1:form))) =
                (predicates_form:form->num#num->bool)
                ((a0:form) --> (a1:form))) /\
               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {})
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A)
                        ((Prenex_left:form->form->form)
                         ((Prenex:form->form) (a0:form))
                        ((Prenex:form->form) (a1:form))) =
                        ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (a0:form)
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             (a1:form)))) /\
      (!(a0:num) (a1:form).
           (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
           (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
           (FV:form->num->bool) (a1:form) /\
           ((functions_form:form->num#num->bool)
            ((Prenex:form->form) (a1:form)) =
            (functions_form:form->num#num->bool) (a1:form) /\
            (predicates_form:form->num#num->bool)
            ((Prenex:form->form) (a1:form)) =
            (predicates_form:form->num#num->bool) (a1:form)) /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex:form->form) (a1:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    (a1:form))
           ==> (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
               (FV:form->num->bool) ((Prenex:form->form) (a1:form)) DELETE
               (a0:num) =
               (FV:form->num->bool) (a1:form) DELETE (a0:num) /\
               ((functions_form:form->num#num->bool)
                ((!! :num->form->form) (a0:num)
                ((Prenex:form->form) (a1:form))) =
                (functions_form:form->num#num->bool)
                ((!! :num->form->form) (a0:num) (a1:form)) /\
                (predicates_form:form->num#num->bool)
                ((!! :num->form->form) (a0:num)
                ((Prenex:form->form) (a1:form))) =
                (predicates_form:form->num#num->bool)
                ((!! :num->form->form) (a0:num) (a1:form))) /\
               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {})
                    ==> (!(a:A).
                             (a:A) IN
                             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 ((valmod:num#A->(num->A)->num->A)
                                  ((a0:num),(a:A))
                                 (v:num->A))
                                 ((Prenex:form->form) (a1:form))) =
                        (!(a:A).
                             (a:A) IN
                             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 ((valmod:num#A->(num->A)->num->A)
                                  ((a0:num),(a:A))
                                 (v:num->A))
                                 (a1:form)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; predicates_form]),2;
  (!(p:form) (q:form).
       (prenex:form->bool) (p:form) /\ (prenex:form->bool) (q:form)
       ==> (prenex:form->bool)
           ((Prenex_left:form->form->form) (p:form) (q:form)) /\
           (FV:form->num->bool)
           ((Prenex_left:form->form->form) (p:form) (q:form)) =
           (FV:form->num->bool) ((p:form) --> (q:form)) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(Prenex_left:form->form->form) (p:form) (q:form)} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {((p:form) --> (q:form))} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex_left:form->form->form) (p:form) (q:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((p:form) --> (q:form))))
  ==> (!(a0:form) (a1:form).
           ((prenex:form->bool) ((Prenex:form->form) (a0:form)) /\
            (FV:form->num->bool) ((Prenex:form->form) (a0:form)) =
            (FV:form->num->bool) (a0:form) /\
            (language:(form->bool)->(num#num->bool)#(num#num->bool))
            {(Prenex:form->form) (a0:form)} =
            (language:(form->bool)->(num#num->bool)#(num#num->bool))
            {(a0:form)} /\
            (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {})
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((Prenex:form->form) (a0:form)) =
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (a0:form))) /\
           (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
           (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
           (FV:form->num->bool) (a1:form) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(Prenex:form->form) (a1:form)} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(a1:form)} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex:form->form) (a1:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    (a1:form))
           ==> (prenex:form->bool)
               ((Prenex_left:form->form->form)
                ((Prenex:form->form) (a0:form))
               ((Prenex:form->form) (a1:form))) /\
               (FV:form->num->bool)
               ((Prenex_left:form->form->form)
                ((Prenex:form->form) (a0:form))
               ((Prenex:form->form) (a1:form))) =
               (FV:form->num->bool) ((a0:form) --> (a1:form)) /\
               (language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(Prenex_left:form->form->form)
                ((Prenex:form->form) (a0:form))
                ((Prenex:form->form) (a1:form))} =
               (language:(form->bool)->(num#num->bool)#(num#num->bool))
               {((a0:form) --> (a1:form))} /\
               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {})
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A)
                        ((Prenex_left:form->form->form)
                         ((Prenex:form->form) (a0:form))
                        ((Prenex:form->form) (a1:form))) =
                        ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (a0:form)
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (v:num->A)
                             (a1:form)))) /\
      (!(a0:num) (a1:form).
           (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
           (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
           (FV:form->num->bool) (a1:form) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(Prenex:form->form) (a1:form)} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(a1:form)} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex:form->form) (a1:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    (a1:form))
           ==> (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
               (FV:form->num->bool)
               ((!! :num->form->form) (a0:num)
               ((Prenex:form->form) (a1:form))) =
               (FV:form->num->bool)
               ((!! :num->form->form) (a0:num) (a1:form)) /\
               (language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(!! :num->form->form) (a0:num)
                ((Prenex:form->form) (a1:form))} =
               (language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(!! :num->form->form) (a0:num) (a1:form)} /\
               (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {})
                    ==> (!(a:A).
                             (a:A) IN
                             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 ((valmod:num#A->(num->A)->num->A)
                                  ((a0:num),(a:A))
                                 (v:num->A))
                                 ((Prenex:form->form) (a1:form))) =
                        (!(a:A).
                             (a:A) IN
                             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 ((valmod:num#A->(num->A)->num->A)
                                  ((a0:num),(a:A))
                                 (v:num->A))
                                 (a1:form)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HOLDS; FV; LANGUAGE_1; PAIR_EQ]),3;
  (!(a0:form) (a1:form).
       ((prenex:form->bool) ((Prenex:form->form) (a0:form)) /\
        (FV:form->num->bool) ((Prenex:form->form) (a0:form)) =
        (FV:form->num->bool) (a0:form) /\
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(Prenex:form->form) (a0:form)} =
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(a0:form)} /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {})
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((Prenex:form->form) (a0:form)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (a0:form))) /\
       (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
       (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
       (FV:form->num->bool) (a1:form) /\
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(Prenex:form->form) (a1:form)} =
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(a1:form)} /\
       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {})
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Prenex:form->form) (a1:form)) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (a1:form))
       ==> (prenex:form->bool)
           ((Prenex_left:form->form->form)
            ((Prenex:form->form) (a0:form))
           ((Prenex:form->form) (a1:form))) /\
           (FV:form->num->bool)
           ((Prenex_left:form->form->form)
            ((Prenex:form->form) (a0:form))
           ((Prenex:form->form) (a1:form))) =
           (FV:form->num->bool) ((a0:form) --> (a1:form)) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(Prenex_left:form->form->form)
            ((Prenex:form->form) (a0:form))
            ((Prenex:form->form) (a1:form))} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {((a0:form) --> (a1:form))} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex_left:form->form->form)
                     ((Prenex:form->form) (a0:form))
                    ((Prenex:form->form) (a1:form))) =
                    ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (a0:form)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (a1:form)))) /\
  (!(a0:num) (a1:form).
       (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
       (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
       (FV:form->num->bool) (a1:form) /\
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(Prenex:form->form) (a1:form)} =
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(a1:form)} /\
       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {})
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Prenex:form->form) (a1:form)) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (a1:form))
       ==> (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
           (FV:form->num->bool)
           ((!! :num->form->form) (a0:num)
           ((Prenex:form->form) (a1:form))) =
           (FV:form->num->bool)
           ((!! :num->form->form) (a0:num) (a1:form)) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(!! :num->form->form) (a0:num)
            ((Prenex:form->form) (a1:form))} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(!! :num->form->form) (a0:num) (a1:form)} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (!(a:A).
                         (a:A) IN
                         (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ((valmod:num#A->(num->A)->num->A)
                              ((a0:num),(a:A))
                             (v:num->A))
                             ((Prenex:form->form) (a1:form))) =
                    (!(a:A).
                         (a:A) IN
                         (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ((valmod:num#A->(num->A)->num->A)
                              ((a0:num),(a:A))
                             (v:num->A))
                             (a1:form)))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC PRENEX_LEFT_THM),4;
  (!(a0:form) (a1:form).
       ((prenex:form->bool) ((Prenex:form->form) (a0:form)) /\
        (FV:form->num->bool) ((Prenex:form->form) (a0:form)) =
        (FV:form->num->bool) (a0:form) /\
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(Prenex:form->form) (a0:form)} =
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(a0:form)} /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {})
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((Prenex:form->form) (a0:form)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (a0:form))) /\
       (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
       (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
       (FV:form->num->bool) (a1:form) /\
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(Prenex:form->form) (a1:form)} =
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(a1:form)} /\
       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {})
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Prenex:form->form) (a1:form)) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (a1:form))
       ==> (prenex:form->bool)
           ((Prenex_left:form->form->form)
            ((Prenex:form->form) (a0:form))
           ((Prenex:form->form) (a1:form))) /\
           (FV:form->num->bool)
           ((Prenex_left:form->form->form)
            ((Prenex:form->form) (a0:form))
           ((Prenex:form->form) (a1:form))) =
           (FV:form->num->bool) ((a0:form) --> (a1:form)) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(Prenex_left:form->form->form)
            ((Prenex:form->form) (a0:form))
            ((Prenex:form->form) (a1:form))} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {((a0:form) --> (a1:form))} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex_left:form->form->form)
                     ((Prenex:form->form) (a0:form))
                    ((Prenex:form->form) (a1:form))) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
       (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
       (FV:form->num->bool) (a1:form) /\
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(Prenex:form->form) (a1:form)} =
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(a1:form)} /\
       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {})
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Prenex:form->form) (a1:form)) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (a1:form))
       ==> (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
           (FV:form->num->bool)
           ((!! :num->form->form) (a0:num)
           ((Prenex:form->form) (a1:form))) =
           (FV:form->num->bool)
           ((!! :num->form->form) (a0:num) (a1:form)) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(!! :num->form->form) (a0:num)
            ((Prenex:form->form) (a1:form))} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(!! :num->form->form) (a0:num) (a1:form)} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((!! :num->form->form) (a0:num)
                    ((Prenex:form->form) (a1:form))) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((!! :num->form->form) (a0:num) (a1:form)))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HOLDS]),5;
  ((prenex:form->bool) ((Prenex:form->form) (False:form)) /\
   (FV:form->num->bool) ((Prenex:form->form) (False:form)) =
   (FV:form->num->bool) (False:form) /\
   (language:(form->bool)->(num#num->bool)#(num#num->bool))
   {(Prenex:form->form) (False:form)} =
   (language:(form->bool)->(num#num->bool)#(num#num->bool))
   {(False:form)} /\
   (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {})
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((Prenex:form->form) (False:form)) =
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (False:form))) /\
  (!(a0:num) (a1:(term)list).
       (prenex:form->bool)
       ((Prenex:form->form)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
       (FV:form->num->bool)
       ((Prenex:form->form)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) =
       (FV:form->num->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) /\
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(Prenex:form->form)
        ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))} =
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(Atom:num->(term)list->form) (a0:num) (a1:(term)list)} /\
       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {})
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Prenex:form->form)
                ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)))) /\
  (!(a0:form) (a1:form).
       ((prenex:form->bool) ((Prenex:form->form) (a0:form)) /\
        (FV:form->num->bool) ((Prenex:form->form) (a0:form)) =
        (FV:form->num->bool) (a0:form) /\
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(Prenex:form->form) (a0:form)} =
        (language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(a0:form)} /\
        (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {})
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((Prenex:form->form) (a0:form)) =
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (a0:form))) /\
       (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
       (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
       (FV:form->num->bool) (a1:form) /\
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(Prenex:form->form) (a1:form)} =
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(a1:form)} /\
       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {})
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Prenex:form->form) (a1:form)) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (a1:form))
       ==> (prenex:form->bool)
           ((Prenex:form->form) ((a0:form) --> (a1:form))) /\
           (FV:form->num->bool)
           ((Prenex:form->form) ((a0:form) --> (a1:form))) =
           (FV:form->num->bool) ((a0:form) --> (a1:form)) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(Prenex:form->form) ((a0:form) --> (a1:form))} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {((a0:form) --> (a1:form))} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex:form->form) ((a0:form) --> (a1:form))) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (prenex:form->bool) ((Prenex:form->form) (a1:form)) /\
       (FV:form->num->bool) ((Prenex:form->form) (a1:form)) =
       (FV:form->num->bool) (a1:form) /\
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(Prenex:form->form) (a1:form)} =
       (language:(form->bool)->(num#num->bool)#(num#num->bool))
       {(a1:form)} /\
       (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {})
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Prenex:form->form) (a1:form)) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (a1:form))
       ==> (prenex:form->bool)
           ((Prenex:form->form)
           ((!! :num->form->form) (a0:num) (a1:form))) /\
           (FV:form->num->bool)
           ((Prenex:form->form)
           ((!! :num->form->form) (a0:num) (a1:form))) =
           (FV:form->num->bool)
           ((!! :num->form->form) (a0:num) (a1:form)) /\
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(Prenex:form->form)
            ((!! :num->form->form) (a0:num) (a1:form))} =
           (language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(!! :num->form->form) (a0:num) (a1:form)} /\
           (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (v:num->A).
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {})
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Prenex:form->form)
                    ((!! :num->form->form) (a0:num) (a1:form))) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((!! :num->form->form) (a0:num) (a1:form)))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [PRENEX; Prenex_DEF]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),7;
|miz}));;

(* ========================================================================= *)
(* Trivial adaptation of given clause algorithm to semantic resolution.      *)
(* ========================================================================= *)

let HOLDS_INTERP_SUBSUME = Miz3_inline.prove
 (`clause cl /\ clause cl' /\ (!v. holds M v (interp cl)) /\ cl subsumes cl'
   ==> !v:num->A. holds M v (interp cl')`,
  ("@binding:Logic/givensem.ml:5:4:HOLDS_INTERP_SUBSUME:0", {miz|parameter cl cl' be form->bool;
parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
clause cl /\
clause cl' /\
(forall v. holds M v (interp cl)) /\
cl subsumes cl'
==> (forall v. holds M v (interp cl'))
proof
  assume clause cl /\
  clause cl' /\
  (forall v. holds M v (interp cl)) /\
  cl subsumes cl' [hyp];
  clause cl [part] by MESON_TAC, hyp;
  clause cl' [part2] by MESON_TAC, hyp;
  forall v. holds M v (interp cl) [part3] by MESON_TAC, hyp;
  cl subsumes cl' [part4] by MESON_TAC, hyp;
  let v be num->A;
  now [sufficient2]
    let i be num->term;
    thus IMAGE (formsubst i) cl SUBSET cl' ==> holds M v (interp cl')
    proof
      (forall v. holds M v (interp cl))
      ==> IMAGE (formsubst i) cl SUBSET cl'
      ==> holds M v (interp cl') [sufficient3] by (ASM_SIMP_TAC [CLAUSE_FINITE; HOLDS_INTERP] THEN MESON_TAC [IN_IMAGE; SUBSET; HOLDS_FORMSUBST]), part, part2;
    qed by MATCH_MP_TAC, sufficient3, part3;
  end;
  (exists i. IMAGE (formsubst i) cl SUBSET cl')
  ==> holds M v (interp cl') [sufficient] by DISCH_THEN (X_CHOOSE_THEN `i:num->term` MP_TAC), part, part2, part3, sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [subsumes])), part, part2, part3, part4, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Following is tied to particular model domain for simplicity (only).       *)
(* ------------------------------------------------------------------------- *)

let isaresolvent_sem = new_definition
  `isaresolvent_sem M cl (c1,c2) <=>
        isaresolvent cl (c1,c2) /\
        (~(!v:num->num. holds M v (interp c1)) \/
         ~(!v. holds M v (interp c2)))`;;

(* ------------------------------------------------------------------------- *)
(* Set of all semantic resolvents.                                           *)
(* ------------------------------------------------------------------------- *)

let allresolvents_sem = new_definition
  `allresolvents_sem M s1 s2 =
        {c | ?c1 c2. c1 IN s1 /\ c2 IN s2 /\ isaresolvent_sem M c (c1,c2)}`;;

(* ------------------------------------------------------------------------- *)
(* Non-tautological semantic resolvents.                                     *)
(* ------------------------------------------------------------------------- *)

let allntresolvents_sem = new_definition
  `allntresolvents_sem M s1 s2 =
        {r | r IN allresolvents_sem M s1 s2 /\ ~(tautologous r)}`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ISARESOLVENT_SEM_SYM = Miz3_inline.prove
 (`!c1 c2 cl.
        clause c1 /\ clause c2 /\ isaresolvent_sem M cl (c2,c1)
        ==> ?cl'. isaresolvent_sem M cl' (c1,c2) /\ cl' subsumes cl`,
  ("@binding:Logic/givensem.ml:45:4:ISARESOLVENT_SEM_SYM:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!(c1:form->bool) (c2:form->bool) (cl:form->bool).
    (clause:(form->bool)->bool) (c1:form->bool) /\
    (clause:(form->bool)->bool) (c2:form->bool) /\
    (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
    (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    (cl:form->bool)
    ((c2:form->bool),(c1:form->bool))
    ==> (?(cl':form->bool).
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (cl':form->bool)
             ((c1:form->bool),(c2:form->bool)) /\
             (cl':form->bool) subsumes (cl:form->bool)) [1]
proof
  !(c1:form->bool) (c2:form->bool) (cl:form->bool).
      (clause:(form->bool)->bool) (c1:form->bool) /\
      (clause:(form->bool)->bool) (c2:form->bool) /\
      (isaresolvent:(form->bool)->(form->bool)#(form->bool)->bool)
      (cl:form->bool)
      ((c2:form->bool),(c1:form->bool)) /\
      (~(!(v:num->num).
             (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (v:num->num)
             ((interp:(form->bool)->form) (c2:form->bool))) \/
       ~(!(v:num->num).
             (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (v:num->num)
             ((interp:(form->bool)->form) (c1:form->bool))))
      ==> (?(cl':form->bool).
               ((isaresolvent:(form->bool)->(form->bool)#(form->bool)->bool)
                (cl':form->bool)
                ((c1:form->bool),(c2:form->bool)) /\
                (~(!(v:num->num).
                       (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                       (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                       (v:num->num)
                       ((interp:(form->bool)->form) (c1:form->bool))) \/
                 ~(!(v:num->num).
                       (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                       (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                       (v:num->num)
                       ((interp:(form->bool)->form) (c2:form->bool))))) /\
               (cl':form->bool) subsumes (cl:form->bool)) [2]
    by MESON_TAC [ISARESOLVENT_SYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [isaresolvent_sem]),2;
|miz}));;

let ALLRESOLVENTS_SEM_SYM = Miz3_inline.prove
 (`(!c. c IN A ==> clause c) /\ (!c. c IN B ==> clause c)
   ==> (allresolvents_sem M A B) SUBSUMES (allresolvents_sem M B A)`,
  ("@binding:Logic/givensem.ml:51:4:ALLRESOLVENTS_SEM_SYM:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
parameter B A be (form->bool)->bool;
(forall c. c IN A ==> clause c) /\ (forall c. c IN B ==> clause c)
==> allresolvents_sem M A B SUBSUMES allresolvents_sem M B A
proof
  assume (forall c. c IN A ==> clause c) /\ (forall c. c IN B ==> clause c) [hyp];
  now [sufficient2]
    let cl be form->bool;
    thus (exists c1 c2. c1 IN B /\ c2 IN A /\ isaresolvent_sem M cl (c1,c2))
    ==> (exists cl'.
             (exists c1 c2.
                  c1 IN A /\ c2 IN B /\ isaresolvent_sem M cl' (c1,c2)) /\
             cl' subsumes cl)
    proof
      now [sufficient3]
        let c1 c2 be form->bool;
        assume c2 IN B [hyp2];
        assume c1 IN A [hyp3];
        assume isaresolvent_sem M cl (c2,c1) [hyp4];
        thus exists cl'.
            (exists c1 c2.
                 c1 IN A /\ c2 IN B /\ isaresolvent_sem M cl' (c1,c2)) /\
            cl' subsumes cl
        proof
          exists c2 cl'.
              (c2 IN B /\ isaresolvent_sem M cl' (c1,c2)) /\ cl' subsumes cl [sufficient8] by (EXISTS_TAC `c2:form->bool` THEN ASM_SIMP_TAC [ISARESOLVENT_SEM_SYM]), hyp, hyp2, hyp3, hyp4;
          exists cl' c2.
              (c2 IN B /\ isaresolvent_sem M cl' (c1,c2)) /\ cl' subsumes cl [sufficient7] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient8;
          exists cl' c2.
              (c1 IN A /\ c2 IN B /\ isaresolvent_sem M cl' (c1,c2)) /\
              cl' subsumes cl [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient7;
          exists c1 cl' c2.
              (c1 IN A /\ c2 IN B /\ isaresolvent_sem M cl' (c1,c2)) /\
              cl' subsumes cl [sufficient5] by EXISTS_TAC `c1:form->bool`, hyp, hyp2, hyp3, hyp4, sufficient6;
          exists cl' c1 c2.
              (c1 IN A /\ c2 IN B /\ isaresolvent_sem M cl' (c1,c2)) /\
              cl' subsumes cl [sufficient4] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient5;
        qed by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient4;
      end;
    qed by DISCH_THEN
      (X_CHOOSE_THEN `c2:form->bool`
         (X_CHOOSE_THEN `c1:form->bool` STRIP_ASSUME_TAC)), hyp, sufficient3;
  end;
  forall cl'.
      (exists c1 c2.
           c1 IN B /\ c2 IN A /\ isaresolvent_sem M cl' (c1,c2))
      ==> (exists cl.
               (exists c1 c2.
                    c1 IN A /\ c2 IN B /\ isaresolvent_sem M cl (c1,c2)) /\
               cl subsumes cl') [sufficient] by X_GEN_TAC `cl:form->bool`, hyp, sufficient2;
qed by REWRITE_TAC [SUBSUMES; allresolvents_sem; IN_ELIM_THM], sufficient;
|miz}));;

let ALLRESOLVENTS_SEM_UNION = Miz3_inline.prove
 (`(allresolvents_sem M (A UNION B) C =
        (allresolvents_sem M A C) UNION (allresolvents_sem M B C)) /\
   (allresolvents_sem M A (B UNION C) =
        (allresolvents_sem M A B) UNION (allresolvents_sem M A C))`,
  ("@binding:Logic/givensem.ml:65:4:ALLRESOLVENTS_SEM_UNION:0", {miz|parameter B A C be (form->bool)->bool;
parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
(allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
((A:(form->bool)->bool) UNION (B:(form->bool)->bool))
(C:(form->bool)->bool) =
(allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(A:(form->bool)->bool)
(C:(form->bool)->bool) UNION
(allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(B:(form->bool)->bool)
(C:(form->bool)->bool) /\
(allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(A:(form->bool)->bool)
((B:(form->bool)->bool) UNION (C:(form->bool)->bool)) =
(allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(A:(form->bool)->bool)
(B:(form->bool)->bool) UNION
(allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(A:(form->bool)->bool)
(C:(form->bool)->bool) [1]
proof
  (!(x:form->bool).
       (?(c1:form->bool) (c2:form->bool).
            ((c1:form->bool) IN (A:(form->bool)->bool) \/
             (c1:form->bool) IN (B:(form->bool)->bool)) /\
            (c2:form->bool) IN (C:(form->bool)->bool) /\
            (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
            (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (x:form->bool)
            ((c1:form->bool),(c2:form->bool))) =
       ((?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (A:(form->bool)->bool) /\
             (c2:form->bool) IN (C:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))) \/
        (?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (B:(form->bool)->bool) /\
             (c2:form->bool) IN (C:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))))) /\
  (!(x:form->bool).
       (?(c1:form->bool) (c2:form->bool).
            (c1:form->bool) IN (A:(form->bool)->bool) /\
            ((c2:form->bool) IN (B:(form->bool)->bool) \/
             (c2:form->bool) IN (C:(form->bool)->bool)) /\
            (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
            (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (x:form->bool)
            ((c1:form->bool),(c2:form->bool))) =
       ((?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (A:(form->bool)->bool) /\
             (c2:form->bool) IN (B:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))) \/
        (?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (A:(form->bool)->bool) /\
             (c2:form->bool) IN (C:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; allresolvents_sem; IN_ELIM_THM; IN_UNION]),2;
|miz}));;

let ALLRESOLVENTS_SEM_STEP = Miz3_inline.prove
 (`(!c. c IN B ==> clause(c)) /\
   (!c. c IN C ==> clause(c))
   ==> ((allresolvents_sem M B (A UNION B)) UNION
        (allresolvents_sem M C (A UNION B UNION C)))
       SUBSUMES (allresolvents_sem M(B UNION C) (A UNION B UNION C))`,
  ("@binding:Logic/givensem.ml:73:4:ALLRESOLVENTS_SEM_STEP:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
parameter A B C be (form->bool)->bool;
(forall c. c IN B ==> clause c) /\ (forall c. c IN C ==> clause c)
==> allresolvents_sem M B (A UNION B) UNION
    allresolvents_sem M C (A UNION B UNION C) SUBSUMES
    allresolvents_sem M (B UNION C) (A UNION B UNION C)
proof
  assume (forall c. c IN B ==> clause c) /\ (forall c. c IN C ==> clause c) [hyp];
  allresolvents_sem M C B SUBSUMES allresolvents_sem M B C [sufficient4] by ASM_SIMP_TAC [ALLRESOLVENTS_SEM_SYM], hyp;
  allresolvents_sem M B A UNION
  allresolvents_sem M B B UNION
  allresolvents_sem M C A UNION
  (allresolvents_sem M C B UNION allresolvents_sem M C B) UNION
  allresolvents_sem M C C SUBSUMES
  allresolvents_sem M B A UNION
  allresolvents_sem M B B UNION
  allresolvents_sem M C A UNION
  (allresolvents_sem M B C UNION allresolvents_sem M C B) UNION
  allresolvents_sem M C C [sufficient3] by REPEAT
    (then_ (MATCH_MP_TAC SUBSUMES_UNION) (ASM_REWRITE_TAC [SUBSUMES_REFL])), hyp, sufficient4;
  allresolvents_sem M B A UNION
  allresolvents_sem M B B UNION
  allresolvents_sem M C A UNION
  allresolvents_sem M C B UNION
  allresolvents_sem M C C SUBSUMES
  allresolvents_sem M B A UNION
  allresolvents_sem M B B UNION
  allresolvents_sem M C A UNION
  (allresolvents_sem M B C UNION allresolvents_sem M C B) UNION
  allresolvents_sem M C C [sufficient2] by GEN_REWRITE_TAC ((o) LAND_CONV (funpow 3 RAND_CONV))
    [AC UNION_ACI `A UNION B = (A UNION A) UNION B`], hyp, sufficient3;
  allresolvents_sem M B A UNION
  allresolvents_sem M B B UNION
  allresolvents_sem M C A UNION
  allresolvents_sem M C B UNION
  allresolvents_sem M C C SUBSUMES
  allresolvents_sem M B A UNION
  allresolvents_sem M B B UNION
  allresolvents_sem M B C UNION
  allresolvents_sem M C A UNION
  allresolvents_sem M C B UNION
  allresolvents_sem M C C [sufficient] by ONCE_REWRITE_TAC
    [AC UNION_ACI
       `a UNION b UNION c UNION d UNION e UNION f =
      a UNION b UNION d UNION (c UNION e) UNION f`], sufficient2;
qed by REWRITE_TAC [ALLRESOLVENTS_SEM_UNION; UNION_ASSOC], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Asymmetric list-based version used in algorithm.                          *)
(* ------------------------------------------------------------------------- *)

let resolvents_sem = new_definition
  `resolvents_sem M cl cls =
        list_of_set(allresolvents_sem M {cl} (set_of_list cls))`;;

(* ------------------------------------------------------------------------- *)
(* Trivial lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let ISARESOLVENT_SEM_CLAUSE = Miz3_inline.prove
 (`!p q r. clause p /\ clause q /\ isaresolvent_sem M r (p,q) ==> clause r`,
  ("@binding:Logic/givensem.ml:101:4:ISARESOLVENT_SEM_CLAUSE:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall p q r.
    clause p /\ clause q /\ isaresolvent_sem M r (p,q) ==> clause r by MESON_TAC [isaresolvent_sem; ISARESOLVENT_CLAUSE];
|miz}));;

let ALLRESOLVENTS_SEM_CLAUSE = Miz3_inline.prove
 (`(!c. c IN s ==> clause c) /\ (!c. c IN t ==> clause c)
   ==> !c. c IN allresolvents_sem M s t ==> clause c`,
  ("@binding:Logic/givensem.ml:105:4:ALLRESOLVENTS_SEM_CLAUSE:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
parameter s t be (form->bool)->bool;
(!(c:form->bool).
     (c:form->bool) IN (s:(form->bool)->bool)
     ==> (clause:(form->bool)->bool) (c:form->bool)) /\
(!(c:form->bool).
     (c:form->bool) IN (t:(form->bool)->bool)
     ==> (clause:(form->bool)->bool) (c:form->bool))
==> (!(c:form->bool).
         (c:form->bool) IN
         (allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
         (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
         (s:(form->bool)->bool)
         (t:(form->bool)->bool)
         ==> (clause:(form->bool)->bool) (c:form->bool)) [1]
proof
  (!(c:form->bool).
       (c:form->bool) IN (s:(form->bool)->bool)
       ==> (clause:(form->bool)->bool) (c:form->bool)) /\
  (!(c:form->bool).
       (c:form->bool) IN (t:(form->bool)->bool)
       ==> (clause:(form->bool)->bool) (c:form->bool))
  ==> (!(c:form->bool).
           (?(c1:form->bool) (c2:form->bool).
                (c1:form->bool) IN (s:(form->bool)->bool) /\
                (c2:form->bool) IN (t:(form->bool)->bool) /\
                (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
                (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (c:form->bool)
                ((c1:form->bool),(c2:form->bool)))
           ==> (clause:(form->bool)->bool) (c:form->bool)) [2]
    by MESON_TAC [ISARESOLVENT_SEM_CLAUSE];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [allresolvents_sem; IN_ELIM_THM]),2;
|miz}));;

let ISARESOLVENT_SEM_FINITE = Miz3_inline.prove
 (`!c1 c2. clause(c1) /\ clause(c2)
           ==> FINITE {c | isaresolvent_sem M c (c1,c2)}`,
  ("@binding:Logic/givensem.ml:111:4:ISARESOLVENT_SEM_FINITE:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall c1 c2.
    clause c1 /\ clause c2
    ==> FINITE {c | isaresolvent_sem M c (c1,c2)}
proof
  let c1 c2 be form->bool;
  assume clause c1 /\ clause c2 [hyp];
  exists t. FINITE t /\ {c | isaresolvent_sem M c (c1,c2)} SUBSET t [sufficient]
  proof
    take {c | isaresolvent c (c1,c2)};
  qed by (ASM_SIMP_TAC [ISARESOLVENT_FINITE] THEN SIMP_TAC [SUBSET; IN_ELIM_THM; isaresolvent_sem]), hyp;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let ALLRESOLVENTS_SEM_FINITE = Miz3_inline.prove
 (`!s t. FINITE(s) /\ FINITE(t) /\
         (!c. c IN s ==> clause c) /\
         (!c. c IN t ==> clause c)
         ==> FINITE(allresolvents_sem M s t)`,
  ("@binding:Logic/givensem.ml:119:4:ALLRESOLVENTS_SEM_FINITE:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall s t.
    FINITE s /\
    FINITE t /\
    (forall c. c IN s ==> clause c) /\
    (forall c. c IN t ==> clause c)
    ==> FINITE (allresolvents_sem M s t)
proof
  let s t be (form->bool)->bool;
  assume FINITE s /\
  FINITE t /\
  (forall c. c IN s ==> clause c) /\
  (forall c. c IN t ==> clause c) [hyp];
  exists t'. FINITE t' /\ allresolvents_sem M s t SUBSET t' [sufficient]
  proof
    take allresolvents s t;
    allresolvents_sem M s t SUBSET allresolvents s t [sufficient2] by (SIMP_TAC
      [SUBSET; IN_ELIM_THM; isaresolvent_sem; allresolvents_sem; allresolvents] THEN MESON_TAC []), hyp;
  qed by ASM_SIMP_TAC [ALLRESOLVENTS_FINITE], hyp, sufficient2;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic given clause algorithm.                                             *)
(* ------------------------------------------------------------------------- *)

let step_sem = new_definition
  `step_sem M (used,unused) =
        if unused = [] then (used,unused) else
        let new = resolvents_sem M (HD unused) (CONS (HD unused) used) in
        (insert (HD unused) used,
         ITLIST (incorporate (HD unused)) new (TL unused))`;;

let STEP_SEM = Miz3_inline.prove
 (`(step_sem M(used,[]) = (used,[])) /\
   (step_sem M(used,CONS cl cls) =
        let new = resolvents_sem M cl (CONS cl used) in
        insert cl used,ITLIST (incorporate cl) new cls)`,
  ("@binding:Logic/givensem.ml:142:4:STEP_SEM:0", {miz|parameter cls used be (form->bool)list;
parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
parameter cl be form->bool;
step_sem M (used,[]) = used,[] /\
step_sem M (used,CONS cl cls) =
(let new = resolvents_sem M cl (CONS cl used) in
 insert cl used,ITLIST (incorporate cl) new cls)
proof
  thus (step_sem M (used,[]) = used,[]) by (GEN_REWRITE_TAC LAND_CONV [step_sem] THEN REWRITE_TAC [NOT_CONS_NIL; HD; TL]);
  thus step_sem M (used,CONS cl cls) =
  (let new = resolvents_sem M cl (CONS cl used) in
   insert cl used,ITLIST (incorporate cl) new cls) by (GEN_REWRITE_TAC LAND_CONV [step_sem] THEN REWRITE_TAC [NOT_CONS_NIL; HD; TL]);
end;
|miz}));;

let given_sem = new_recursive_definition num_RECURSION
  `(given_sem M 0 p = p) /\
   (given_sem M (SUC n) p = step_sem M (given_sem M n p))`;;

(* ------------------------------------------------------------------------- *)
(* Separation into bits simplifies things a bit.                             *)
(* ------------------------------------------------------------------------- *)

let Used_SEM = new_definition
  `Used_SEM M init n = set_of_list(FST(given_sem M n init))`;;

let Unused_SEM = new_definition
  `Unused_SEM M init n = set_of_list(SND(given_sem M n init))`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary concept actually has the cleanest recursion equations.          *)
(* ------------------------------------------------------------------------- *)

let Sub_SEM = new_recursive_definition num_RECURSION
  `(Sub_SEM M init 0 = {}) /\
   (Sub_SEM M init (SUC n) =
        if SND(given_sem M n init) = [] then Sub_SEM M init n
        else HD(SND(given_sem M n init)) INSERT (Sub_SEM M init n))`;;

(* ------------------------------------------------------------------------- *)
(* The main invariant.                                                       *)
(* ------------------------------------------------------------------------- *)

let ALLNTRESOLVENTS_SEM_STEP = Miz3_inline.prove
 (`(!c. c IN B ==> clause(c)) /\
   (!c. c IN C ==> clause(c))
   ==> ((allntresolvents_sem M B (A UNION B)) UNION
        (allntresolvents_sem M C (A UNION B UNION C)))
       SUBSUMES (allntresolvents_sem M (B UNION C) (A UNION B UNION C))`,
  ("@binding:Logic/givensem.ml:178:4:ALLNTRESOLVENTS_SEM_STEP:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
parameter A B C be (form->bool)->bool;
(forall c. c IN B ==> clause c) /\ (forall c. c IN C ==> clause c)
==> allntresolvents_sem M B (A UNION B) UNION
    allntresolvents_sem M C (A UNION B UNION C) SUBSUMES
    allntresolvents_sem M (B UNION C) (A UNION B UNION C)
proof
  assume (forall c. c IN B ==> clause c) /\ (forall c. c IN C ==> clause c) [hyp];
  allresolvents_sem M B (A UNION B) UNION
  allresolvents_sem M C (A UNION B UNION C) SUBSUMES
  allresolvents_sem M (B UNION C) (A UNION B UNION C)
  ==> allntresolvents_sem M B (A UNION B) UNION
      allntresolvents_sem M C (A UNION B UNION C) SUBSUMES
      allntresolvents_sem M (B UNION C) (A UNION B UNION C) [sufficient2] by (REWRITE_TAC [SUBSUMES; allntresolvents_sem; IN_ELIM_THM; IN_UNION] THEN MESON_TAC [NONTAUTOLOGOUS_SUBSUMES]), hyp;
  ((forall c. c IN B ==> clause c) /\ (forall c. c IN C ==> clause c)
   ==> allresolvents_sem M B (A UNION B) UNION
       allresolvents_sem M C (A UNION B UNION C) SUBSUMES
       allresolvents_sem M (B UNION C) (A UNION B UNION C))
  ==> allntresolvents_sem M B (A UNION B) UNION
      allntresolvents_sem M C (A UNION B UNION C) SUBSUMES
      allntresolvents_sem M (B UNION C) (A UNION B UNION C) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC ALLRESOLVENTS_SEM_STEP, hyp, sufficient;
|miz}));;

let ALLNTRESOLVENTS_SEM_UNION = Miz3_inline.prove
 (`(allntresolvents_sem M (A UNION B) C =
        (allntresolvents_sem M A C) UNION (allntresolvents_sem M B C)) /\
   (allntresolvents_sem M A (B UNION C) =
        (allntresolvents_sem M A B) UNION (allntresolvents_sem M A C))`,
  ("@binding:Logic/givensem.ml:188:4:ALLNTRESOLVENTS_SEM_UNION:0", {miz|parameter B A C be (form->bool)->bool;
parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
(allntresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
((A:(form->bool)->bool) UNION (B:(form->bool)->bool))
(C:(form->bool)->bool) =
(allntresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(A:(form->bool)->bool)
(C:(form->bool)->bool) UNION
(allntresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(B:(form->bool)->bool)
(C:(form->bool)->bool) /\
(allntresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(A:(form->bool)->bool)
((B:(form->bool)->bool) UNION (C:(form->bool)->bool)) =
(allntresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(A:(form->bool)->bool)
(B:(form->bool)->bool) UNION
(allntresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
(M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
(A:(form->bool)->bool)
(C:(form->bool)->bool) [1]
proof
  (!(x:form->bool).
       ((?(c1:form->bool) (c2:form->bool).
             ((c1:form->bool) IN (A:(form->bool)->bool) \/
              (c1:form->bool) IN (B:(form->bool)->bool)) /\
             (c2:form->bool) IN (C:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))) /\
        ~(tautologous:(form->bool)->bool) (x:form->bool)) =
       ((?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (A:(form->bool)->bool) /\
             (c2:form->bool) IN (C:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))) /\
        ~(tautologous:(form->bool)->bool) (x:form->bool) \/
        (?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (B:(form->bool)->bool) /\
             (c2:form->bool) IN (C:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))) /\
        ~(tautologous:(form->bool)->bool) (x:form->bool))) /\
  (!(x:form->bool).
       ((?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (A:(form->bool)->bool) /\
             ((c2:form->bool) IN (B:(form->bool)->bool) \/
              (c2:form->bool) IN (C:(form->bool)->bool)) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))) /\
        ~(tautologous:(form->bool)->bool) (x:form->bool)) =
       ((?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (A:(form->bool)->bool) /\
             (c2:form->bool) IN (B:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))) /\
        ~(tautologous:(form->bool)->bool) (x:form->bool) \/
        (?(c1:form->bool) (c2:form->bool).
             (c1:form->bool) IN (A:(form->bool)->bool) /\
             (c2:form->bool) IN (C:(form->bool)->bool) /\
             (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (x:form->bool)
             ((c1:form->bool),(c2:form->bool))) /\
        ~(tautologous:(form->bool)->bool) (x:form->bool))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [EXTENSION; allntresolvents_sem; allresolvents_sem; IN_ELIM_THM; IN_UNION]),2;
|miz}));;

let USED_SUB = Miz3_inline.prove
 (`!used unused n.
        Used_SEM M(used,unused) n =
        set_of_list(used) UNION Sub_SEM M (used,unused) n`,
  ("@binding:Logic/givensem.ml:197:4:USED_SUB:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!used unused n.
    Used_SEM M (used,unused) n =
    set_of_list used UNION Sub_SEM M (used,unused) n [1]
proof
  let used be (form->bool)list;
  !unused n.
      Used_SEM M (used,unused) n =
      set_of_list used UNION Sub_SEM M (used,unused) n [2]
  proof
    let unused be (form->bool)list;
    set_of_list (FST (given_sem M 0 (used,unused))) =
    set_of_list used UNION Sub_SEM M (used,unused) 0 [3]
      by REWRITE_TAC [Sub_SEM; given_sem; UNION_EMPTY];
    !n.
    set_of_list (FST (given_sem M n (used,unused))) =
    set_of_list used UNION Sub_SEM M (used,unused) n
    ==> set_of_list (FST (given_sem M (SUC n) (used,unused))) =
    set_of_list used UNION Sub_SEM M (used,unused) (SUC n) [4]
    proof
      let n be num;
      assume set_of_list (FST (given_sem M n (used,unused))) =
             set_of_list used UNION Sub_SEM M (used,unused) n [5];
      !ppp.
          given_sem M n (used,unused) = ppp
          ==> set_of_list (FST ppp) =
              set_of_list used UNION Sub_SEM M (used,unused) n
          ==> set_of_list (FST (step_sem M ppp)) =
              set_of_list used UNION
              (if SND ppp = []
               then Sub_SEM M (used,unused) n
               else HD (SND ppp) INSERT Sub_SEM M (used,unused) n) [6]
      proof
        let ppp be (form->bool)list#(form->bool)list;
        assume given_sem M n (used,unused) = ppp [7];
        assume set_of_list (FST ppp) =
               set_of_list used UNION Sub_SEM M (used,unused) n [8];
        SND ppp = []
        ==> set_of_list (FST ppp) =
            set_of_list used UNION
            (if T
             then Sub_SEM M (used,unused) n
             else HD (SND ppp) INSERT Sub_SEM M (used,unused) n) [9]
        proof
          assume (SND ppp = []) [10];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),8,7,10;
        ~(SND ppp = [])
        ==> set_of_list
            (FST
            (let new =
                 resolvents_sem M (HD (SND ppp))
                 (CONS (HD (SND ppp)) (FST ppp)) in
             insert (HD (SND ppp)) (FST ppp),
             ITLIST (incorporate (HD (SND ppp))) new (TL (SND ppp)))) =
            set_of_list used UNION
            (if F
             then Sub_SEM M (used,unused) n
             else HD (SND ppp) INSERT Sub_SEM M (used,unused) n) [11]
        proof
          assume ~(SND ppp = []) [12];
          HD (SND ppp) INSERT
          (set_of_list used UNION Sub_SEM M (used,unused) n) =
          set_of_list used UNION
          HD (SND ppp) INSERT Sub_SEM M (used,unused) n [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),8,7,12;
          HD (SND ppp) INSERT set_of_list (FST ppp) =
          set_of_list used UNION
          HD (SND ppp) INSERT Sub_SEM M (used,unused) n [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,12,13;
          set_of_list
          (FST
          (insert (HD (SND ppp)) (FST ppp),
           ITLIST (incorporate (HD (SND ppp)))
           (resolvents_sem M (HD (SND ppp))
           (CONS (HD (SND ppp)) (FST ppp)))
           (TL (SND ppp)))) =
          set_of_list used UNION
          HD (SND ppp) INSERT Sub_SEM M (used,unused) n [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FST; SET_OF_LIST_INSERT]),8,7,12,14;
          set_of_list
          (FST
          (let new =
               resolvents_sem M (HD (SND ppp))
               (CONS (HD (SND ppp)) (FST ppp)) in
           insert (HD (SND ppp)) (FST ppp),
           ITLIST (incorporate (HD (SND ppp))) new (TL (SND ppp)))) =
          set_of_list used UNION
          HD (SND ppp) INSERT Sub_SEM M (used,unused) n [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),8,7,12,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,12,16;
        set_of_list
        (FST
        (if SND ppp = []
         then ppp
         else let new =
                  resolvents_sem M (HD (SND ppp))
                  (CONS (HD (SND ppp)) (FST ppp)) in
              insert (HD (SND ppp)) (FST ppp),
              ITLIST (incorporate (HD (SND ppp))) new (TL (SND ppp)))) =
        set_of_list used UNION
        (if SND ppp = []
         then Sub_SEM M (used,unused) n
         else HD (SND ppp) INSERT Sub_SEM M (used,unused) n) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),8,7,9,11;
        set_of_list
        (FST
        (if SND ppp = []
         then FST ppp,SND ppp
         else let new =
                  resolvents_sem M (HD (SND ppp))
                  (CONS (HD (SND ppp)) (FST ppp)) in
              insert (HD (SND ppp)) (FST ppp),
              ITLIST (incorporate (HD (SND ppp))) new (TL (SND ppp)))) =
        set_of_list used UNION
        (if SND (FST ppp,SND ppp) = []
         then Sub_SEM M (used,unused) n
         else HD (SND (FST ppp,SND ppp)) INSERT
              Sub_SEM M (used,unused) n) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),8,7,17;
        set_of_list (FST (step_sem M (FST ppp,SND ppp))) =
        set_of_list used UNION
        (if SND (FST ppp,SND ppp) = []
         then Sub_SEM M (used,unused) n
         else HD (SND (FST ppp,SND ppp)) INSERT
              Sub_SEM M (used,unused) n) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (PURE_REWRITE_TAC [step_sem]),8,7,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBST1_TAC
  (SYM (ISPEC (parse_term "ppp:(form->bool)list#(form->bool)list") PAIR))),8,7,19;
      set_of_list (FST (step_sem M (given_sem M n (used,unused)))) =
      set_of_list used UNION
      (if SND (given_sem M n (used,unused)) = []
       then Sub_SEM M (used,unused) n
       else HD (SND (given_sem M n (used,unused))) INSERT
            Sub_SEM M (used,unused) n) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "ppp = given_sem M n (used,unused)")),5,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Sub_SEM; given_sem; UNION_EMPTY]),5,20;
    !n.
    set_of_list (FST (given_sem M n (used,unused))) =
    set_of_list used UNION Sub_SEM M (used,unused) n [21]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Used_SEM; Unused_SEM]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let GIVEN_INVARIANT = Miz3_inline.prove
 (`!used unused.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c)
        ==> !n. (!c. c IN Used_SEM M(used,unused) n ==> clause c) /\
                (!c. c IN Unused_SEM M(used,unused) n ==> clause c) /\
                (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
                (Sub_SEM M (used,unused) n UNION Unused_SEM M(used,unused) n)
                 SUBSUMES
                 allntresolvents_sem M
                         (Sub_SEM M (used,unused) n)
                         (set_of_list(used) UNION Sub_SEM M (used,unused) n)`,
  ("@binding:Logic/givensem.ml:212:4:GIVEN_INVARIANT:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!used unused.
    (!c. MEM c used ==> clause c) /\ (!c. MEM c unused ==> clause c)
    ==> (!n.
             (!c. c IN Used_SEM M (used,unused) n ==> clause c) /\
             (!c. c IN Unused_SEM M (used,unused) n ==> clause c) /\
             (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
             Sub_SEM M (used,unused) n UNION
             Unused_SEM M (used,unused) n SUBSUMES
             allntresolvents_sem M (Sub_SEM M (used,unused) n)
             (set_of_list used UNION Sub_SEM M (used,unused) n)) [1]
proof
  let used unused be (form->bool)list;
  (!c. MEM c unused ==> clause c)
  ==> (!c. MEM c used ==> clause c)
  ==> (!n.
           (!c. c IN Used_SEM M (used,unused) n ==> clause c) /\
           (!c. c IN Unused_SEM M (used,unused) n ==> clause c) /\
           (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
           Sub_SEM M (used,unused) n UNION Unused_SEM M (used,unused) n SUBSUMES
           allntresolvents_sem M (Sub_SEM M (used,unused) n)
           (set_of_list used UNION Sub_SEM M (used,unused) n)) [2]
  proof
    assume !c. MEM c unused ==> clause c [3];
    assume !c. MEM c used ==> clause c [4];
    allresolvents_sem M {} (set_of_list used) = {} [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [allresolvents_sem; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),4,3;
    set_of_list unused SUBSUMES {} [6]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [SUBSUMES; NOT_IN_EMPTY]),4,3;
    set_of_list unused SUBSUMES allresolvents_sem M {} (set_of_list used) [7] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "allresolvents_sem M {} (set_of_list used) = {}")
  SUBST1_TAC),4,3,5,6;
    allntresolvents_sem M {} (set_of_list used) SUBSET
    allresolvents_sem M {} (set_of_list used) [8]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUBSET; allntresolvents_sem; IN_ELIM_THM]),4,3;
    allntresolvents_sem M {} (set_of_list used) SUBSUMES
    allntresolvents_sem M {} (set_of_list used) /\
    allntresolvents_sem M {} (set_of_list used) SUBSET
    allresolvents_sem M {} (set_of_list used) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSUMES_REFL]),4,3,8;
    ?s.
    s SUBSUMES allntresolvents_sem M {} (set_of_list used) /\
    s SUBSET allresolvents_sem M {} (set_of_list used) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "allntresolvents_sem M {} (set_of_list used)")),4,3,9;
    allresolvents_sem M {} (set_of_list used) SUBSUMES
    allntresolvents_sem M {} (set_of_list used) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUBSUMES_SUBSET),4,3,10;
    set_of_list unused SUBSUMES allresolvents_sem M {} (set_of_list used) /\
    allresolvents_sem M {} (set_of_list used) SUBSUMES
    allntresolvents_sem M {} (set_of_list used) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,7,11;
    (!c. c IN set_of_list unused ==> clause c) /\
    set_of_list unused SUBSUMES
    allresolvents_sem M {} (Used_SEM M (used,unused) 0) /\
    allresolvents_sem M {} (Used_SEM M (used,unused) 0) SUBSUMES
    allntresolvents_sem M {} (set_of_list used) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [Unused_SEM; given_sem; Used_SEM; IN_SET_OF_LIST]),4,3,12;
    ?t.
    (!c. c IN set_of_list unused ==> clause c) /\
    set_of_list unused SUBSUMES t /\
    t SUBSUMES allntresolvents_sem M {} (set_of_list used) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "allresolvents_sem M {} (Used_SEM M (used,unused) 0)")),4,3,13;
    set_of_list unused SUBSUMES allntresolvents_sem M {} (set_of_list used) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUBSUMES_TRANS),4,3,14;
    (!c. c IN Used_SEM M (used,unused) 0 ==> clause c) /\
    (!c. c IN Unused_SEM M (used,unused) 0 ==> clause c) /\
    (!c. c IN {} ==> clause c) /\
    Unused_SEM M (used,unused) 0 SUBSUMES
    allntresolvents_sem M {} (set_of_list used) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [Unused_SEM; given_sem; Used_SEM; IN_SET_OF_LIST; NOT_IN_EMPTY]),4,3,15;
    (!c. c IN Used_SEM M (used,unused) 0 ==> clause c) /\
    (!c. c IN Unused_SEM M (used,unused) 0 ==> clause c) /\
    (!c. c IN Sub_SEM M (used,unused) 0 ==> clause c) /\
    Sub_SEM M (used,unused) 0 UNION Unused_SEM M (used,unused) 0 SUBSUMES
    allntresolvents_sem M (Sub_SEM M (used,unused) 0)
    (set_of_list used UNION Sub_SEM M (used,unused) 0) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Sub_SEM; UNION_EMPTY]),4,3,16;
    !n.
    (!c. c IN Used_SEM M (used,unused) n ==> clause c) /\
    (!c. c IN Unused_SEM M (used,unused) n ==> clause c) /\
    (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
    Sub_SEM M (used,unused) n UNION Unused_SEM M (used,unused) n SUBSUMES
    allntresolvents_sem M (Sub_SEM M (used,unused) n)
    (set_of_list used UNION Sub_SEM M (used,unused) n)
    ==> (!c. c IN Used_SEM M (used,unused) (SUC n) ==> clause c) /\
    (!c. c IN Unused_SEM M (used,unused) (SUC n) ==> clause c) /\
    (!c. c IN Sub_SEM M (used,unused) (SUC n) ==> clause c) /\
    Sub_SEM M (used,unused) (SUC n) UNION
    Unused_SEM M (used,unused) (SUC n) SUBSUMES
    allntresolvents_sem M (Sub_SEM M (used,unused) (SUC n))
    (set_of_list used UNION Sub_SEM M (used,unused) (SUC n)) [18]
    proof
      let n be num;
      assume (!c. c IN Used_SEM M (used,unused) n ==> clause c) /\
             (!c. c IN Unused_SEM M (used,unused) n ==> clause c) /\
             (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
             Sub_SEM M (used,unused) n UNION
             Unused_SEM M (used,unused) n SUBSUMES
             allntresolvents_sem M (Sub_SEM M (used,unused) n)
             (set_of_list used UNION Sub_SEM M (used,unused) n) [19];
      !ppp.
          given_sem M n (used,unused) = ppp
          ==> (!c. c IN set_of_list (FST ppp) ==> clause c) /\
              (!c. c IN set_of_list (SND ppp) ==> clause c) /\
              (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
              Sub_SEM M (used,unused) n UNION set_of_list (SND ppp) SUBSUMES
              allntresolvents_sem M (Sub_SEM M (used,unused) n)
              (set_of_list used UNION Sub_SEM M (used,unused) n)
          ==> (!c.
                   c IN set_of_list (FST (step_sem M ppp)) ==> clause c) /\
              (!c.
                   c IN set_of_list (SND (step_sem M ppp)) ==> clause c) /\
              (!c.
                   c IN
                   (if SND ppp = []
                    then Sub_SEM M (used,unused) n
                    else HD (SND ppp) INSERT Sub_SEM M (used,unused) n)
                   ==> clause c) /\
              (if SND ppp = []
               then Sub_SEM M (used,unused) n
               else HD (SND ppp) INSERT Sub_SEM M (used,unused) n) UNION
              set_of_list (SND (step_sem M ppp)) SUBSUMES
              allntresolvents_sem M
              (if SND ppp = []
               then Sub_SEM M (used,unused) n
               else HD (SND ppp) INSERT Sub_SEM M (used,unused) n)
              (set_of_list used UNION
               (if SND ppp = []
                then Sub_SEM M (used,unused) n
                else HD (SND ppp) INSERT Sub_SEM M (used,unused) n)) [20]
      proof
        let ppp be (form->bool)list#(form->bool)list;
        assume given_sem M n (used,unused) = ppp [21];
        !used0.
            FST ppp = used0
            ==> (!c.
                     c IN set_of_list (FST (used0,SND ppp))
                     ==> clause c) /\
                (!c.
                     c IN set_of_list (SND (used0,SND ppp))
                     ==> clause c) /\
                (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
                Sub_SEM M (used,unused) n UNION
                set_of_list (SND (used0,SND ppp)) SUBSUMES
                allntresolvents_sem M (Sub_SEM M (used,unused) n)
                (set_of_list used UNION Sub_SEM M (used,unused) n)
            ==> (!c.
                     c IN
                     set_of_list (FST (step_sem M (used0,SND ppp)))
                     ==> clause c) /\
                (!c.
                     c IN
                     set_of_list (SND (step_sem M (used0,SND ppp)))
                     ==> clause c) /\
                (!c.
                     c IN
                     (if SND (used0,SND ppp) = []
                      then Sub_SEM M (used,unused) n
                      else HD (SND (used0,SND ppp)) INSERT
                           Sub_SEM M (used,unused) n)
                     ==> clause c) /\
                (if SND (used0,SND ppp) = []
                 then Sub_SEM M (used,unused) n
                 else HD (SND (used0,SND ppp)) INSERT
                      Sub_SEM M (used,unused) n) UNION
                set_of_list (SND (step_sem M (used0,SND ppp))) SUBSUMES
                allntresolvents_sem M
                (if SND (used0,SND ppp) = []
                 then Sub_SEM M (used,unused) n
                 else HD (SND (used0,SND ppp)) INSERT
                      Sub_SEM M (used,unused) n)
                (set_of_list used UNION
                 (if SND (used0,SND ppp) = []
                  then Sub_SEM M (used,unused) n
                  else HD (SND (used0,SND ppp)) INSERT
                       Sub_SEM M (used,unused) n)) [22]
        proof
          let used0 be (form->bool)list;
          assume FST ppp = used0 [23];
          !unused0.
              SND ppp = unused0
              ==> (!c.
                       c IN set_of_list (FST (used0,unused0))
                       ==> clause c) /\
                  (!c.
                       c IN set_of_list (SND (used0,unused0))
                       ==> clause c) /\
                  (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
                  Sub_SEM M (used,unused) n UNION
                  set_of_list (SND (used0,unused0)) SUBSUMES
                  allntresolvents_sem M (Sub_SEM M (used,unused) n)
                  (set_of_list used UNION Sub_SEM M (used,unused) n)
              ==> (!c.
                       c IN
                       set_of_list (FST (step_sem M (used0,unused0)))
                       ==> clause c) /\
                  (!c.
                       c IN
                       set_of_list (SND (step_sem M (used0,unused0)))
                       ==> clause c) /\
                  (!c.
                       c IN
                       (if SND (used0,unused0) = []
                        then Sub_SEM M (used,unused) n
                        else HD (SND (used0,unused0)) INSERT
                             Sub_SEM M (used,unused) n)
                       ==> clause c) /\
                  (if SND (used0,unused0) = []
                   then Sub_SEM M (used,unused) n
                   else HD (SND (used0,unused0)) INSERT
                        Sub_SEM M (used,unused) n) UNION
                  set_of_list (SND (step_sem M (used0,unused0))) SUBSUMES
                  allntresolvents_sem M
                  (if SND (used0,unused0) = []
                   then Sub_SEM M (used,unused) n
                   else HD (SND (used0,unused0)) INSERT
                        Sub_SEM M (used,unused) n)
                  (set_of_list used UNION
                   (if SND (used0,unused0) = []
                    then Sub_SEM M (used,unused) n
                    else HD (SND (used0,unused0)) INSERT
                         Sub_SEM M (used,unused) n)) [24]
          proof
            let unused0 be (form->bool)list;
            assume SND ppp = unused0 [25];
            !sub0.
                Sub_SEM M (used,unused) n = sub0
                ==> (!c. c IN set_of_list used0 ==> clause c) /\
                    (!c. c IN set_of_list unused0 ==> clause c) /\
                    (!c. c IN sub0 ==> clause c) /\
                    sub0 UNION set_of_list unused0 SUBSUMES
                    allntresolvents_sem M sub0
                    (set_of_list used UNION sub0)
                ==> (!c.
                         c IN
                         set_of_list (FST (step_sem M (used0,unused0)))
                         ==> clause c) /\
                    (!c.
                         c IN
                         set_of_list (SND (step_sem M (used0,unused0)))
                         ==> clause c) /\
                    (!c.
                         c IN
                         (if unused0 = []
                          then sub0
                          else HD unused0 INSERT sub0)
                         ==> clause c) /\
                    (if unused0 = []
                     then sub0
                     else HD unused0 INSERT sub0) UNION
                    set_of_list (SND (step_sem M (used0,unused0))) SUBSUMES
                    allntresolvents_sem M
                    (if unused0 = []
                     then sub0
                     else HD unused0 INSERT sub0)
                    (set_of_list used UNION
                     (if unused0 = []
                      then sub0
                      else HD unused0 INSERT sub0)) [26]
            proof
              let sub0 be (form->bool)->bool;
              assume Sub_SEM M (used,unused) n = sub0 [27];
              sub0 UNION set_of_list unused0 SUBSUMES
              allntresolvents_sem M sub0 (set_of_list used UNION sub0)
              ==> (!c. c IN sub0 ==> clause c)
              ==> (!c. c IN set_of_list unused0 ==> clause c)
              ==> (!c. c IN set_of_list used0 ==> clause c)
              ==> (!c.
                       c IN
                       set_of_list (FST (step_sem M (used0,unused0)))
                       ==> clause c) /\
                  (!c.
                       c IN
                       set_of_list (SND (step_sem M (used0,unused0)))
                       ==> clause c) /\
                  (!c.
                       c IN
                       (if unused0 = []
                        then sub0
                        else HD unused0 INSERT sub0)
                       ==> clause c) /\
                  (if unused0 = []
                   then sub0
                   else HD unused0 INSERT sub0) UNION
                  set_of_list (SND (step_sem M (used0,unused0))) SUBSUMES
                  allntresolvents_sem M
                  (if unused0 = []
                   then sub0
                   else HD unused0 INSERT sub0)
                  (set_of_list used UNION
                   (if unused0 = []
                    then sub0
                    else HD unused0 INSERT sub0)) [28]
              proof
                assume sub0 UNION set_of_list unused0 SUBSUMES
                       allntresolvents_sem M sub0
                       (set_of_list used UNION sub0) [29];
                assume !c. c IN sub0 ==> clause c [30];
                assume !c. c IN set_of_list unused0 ==> clause c [31];
                assume !c. c IN set_of_list used0 ==> clause c [32];
                sub0 UNION set_of_list ([] :(form->bool)list) SUBSUMES
                allntresolvents_sem M sub0
                (set_of_list used UNION sub0)
                ==> (!c. c IN sub0 ==> clause c)
                ==> (!c.
                         c IN set_of_list ([] :(form->bool)list)
                         ==> clause c)
                ==> (!c. c IN set_of_list used0 ==> clause c)
                ==> Sub_SEM M (used,unused) n = sub0
                ==> SND ppp = ([] :(form->bool)list)
                ==> (!c.
                         c IN
                         set_of_list
                         (FST
                         (if ([] :(form->bool)list) =
                             ([] :(form->bool)list)
                          then used0,([] :(form->bool)list)
                          else let new =
                                   resolvents_sem M
                                   (HD ([] :(form->bool)list))
                                   (CONS (HD ([] :(form->bool)list))
                                   used0) in
                               insert (HD ([] :(form->bool)list)) used0,
                               ITLIST
                               (incorporate
                               (HD ([] :(form->bool)list)))
                               new
                               (TL ([] :(form->bool)list))))
                         ==> clause c) /\
                    (!c.
                         c IN
                         set_of_list
                         (SND
                         (if ([] :(form->bool)list) =
                             ([] :(form->bool)list)
                          then used0,([] :(form->bool)list)
                          else let new =
                                   resolvents_sem M
                                   (HD ([] :(form->bool)list))
                                   (CONS (HD ([] :(form->bool)list))
                                   used0) in
                               insert (HD ([] :(form->bool)list)) used0,
                               ITLIST
                               (incorporate
                               (HD ([] :(form->bool)list)))
                               new
                               (TL ([] :(form->bool)list))))
                         ==> clause c) /\
                    (!c.
                         c IN
                         (if ([] :(form->bool)list) =
                             ([] :(form->bool)list)
                          then sub0
                          else HD ([] :(form->bool)list) INSERT sub0)
                         ==> clause c) /\
                    (if ([] :(form->bool)list) = ([] :(form->bool)list)
                     then sub0
                     else HD ([] :(form->bool)list) INSERT sub0) UNION
                    set_of_list
                    (SND
                    (if ([] :(form->bool)list) = ([] :(form->bool)list)
                     then used0,([] :(form->bool)list)
                     else let new =
                              resolvents_sem M
                              (HD ([] :(form->bool)list))
                              (CONS (HD ([] :(form->bool)list)) used0) in
                          insert (HD ([] :(form->bool)list)) used0,
                          ITLIST
                          (incorporate (HD ([] :(form->bool)list)))
                          new
                          (TL ([] :(form->bool)list)))) SUBSUMES
                    allntresolvents_sem M
                    (if ([] :(form->bool)list) = ([] :(form->bool)list)
                     then sub0
                     else HD ([] :(form->bool)list) INSERT sub0)
                    (set_of_list used UNION
                     (if ([] :(form->bool)list) =
                         ([] :(form->bool)list)
                      then sub0
                      else HD ([] :(form->bool)list) INSERT sub0)) [33]
                proof
                  assume sub0 UNION set_of_list [] SUBSUMES
                         allntresolvents_sem M sub0
                         (set_of_list used UNION sub0) [34];
                  assume !c. c IN sub0 ==> clause c [35];
                  assume !c. c IN set_of_list [] ==> clause c [36];
                  assume !c. c IN set_of_list used0 ==> clause c [37];
                  assume Sub_SEM M (used,unused) n = sub0 [38];
                  assume (SND ppp = []) [39];
                  (!c. c IN set_of_list used0 ==> clause c) /\
                  (!c. c IN set_of_list [] ==> clause c) /\
                  (!c. c IN sub0 ==> clause c) /\
                  sub0 UNION set_of_list [] SUBSUMES
                  allntresolvents_sem M sub0
                  (set_of_list used UNION sub0) [40]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [set_of_list; NOT_IN_EMPTY]),4,3,21,23,39,38,37,36,35,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,21,23,39,38,37,36,35,34,40;
                !cl cls.
                    sub0 UNION set_of_list (CONS cl cls) SUBSUMES
                    allntresolvents_sem M sub0
                    (set_of_list used UNION sub0)
                    ==> (!c. c IN sub0 ==> clause c)
                    ==> (!c.
                             c IN set_of_list (CONS cl cls)
                             ==> clause c)
                    ==> (!c. c IN set_of_list used0 ==> clause c)
                    ==> Sub_SEM M (used,unused) n = sub0
                    ==> SND ppp = CONS cl cls
                    ==> (!c.
                             c IN
                             set_of_list
                             (FST
                             (if CONS cl cls = []
                              then used0,CONS cl cls
                              else let new =
                                       resolvents_sem M
                                       (HD (CONS cl cls))
                                       (CONS (HD (CONS cl cls)) used0) in
                                   insert (HD (CONS cl cls)) used0,
                                   ITLIST
                                   (incorporate (HD (CONS cl cls)))
                                   new
                                   (TL (CONS cl cls))))
                             ==> clause c) /\
                        (!c.
                             c IN
                             set_of_list
                             (SND
                             (if CONS cl cls = []
                              then used0,CONS cl cls
                              else let new =
                                       resolvents_sem M
                                       (HD (CONS cl cls))
                                       (CONS (HD (CONS cl cls)) used0) in
                                   insert (HD (CONS cl cls)) used0,
                                   ITLIST
                                   (incorporate (HD (CONS cl cls)))
                                   new
                                   (TL (CONS cl cls))))
                             ==> clause c) /\
                        (!c.
                             c IN
                             (if CONS cl cls = []
                              then sub0
                              else HD (CONS cl cls) INSERT sub0)
                             ==> clause c) /\
                        (if CONS cl cls = []
                         then sub0
                         else HD (CONS cl cls) INSERT sub0) UNION
                        set_of_list
                        (SND
                        (if CONS cl cls = []
                         then used0,CONS cl cls
                         else let new =
                                  resolvents_sem M (HD (CONS cl cls))
                                  (CONS (HD (CONS cl cls)) used0) in
                              insert (HD (CONS cl cls)) used0,
                              ITLIST (incorporate (HD (CONS cl cls)))
                              new
                              (TL (CONS cl cls)))) SUBSUMES
                        allntresolvents_sem M
                        (if CONS cl cls = []
                         then sub0
                         else HD (CONS cl cls) INSERT sub0)
                        (set_of_list used UNION
                         (if CONS cl cls = []
                          then sub0
                          else HD (CONS cl cls) INSERT sub0)) [41]
                proof
                  let cl be form->bool;
                  let cls be (form->bool)list;
                  assume sub0 UNION set_of_list (CONS cl cls) SUBSUMES
                         allntresolvents_sem M sub0
                         (set_of_list used UNION sub0) [42];
                  assume !c. c IN sub0 ==> clause c [43];
                  assume !c.
                             c IN set_of_list (CONS cl cls)
                             ==> clause c [44];
                  assume !c. c IN set_of_list used0 ==> clause c [45];
                  assume Sub_SEM M (used,unused) n = sub0 [46];
                  assume SND ppp = CONS cl cls [47];
                  !new.
                      resolvents_sem M cl (CONS cl used0) = new
                      ==> (!c.
                               c IN
                               set_of_list
                               (FST
                               (let new = new in
                                insert cl used0,
                                ITLIST (incorporate cl) new cls))
                               ==> clause c) /\
                          (!c.
                               c IN
                               set_of_list
                               (SND
                               (let new = new in
                                insert cl used0,
                                ITLIST (incorporate cl) new cls))
                               ==> clause c) /\
                          (!c. c IN cl INSERT sub0 ==> clause c) /\
                          cl INSERT sub0 UNION
                          set_of_list
                          (SND
                          (insert cl used0,
                           ITLIST (incorporate cl) new cls)) SUBSUMES
                          allntresolvents_sem M (cl INSERT sub0)
                          (set_of_list used UNION cl INSERT sub0) [48]
                  proof
                    let new be (form->bool)list;
                    assume resolvents_sem M cl (CONS cl used0) = new [49];
                    (!c. c = cl \/ c IN set_of_list cls ==> clause c)
                    ==> clause cl [50]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,21,23,47,46,45,43,42,49;
                    (!c. c IN set_of_list (CONS cl cls) ==> clause c)
                    ==> clause cl [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list; IN_INSERT]),4,3,21,23,47,46,45,43,42,49,50;
                    clause cl [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!c. c IN set_of_list (CONS cl cls) ==> clause c")),4,3,21,23,47,46,45,44,43,42,49,51;
                    clause cl
                    ==> (!c.
                             c IN set_of_list (insert cl used0)
                             ==> clause c) /\
                        (!c.
                             c IN
                             set_of_list
                             (ITLIST (incorporate cl) new cls)
                             ==> clause c) /\
                        (!c. c IN cl INSERT sub0 ==> clause c) /\
                        cl INSERT sub0 UNION
                        set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                        allntresolvents_sem M (cl INSERT sub0)
                        (set_of_list used UNION cl INSERT sub0) [53]
                    proof
                      assume clause cl [54];
                      !c.
                          c IN set_of_list (insert cl used0)
                          ==> clause c [55]
                      proof
                        let c be form->bool;
                        MEM cl used0
                        ==> c IN set_of_list used0
                        ==> clause c [56]
                        proof
                          assume MEM cl used0 [57];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,57;
                        ~MEM cl used0
                        ==> c IN set_of_list (CONS cl used0)
                        ==> clause c [58]
                        proof
                          assume ~MEM cl used0 [59];
                          c = cl \/ c IN set_of_list used0 ==> clause c [60]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,59;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list; IN_INSERT]),4,3,21,23,47,46,45,44,43,42,49,54,59,60;
                        c IN
                        set_of_list
                        (if MEM cl used0 then used0 else CONS cl used0)
                        ==> clause c [61]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,21,23,47,46,45,44,43,42,49,54,56,58;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [insert_def]),4,3,21,23,47,46,45,44,43,42,49,54,61;
                      !c. c = cl \/ c IN sub0 ==> clause c [62]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,21,23,47,46,45,44,43,42,49,54;
                      !c. c IN cl INSERT sub0 ==> clause c [63]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list; IN_INSERT]),4,3,21,23,47,46,45,44,43,42,49,54,62;
                      !c. c = cl \/ c IN set_of_list used0 ==> clause c [64]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,21,23,47,46,45,44,43,42,49,54;
                      (!c. c IN {cl} ==> clause c) /\
                      (!c.
                           c IN cl INSERT set_of_list used0
                           ==> clause c) [65]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_INSERT; NOT_IN_EMPTY]),4,3,21,23,47,46,45,44,43,42,49,54,64;
                      FINITE {cl} /\
                      FINITE (cl INSERT set_of_list used0) /\
                      (!c. c IN {cl} ==> clause c) /\
                      (!c.
                           c IN cl INSERT set_of_list used0
                           ==> clause c) [66]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_RULES; FINITE_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,65;
                      FINITE
                      (allresolvents_sem M {cl}
                      (cl INSERT set_of_list used0)) [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALLRESOLVENTS_SEM_FINITE),4,3,21,23,47,46,45,44,43,42,49,54,66;
                      !c.
                          MEM c
                          (list_of_set
                          (allresolvents_sem M {cl}
                          (cl INSERT set_of_list used0))) =
                          (c IN
                           allresolvents_sem M {cl}
                           (cl INSERT set_of_list used0)) [68]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEM_LIST_OF_SET),4,3,21,23,47,46,45,44,43,42,49,54,67;
                      !c.
                          c IN
                          allresolvents_sem M {cl}
                          (cl INSERT set_of_list used0)
                          ==> clause c [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALLRESOLVENTS_SEM_CLAUSE),4,3,21,23,47,46,45,44,43,42,49,54,65;
                      !c.
                          MEM c
                          (list_of_set
                          (allresolvents_sem M {cl}
                          (cl INSERT set_of_list used0)))
                          ==> clause c [70] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!c. MEM c (list_of_set (allresolvents_sem M {cl}\n                                (cl INSERT set_of_list used0))) <=>\n                      c IN (allresolvents_sem M {cl}\n                             (cl INSERT set_of_list used0))")
  (fun th -> REWRITE_TAC [th])),4,3,21,23,47,46,45,44,43,42,49,54,68,69;
                      !c.
                          MEM c (resolvents_sem M cl (CONS cl used0))
                          ==> clause c [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolvents_sem; set_of_list]),4,3,21,23,47,46,45,44,43,42,49,54,70;
                      !c. MEM c new ==> clause c [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "new"),4,3,21,23,47,46,45,44,43,42,49,54,71;
                      (!c. MEM c new ==> clause c)
                      ==> (!c.
                               c IN
                               set_of_list
                               (ITLIST (incorporate cl) new cls)
                               ==> clause c) /\
                          cl INSERT sub0 UNION
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          allntresolvents_sem M (cl INSERT sub0)
                          (set_of_list used UNION cl INSERT sub0) [73]
                      proof
                        assume !c. MEM c new ==> clause c [74];
                        (!c. c = cl \/ MEM c cls ==> clause c)
                        ==> (!c. MEM c cls ==> clause c) [75]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,21,23,47,46,45,43,42,49,54;
                        (!c.
                             c IN set_of_list (CONS cl cls)
                             ==> clause c)
                        ==> (!c. MEM c cls ==> clause c) [76]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SET_OF_LIST; MEM]),4,3,21,23,47,46,45,43,42,49,54,75;
                        !c. MEM c cls ==> clause c [77]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!c. c IN set_of_list (CONS cl cls) ==> clause c")),4,3,21,23,47,46,45,44,43,42,49,54,76;
                        (!c. MEM c [] ==> clause c)
                        ==> (!c.
                                 MEM c (ITLIST (incorporate cl) [] cls)
                                 ==> clause c) [78]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; MEM]),4,3,21,23,47,46,45,44,43,42,49,54,77;
                        !h t.
                            ((!c. MEM c t ==> clause c)
                             ==> (!c.
                                      MEM c
                                      (ITLIST (incorporate cl) t cls)
                                      ==> clause c))
                            ==> (!c. MEM c (CONS h t) ==> clause c)
                            ==> (!c.
                                     MEM c
                                     (ITLIST (incorporate cl)
                                      (CONS h t)
                                     cls)
                                     ==> clause c) [79]
                        proof
                          let h be form->bool;
                          let t be (form->bool)list;
                          assume (!c. MEM c t ==> clause c)
                                 ==> (!c.
                                          MEM c
                                          (ITLIST (incorporate cl) t
                                          cls)
                                          ==> clause c) [80];
                          (!c. c = h \/ MEM c t ==> clause c)
                          ==> (!c.
                                   MEM c
                                   (incorporate cl h
                                   (ITLIST (incorporate cl) t cls))
                                   ==> clause c) [81]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INCORPORATE]),4,3,21,23,47,46,45,44,43,42,49,54,80;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; MEM]),4,3,21,23,47,46,45,44,43,42,49,54,80,81;
                        !more.
                            (!c. MEM c more ==> clause c)
                            ==> (!c.
                                     MEM c
                                     (ITLIST (incorporate cl) more cls)
                                     ==> clause c) [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,21,23,47,46,45,44,43,42,49,54,78,79;
                        (!c. MEM c new ==> clause c)
                        ==> (!c.
                                 MEM c
                                 (ITLIST (incorporate cl) new cls)
                                 ==> clause c) [83]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "new:(form->bool)list"), (parse_term "more:(form->bool)list"))),4,3,21,23,47,46,45,44,43,42,49,54,82;
                        !c.
                            MEM c (ITLIST (incorporate cl) new cls)
                            ==> clause c [84]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!c. MEM c new ==> clause c")),4,3,21,23,47,46,45,44,43,42,49,54,74,83;
                        !c.
                            c IN
                            set_of_list
                            (ITLIST (incorporate cl) new cls)
                            ==> clause c [85]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,74,84;
                        (!c.
                             c IN
                             set_of_list
                             (ITLIST (incorporate cl) new cls)
                             ==> clause c)
                        ==> cl INSERT sub0 UNION
                            set_of_list
                            (ITLIST (incorporate cl) new cls) SUBSUMES
                            allntresolvents_sem M (cl INSERT sub0)
                            (set_of_list used UNION cl INSERT sub0) [86]
                        proof
                          assume !c.
                                     c IN
                                     set_of_list
                                     (ITLIST (incorporate cl) new cls)
                                     ==> clause c [87];
                          !c.
                              (c = cl \/ c IN sub0) \/
                              c IN
                              set_of_list
                              (ITLIST (incorporate cl) new cls)
                              ==> clause c [88]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,74,87;
                          !c.
                              c IN
                              cl INSERT sub0 UNION
                              set_of_list
                              (ITLIST (incorporate cl) new cls)
                              ==> clause c [89]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_INSERT; NOT_IN_EMPTY]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,88;
                          !c.
                              c IN sub0 \/
                              c = cl \/
                              c IN
                              set_of_list
                              (ITLIST (incorporate cl) new cls)
                              ==> clause c [90]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,74,87;
                          !c.
                              c IN
                              sub0 UNION
                              cl INSERT
                              set_of_list
                              (ITLIST (incorporate cl) new cls)
                              ==> clause c [91]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_INSERT]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,90;
                          (!c.
                               c = cl \/ c IN set_of_list cls
                               ==> clause c)
                          ==> (!c. c IN set_of_list cls ==> clause c) [92]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,21,23,47,46,45,43,42,49,54;
                          (!c.
                               c IN set_of_list (CONS cl cls)
                               ==> clause c)
                          ==> (!c. c IN set_of_list cls ==> clause c) [93]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list; IN_INSERT]),4,3,21,23,47,46,45,43,42,49,54,92;
                          !c. c IN set_of_list cls ==> clause c [94]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!c. c IN set_of_list (CONS cl cls) ==> clause c")),4,3,21,23,47,46,45,44,43,42,49,54,93;
                          (!c. MEM c [] ==> clause c)
                          ==> (!c.
                                   c IN
                                   set_of_list
                                   (ITLIST (incorporate cl) [] cls)
                                   ==> clause c) /\
                              set_of_list
                              (ITLIST (incorporate cl) [] cls) SUBSUMES
                              set_of_list cls [95]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; MEM; SUBSUMES_REFL]),4,3,21,23,47,46,45,44,43,42,49,54,94;
                          !h t.
                              ((!c. MEM c t ==> clause c)
                               ==> (!c.
                                        c IN
                                        set_of_list
                                        (ITLIST (incorporate cl) t cls)
                                        ==> clause c) /\
                                   set_of_list
                                   (ITLIST (incorporate cl) t cls) SUBSUMES
                                   set_of_list cls)
                              ==> (!c. MEM c (CONS h t) ==> clause c)
                              ==> (!c.
                                       c IN
                                       set_of_list
                                       (ITLIST (incorporate cl)
                                        (CONS h t)
                                       cls)
                                       ==> clause c) /\
                                  set_of_list
                                  (ITLIST (incorporate cl) (CONS h t)
                                  cls) SUBSUMES
                                  set_of_list cls [96]
                          proof
                            let h be form->bool;
                            let t be (form->bool)list;
                            assume (!c. MEM c t ==> clause c)
                                   ==> (!c.
                                            c IN
                                            set_of_list
                                            (ITLIST (incorporate cl) t
                                            cls)
                                            ==> clause c) /\
                                       set_of_list
                                       (ITLIST (incorporate cl) t cls) SUBSUMES
                                       set_of_list cls [97];
                            (!c. c = h \/ MEM c t ==> clause c)
                            ==> (!c.
                                     c IN
                                     set_of_list
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls))
                                     ==> clause c) /\
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list cls [98]
                            proof
                              assume !c. c = h \/ MEM c t ==> clause c [99];
                              (!c.
                                   MEM c
                                   (ITLIST (incorporate cl) t cls)
                                   ==> clause c) /\
                              clause cl /\
                              clause h [100]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,97,99;
                              (!c.
                                   MEM c
                                   (incorporate cl h
                                   (ITLIST (incorporate cl) t cls))
                                   ==> clause c)
                              ==> set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) SUBSUMES
                                  set_of_list
                                  (ITLIST (incorporate cl) t cls) /\
                                  (tautologous h \/
                                   cl INSERT
                                   set_of_list
                                   (incorporate cl h
                                   (ITLIST (incorporate cl) t cls)) SUBSUMES
                                   set_of_list
                                   (CONS h
                                   (ITLIST (incorporate cl) t cls)))
                              ==> set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) SUBSUMES
                                  set_of_list cls [101]
                              proof
                                assume !c.
                                           MEM c
                                           (incorporate cl h
                                           (ITLIST (incorporate cl) t
                                           cls))
                                           ==> clause c [102];
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list
                                (ITLIST (incorporate cl) t cls)
                                ==> set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) SUBSUMES
                                    set_of_list cls [103]
                                proof
                                  assume set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls)) SUBSUMES
                                         set_of_list
                                         (ITLIST (incorporate cl) t
                                         cls) [104];
                                  !c.
                                      c IN
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls))
                                      ==> clause c [105]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,97,99,102,104;
                                  (!c.
                                       c IN
                                       set_of_list
                                       (incorporate cl h
                                       (ITLIST (incorporate cl) t cls))
                                       ==> clause c) /\
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) SUBSUMES
                                  set_of_list
                                  (ITLIST (incorporate cl) t cls) /\
                                  set_of_list
                                  (ITLIST (incorporate cl) t cls) SUBSUMES
                                  set_of_list cls [106]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,97,99,102,104,105;
                                  ?t'.
                                      (!c.
                                           c IN
                                           set_of_list
                                           (incorporate cl h
                                           (ITLIST (incorporate cl) t
                                           cls))
                                           ==> clause c) /\
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) SUBSUMES
                                      t' /\
                                      t' SUBSUMES set_of_list cls [107]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "set_of_list(ITLIST (incorporate cl) t cls)")),4,3,21,23,47,46,45,44,43,42,49,54,97,99,102,104,106;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_TRANS),4,3,21,23,47,46,45,44,43,42,49,54,97,99,102,104,107;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))),4,3,21,23,47,46,45,44,43,42,49,54,97,99,102,103;
                              (!c.
                                   MEM c
                                   (incorporate cl h
                                   (ITLIST (incorporate cl) t cls))
                                   ==> clause c) /\
                              set_of_list
                              (incorporate cl h
                              (ITLIST (incorporate cl) t cls)) SUBSUMES
                              set_of_list
                              (ITLIST (incorporate cl) t cls) /\
                              (tautologous h \/
                               cl INSERT
                               set_of_list
                               (incorporate cl h
                               (ITLIST (incorporate cl) t cls)) SUBSUMES
                               set_of_list
                               (CONS h (ITLIST (incorporate cl) t cls)))
                              ==> set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) SUBSUMES
                                  set_of_list cls [108]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,3,21,23,47,46,45,44,43,42,49,54,97,99,101;
                              (!c.
                                   MEM c
                                   (incorporate cl h
                                   (ITLIST (incorporate cl) t cls))
                                   ==> clause c) /\
                              set_of_list
                              (incorporate cl h
                              (ITLIST (incorporate cl) t cls)) SUBSUMES
                              set_of_list
                              (ITLIST (incorporate cl) t cls) /\
                              (tautologous h \/
                               cl INSERT
                               set_of_list
                               (incorporate cl h
                               (ITLIST (incorporate cl) t cls)) SUBSUMES
                               set_of_list
                               (CONS h (ITLIST (incorporate cl) t cls)))
                              ==> (!c.
                                       c IN
                                       set_of_list
                                       (incorporate cl h
                                       (ITLIST (incorporate cl) t cls))
                                       ==> clause c) /\
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) SUBSUMES
                                  set_of_list cls [109]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,97,99,108;
                              ((!c.
                                    MEM c
                                    (ITLIST (incorporate cl) t cls)
                                    ==> clause c) /\
                               clause cl /\
                               clause h
                               ==> (!c.
                                        MEM c
                                        (incorporate cl h
                                        (ITLIST (incorporate cl) t cls))
                                        ==> clause c) /\
                                   set_of_list
                                   (incorporate cl h
                                   (ITLIST (incorporate cl) t cls)) SUBSUMES
                                   set_of_list
                                   (ITLIST (incorporate cl) t cls) /\
                                   (tautologous h \/
                                    cl INSERT
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) SUBSUMES
                                    set_of_list
                                    (CONS h
                                    (ITLIST (incorporate cl) t cls))))
                              ==> (!c.
                                       c IN
                                       set_of_list
                                       (incorporate cl h
                                       (ITLIST (incorporate cl) t cls))
                                       ==> clause c) /\
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) SUBSUMES
                                  set_of_list cls [110]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,21,23,47,46,45,44,43,42,49,54,97,99,100,109;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "cl:form->bool";
     parse_term "h:form->bool";
     parse_term "ITLIST (incorporate cl) t cls"] INCORPORATE)),4,3,21,23,47,46,45,44,43,42,49,54,97,99,110;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; MEM; SUBSUMES_REFL]),4,3,21,23,47,46,45,44,43,42,49,54,97,98;
                          !added.
                              (!c. MEM c added ==> clause c)
                              ==> (!c.
                                       c IN
                                       set_of_list
                                       (ITLIST (incorporate cl) added
                                       cls)
                                       ==> clause c) /\
                                  set_of_list
                                  (ITLIST (incorporate cl) added cls) SUBSUMES
                                  set_of_list cls [111]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,21,23,47,46,45,44,43,42,49,54,95,96;
                          (!c. MEM c new ==> clause c)
                          ==> (!c.
                                   c IN
                                   set_of_list
                                   (ITLIST (incorporate cl) new cls)
                                   ==> clause c) /\
                              set_of_list
                              (ITLIST (incorporate cl) new cls) SUBSUMES
                              set_of_list cls [112]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "new:(form->bool)list"),
    (parse_term "added:(form->bool)list"))),4,3,21,23,47,46,45,44,43,42,49,54,111;
                          (!c.
                               c IN
                               set_of_list
                               (ITLIST (incorporate cl) new cls)
                               ==> clause c)
                          ==> (!c. MEM c new ==> clause c)
                          ==> set_of_list
                              (ITLIST (incorporate cl) new cls) SUBSUMES
                              set_of_list cls [113]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> a /\\ c) ==> a ==> b ==> c"))),4,3,21,23,47,46,45,44,43,42,49,54,112;
                          (!c. MEM c new ==> clause c)
                          ==> set_of_list
                              (ITLIST (incorporate cl) new cls) SUBSUMES
                              set_of_list cls [114]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!c. c IN set_of_list (ITLIST (incorporate cl) new cls)\n                     ==> clause c")),4,3,21,23,47,46,45,44,43,42,49,54,87,113;
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          set_of_list cls [115]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!c. MEM c new ==> clause c")),4,3,21,23,47,46,45,44,43,42,49,54,74,87,114;
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          set_of_list cls /\
                          {cl} SUBSUMES {cl} [116]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES_REFL]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,115;
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          set_of_list cls UNION {cl} [117]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_UNION),4,3,21,23,47,46,45,44,43,42,49,54,74,87,116;
                          cl INSERT
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          cl INSERT set_of_list cls [118]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 = prove ((parse_term \"x INSERT s = s UNION {x}\"), (SET_TAC [])) in\nONCE_REWRITE_TAC [lemma1]"),4,3,21,23,47,46,45,44,43,42,49,54,74,87,117;
                          cl INSERT
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          set_of_list (CONS cl cls) [119]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,118;
                          sub0 SUBSUMES sub0 /\
                          cl INSERT
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          set_of_list (CONS cl cls) [120]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES_REFL]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,119;
                          sub0 UNION
                          cl INSERT
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          sub0 UNION set_of_list (CONS cl cls) [121]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_UNION),4,3,21,23,47,46,45,44,43,42,49,54,74,87,120;
                          (!c.
                               c IN
                               sub0 UNION
                               cl INSERT
                               set_of_list
                               (ITLIST (incorporate cl) new cls)
                               ==> clause c) /\
                          sub0 UNION
                          cl INSERT
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          sub0 UNION set_of_list (CONS cl cls) [122]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,23,47,46,45,44,43,42,49,54,74,87,91,121;
                          (!c.
                               c IN
                               sub0 UNION
                               cl INSERT
                               set_of_list
                               (ITLIST (incorporate cl) new cls)
                               ==> clause c) /\
                          sub0 UNION
                          cl INSERT
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          sub0 UNION set_of_list (CONS cl cls) /\
                          sub0 UNION set_of_list (CONS cl cls) SUBSUMES
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) [123]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,74,87,122;
                          ?t.
                              (!c.
                                   c IN
                                   sub0 UNION
                                   cl INSERT
                                   set_of_list
                                   (ITLIST (incorporate cl) new cls)
                                   ==> clause c) /\
                              sub0 UNION
                              cl INSERT
                              set_of_list
                              (ITLIST (incorporate cl) new cls) SUBSUMES
                              t /\
                              t SUBSUMES
                              allntresolvents_sem M sub0
                              (set_of_list used UNION sub0) [124]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sub0 UNION set_of_list(CONS (cl:form->bool) cls)")),4,3,21,23,47,46,45,44,43,42,49,54,74,87,123;
                          sub0 UNION
                          cl INSERT
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) [125]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_TRANS),4,3,21,23,47,46,45,44,43,42,49,54,74,87,124;
                          sub0 UNION
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) [126]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 = prove ((parse_term \"x INSERT s = s UNION {x}\"), (SET_TAC [])) in\nREWRITE_TAC [GSYM lemma1]"),4,3,21,23,47,46,45,44,43,42,49,54,74,87,125;
                          set_of_list used UNION
                          Sub_SEM M (used,unused) n =
                          Used_SEM M (used,unused) n [127]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [USED_SUB]),4,3,21,23,47,46,45,44,43,42,49,54,74,87;
                          set_of_list used UNION
                          Sub_SEM M (used,unused) n =
                          set_of_list
                          (FST (given_sem M n (used,unused))) [128]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM Used_SEM]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,127;
                          set_of_list used UNION sub0 =
                          set_of_list used0 [129]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["sub0"; "used0"; "ppp"]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,128;
                          set_of_list
                          (list_of_set
                          (allresolvents_sem M {cl}
                          (cl INSERT set_of_list used0))) =
                          allresolvents_sem M {cl}
                          (cl INSERT set_of_list used0) [130]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SET_OF_LIST_OF_SET),4,3,21,23,47,46,45,44,43,42,49,54,74,87,67;
                          set_of_list
                          (list_of_set
                          (allresolvents_sem M {cl}
                          (set_of_list (CONS cl used0)))) =
                          allresolvents_sem M {cl}
                          (set_of_list (CONS cl used0)) [131]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,130;
                          !x.
                              (x IN
                               allresolvents_sem M {cl}
                               (set_of_list used0 UNION {cl}) /\
                               ~tautologous x) =
                              (x IN
                               allresolvents_sem M {cl}
                               (cl INSERT set_of_list used0) /\
                               ~tautologous x) [132]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (exec_tactic "let lemma1 = prove ((parse_term \"x INSERT s = s UNION {x}\"), (SET_TAC [])) in\nREWRITE_TAC [GSYM lemma1]"),4,3,21,23,47,46,45,44,43,42,49,54,74,87;
                          allntresolvents_sem M {cl}
                          (set_of_list used0 UNION {cl}) =
                          {x | x IN
                               allresolvents_sem M {cl}
                               (set_of_list (CONS cl used0)) /\
                               ~tautologous x} [133]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; allntresolvents_sem; IN_ELIM_THM; set_of_list]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,132;
                          allntresolvents_sem M {cl}
                          (set_of_list used0 UNION {cl}) =
                          {x | x IN
                               set_of_list
                               (list_of_set
                               (allresolvents_sem M {cl}
                               (set_of_list (CONS cl used0)))) /\
                               ~tautologous x} [134] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "set_of_list(list_of_set\n                        (allresolvents_sem M {cl}\n                                       (set_of_list(CONS cl used0)))) =\n                  allresolvents_sem M {cl} (set_of_list(CONS cl used0))")
  SUBST1_TAC),4,3,21,23,47,46,45,44,43,42,49,54,74,87,131,133;
                          allntresolvents_sem M {cl}
                          (set_of_list used0 UNION {cl}) =
                          {x | x IN
                               set_of_list
                               (resolvents_sem M cl (CONS cl used0)) /\
                               ~tautologous x} [135]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [resolvents_sem]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,134;
                          allntresolvents_sem M {cl}
                          (set_of_list used0 UNION {cl}) =
                          {x | x IN set_of_list new /\ ~tautologous x} [136]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "new"),4,3,21,23,47,46,45,44,43,42,49,54,74,87,135;
                          allntresolvents_sem M {cl}
                          (set_of_list used0 UNION {cl}) =
                          set_of_list (FILTER (\c. ~tautologous c) new) [137]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_OF_LIST_FILTER]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,136;
                          ((!c. c IN set_of_list cls ==> clause c) /\
                          set_of_list cls UNION {cl} SUBSUMES
                          set_of_list []) [138]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list; SUBSUMES; NOT_IN_EMPTY]),4,3,21,23,47,46,45,44,43,42,49,54,94;
                          (!c. MEM c [] ==> clause c)
                          ==> (!c.
                                   c IN
                                   set_of_list
                                   (ITLIST (incorporate cl) [] cls)
                                   ==> clause c) /\
                              set_of_list
                              (ITLIST (incorporate cl) [] cls) UNION
                              {cl} SUBSUMES
                              set_of_list
                              (FILTER (\c. ~tautologous c) []) [139]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; MEM; FILTER]),4,3,21,23,47,46,45,44,43,42,49,54,138;
                          !h t.
                              ((!c. MEM c t ==> clause c)
                               ==> (!c.
                                        c IN
                                        set_of_list
                                        (ITLIST (incorporate cl) t cls)
                                        ==> clause c) /\
                                   set_of_list
                                   (ITLIST (incorporate cl) t cls) UNION
                                   {cl} SUBSUMES
                                   set_of_list
                                   (FILTER (\c. ~tautologous c) t))
                              ==> (!c. MEM c (CONS h t) ==> clause c)
                              ==> (!c.
                                       c IN
                                       set_of_list
                                       (ITLIST (incorporate cl)
                                        (CONS h t)
                                       cls)
                                       ==> clause c) /\
                                  set_of_list
                                  (ITLIST (incorporate cl) (CONS h t)
                                  cls) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (FILTER (\c. ~tautologous c)
                                  (CONS h t)) [140]
                          proof
                            let h be form->bool;
                            let t be (form->bool)list;
                            assume (!c. MEM c t ==> clause c)
                                   ==> (!c.
                                            c IN
                                            set_of_list
                                            (ITLIST (incorporate cl) t
                                            cls)
                                            ==> clause c) /\
                                       set_of_list
                                       (ITLIST (incorporate cl) t cls) UNION
                                       {cl} SUBSUMES
                                       set_of_list
                                       (FILTER (\c. ~tautologous c) t) [141];
                            (!c. c = h \/ MEM c t ==> clause c)
                            ==> (!c.
                                     c IN
                                     set_of_list
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls))
                                     ==> clause c) /\
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) UNION
                                {cl} SUBSUMES
                                set_of_list
                                (if ~tautologous h
                                 then CONS h
                                      (FILTER (\c. ~tautologous c) t)
                                 else FILTER (\c. ~tautologous c) t) [142]
                            proof
                              assume !c. c = h \/ MEM c t ==> clause c [143];
                              tautologous h
                              ==> (!c.
                                       c IN
                                       set_of_list
                                       (incorporate cl h
                                       (ITLIST (incorporate cl) t cls))
                                       ==> clause c) /\
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (if ~tautologous h
                                   then CONS h
                                        (FILTER (\c. ~tautologous c) t)
                                   else FILTER (\c. ~tautologous c) t) [144]
                              proof
                                assume tautologous h [145];
                                (!c.
                                     MEM c
                                     (ITLIST (incorporate cl) t cls)
                                     ==> clause c) /\
                                clause cl /\
                                clause h [146]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145;
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list
                                (ITLIST (incorporate cl) t cls)
                                ==> (!c.
                                         MEM c
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c)
                                ==> (!c.
                                         c IN
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c) /\
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) UNION
                                    {cl} SUBSUMES
                                    set_of_list
                                    (FILTER (\c. ~tautologous c) t) [147]
                                proof
                                  assume set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls)) SUBSUMES
                                         set_of_list
                                         (ITLIST (incorporate cl) t
                                         cls) [148];
                                  assume !c.
                                             MEM c
                                             (incorporate cl h
                                             (ITLIST (incorporate cl) t
                                             cls))
                                             ==> clause c [149];
                                  !c.
                                      MEM c
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) \/
                                      c = cl
                                      ==> clause c [150]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,149,148;
                                  !c.
                                      c IN
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) UNION
                                      {cl}
                                      ==> clause c [151]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; NOT_IN_EMPTY; IN_INSERT; IN_ELIM_THM; IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,149,148,150;
                                  (!c.
                                       c IN
                                       set_of_list
                                       (incorporate cl h
                                       (ITLIST (incorporate cl) t cls)) UNION
                                       {cl}
                                       ==> clause c) /\
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (ITLIST (incorporate cl) t cls) UNION
                                  {cl} /\
                                  set_of_list
                                  (ITLIST (incorporate cl) t cls) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (FILTER (\c. ~tautologous c) t) [152]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUBSUMES_UNION; SUBSUMES_REFL]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,149,148,151;
                                  ?t'.
                                      (!c.
                                           c IN
                                           set_of_list
                                           (incorporate cl h
                                           (ITLIST (incorporate cl) t
                                           cls)) UNION
                                           {cl}
                                           ==> clause c) /\
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) UNION
                                      {cl} SUBSUMES
                                      t' /\
                                      t' SUBSUMES
                                      set_of_list
                                      (FILTER (\c. ~tautologous c) t) [153]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "set_of_list (ITLIST (incorporate cl) t cls) UNION {cl}")),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,149,148,152;
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (FILTER (\c. ~tautologous c) t) [154]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_TRANS),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,149,148,153;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,149,148,154;
                                (!c.
                                     MEM c
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls))
                                     ==> clause c) /\
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list
                                (ITLIST (incorporate cl) t cls)
                                ==> (!c.
                                         c IN
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c) /\
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) UNION
                                    {cl} SUBSUMES
                                    set_of_list
                                    (FILTER (\c. ~tautologous c) t) [155]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,147;
                                (!c.
                                     MEM c
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls))
                                     ==> clause c) /\
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list
                                (ITLIST (incorporate cl) t cls) /\
                                (tautologous h \/
                                 cl INSERT
                                 set_of_list
                                 (incorporate cl h
                                 (ITLIST (incorporate cl) t cls)) SUBSUMES
                                 set_of_list
                                 (CONS h
                                 (ITLIST (incorporate cl) t cls)))
                                ==> (!c.
                                         c IN
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c) /\
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) UNION
                                    {cl} SUBSUMES
                                    set_of_list
                                    (FILTER (\c. ~tautologous c) t) [156]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,155;
                                ((!c.
                                      MEM c
                                      (ITLIST (incorporate cl) t cls)
                                      ==> clause c) /\
                                 clause cl /\
                                 clause h
                                 ==> (!c.
                                          MEM c
                                          (incorporate cl h
                                          (ITLIST (incorporate cl) t
                                          cls))
                                          ==> clause c) /\
                                     set_of_list
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls)) SUBSUMES
                                     set_of_list
                                     (ITLIST (incorporate cl) t cls) /\
                                     (tautologous h \/
                                      cl INSERT
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) SUBSUMES
                                      set_of_list
                                      (CONS h
                                      (ITLIST (incorporate cl) t cls))))
                                ==> (!c.
                                         c IN
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c) /\
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) UNION
                                    {cl} SUBSUMES
                                    set_of_list
                                    (FILTER (\c. ~tautologous c) t) [157]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,146,156;
                                (!c.
                                     c IN
                                     set_of_list
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls))
                                     ==> clause c) /\
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) UNION
                                {cl} SUBSUMES
                                set_of_list
                                (FILTER (\c. ~tautologous c) t) [158]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "cl:form->bool";
     parse_term "h:form->bool";
     parse_term "ITLIST (incorporate cl) t cls"] INCORPORATE)),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,157;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,141,143,145,158;
                              ~tautologous h
                              ==> (!c.
                                       c IN
                                       set_of_list
                                       (incorporate cl h
                                       (ITLIST (incorporate cl) t cls))
                                       ==> clause c) /\
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (if ~tautologous h
                                   then CONS h
                                        (FILTER (\c. ~tautologous c) t)
                                   else FILTER (\c. ~tautologous c) t) [159]
                              proof
                                assume ~tautologous h [160];
                                (!c.
                                     MEM c
                                     (ITLIST (incorporate cl) t cls)
                                     ==> clause c) /\
                                clause cl /\
                                clause h [161]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160;
                                cl INSERT
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list
                                (CONS h
                                (ITLIST (incorporate cl) t cls))
                                ==> set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) SUBSUMES
                                    set_of_list
                                    (ITLIST (incorporate cl) t cls)
                                ==> (!c.
                                         MEM c
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c)
                                ==> (!c.
                                         c IN
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c) /\
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) UNION
                                    {cl} SUBSUMES
                                    set_of_list
                                    (CONS h
                                    (FILTER (\c. ~tautologous c) t)) [162]
                                proof
                                  assume cl INSERT
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls)) SUBSUMES
                                         set_of_list
                                         (CONS h
                                         (ITLIST (incorporate cl) t
                                         cls)) [163];
                                  assume set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls)) SUBSUMES
                                         set_of_list
                                         (ITLIST (incorporate cl) t
                                         cls) [164];
                                  assume !c.
                                             MEM c
                                             (incorporate cl h
                                             (ITLIST (incorporate cl) t
                                             cls))
                                             ==> clause c [165];
                                  !c.
                                      c IN
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls))
                                      ==> clause c [166]
                                  proof
                                    let c be form->bool;
                                    assume c IN
                                           set_of_list
                                           (incorporate cl h
                                           (ITLIST (incorporate cl) t
                                           cls)) [167];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,167;
                                  !c. c = cl ==> clause c [168]
                                  proof
                                    let c be form->bool;
                                    assume c = cl [169];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,169;
                                  !c.
                                      c IN
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) \/
                                      c = cl
                                      ==> clause c [170]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,166,168;
                                  !c.
                                      c IN
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) UNION
                                      {cl}
                                      ==> clause c [171]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; IN_UNION]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,170;
                                  cl INSERT
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (CONS h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} [172]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSUMES_UNION; SUBSUMES_REFL]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163;
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (CONS h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} [173]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma4 =\n  prove ((parse_term \"s UNION {x} = (x INSERT s) UNION {x}\"), (SET_TAC [])) in\nGEN_REWRITE_TAC LAND_CONV [lemma4]"),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,172;
                                  set_of_list
                                  (ITLIST (incorporate cl) t cls) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (FILTER (\c. ~tautologous c) t) [174]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163;
                                  set_of_list
                                  (ITLIST (incorporate cl) t cls) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (FILTER (\c. ~tautologous c) t) /\
                                  {h} SUBSUMES {h} [175]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES_REFL]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,174;
                                  (set_of_list
                                   (ITLIST (incorporate cl) t cls) UNION
                                   {cl}) UNION
                                  {h} SUBSUMES
                                  set_of_list
                                  (FILTER (\c. ~tautologous c) t) UNION
                                  {h} [176]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_UNION),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,175;
                                  (set_of_list
                                   (ITLIST (incorporate cl) t cls) UNION
                                   {cl}) UNION
                                  {h} SUBSUMES
                                  h INSERT
                                  set_of_list
                                  (FILTER (\c. ~tautologous c) t) [177]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 = prove ((parse_term \"x INSERT s = s UNION {x}\"), (SET_TAC [])) in\nGEN_REWRITE_TAC RAND_CONV [lemma1]"),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,176;
                                  h INSERT
                                  set_of_list
                                  (ITLIST (incorporate cl) t cls) UNION
                                  {cl} SUBSUMES
                                  h INSERT
                                  set_of_list
                                  (FILTER (\c. ~tautologous c) t) [178]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma5 =\n  prove\n    ((parse_term \"(h INSERT s) UNION t = (s UNION t) UNION {h}\"),\n      (SET_TAC [])) in\nONCE_REWRITE_TAC [lemma5]"),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,177;
                                  set_of_list
                                  (CONS h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (CONS h
                                  (FILTER (\c. ~tautologous c) t)) [179]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,178;
                                  (!c.
                                       c IN
                                       set_of_list
                                       (incorporate cl h
                                       (ITLIST (incorporate cl) t cls)) UNION
                                       {cl}
                                       ==> clause c) /\
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (CONS h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} /\
                                  set_of_list
                                  (CONS h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (CONS h
                                  (FILTER (\c. ~tautologous c) t)) [180]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,171,173,179;
                                  ?t'.
                                      (!c.
                                           c IN
                                           set_of_list
                                           (incorporate cl h
                                           (ITLIST (incorporate cl) t
                                           cls)) UNION
                                           {cl}
                                           ==> clause c) /\
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) UNION
                                      {cl} SUBSUMES
                                      t' /\
                                      t' SUBSUMES
                                      set_of_list
                                      (CONS h
                                      (FILTER (\c. ~tautologous c) t)) [181]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "set_of_list(CONS h (ITLIST (incorporate cl) t cls)) UNION {cl}")),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,180;
                                  set_of_list
                                  (incorporate cl h
                                  (ITLIST (incorporate cl) t cls)) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (CONS h
                                  (FILTER (\c. ~tautologous c) t)) [182]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_TRANS),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,181;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_SET_OF_LIST]),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,165,164,163,182;
                                (!c.
                                     MEM c
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls))
                                     ==> clause c) /\
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list
                                (ITLIST (incorporate cl) t cls) /\
                                cl INSERT
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list
                                (CONS h
                                (ITLIST (incorporate cl) t cls))
                                ==> (!c.
                                         c IN
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c) /\
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) UNION
                                    {cl} SUBSUMES
                                    set_of_list
                                    (CONS h
                                    (FILTER (\c. ~tautologous c) t)) [183]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,162;
                                (!c.
                                     MEM c
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls))
                                     ==> clause c) /\
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) SUBSUMES
                                set_of_list
                                (ITLIST (incorporate cl) t cls) /\
                                (tautologous h \/
                                 cl INSERT
                                 set_of_list
                                 (incorporate cl h
                                 (ITLIST (incorporate cl) t cls)) SUBSUMES
                                 set_of_list
                                 (CONS h
                                 (ITLIST (incorporate cl) t cls)))
                                ==> (!c.
                                         c IN
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c) /\
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) UNION
                                    {cl} SUBSUMES
                                    set_of_list
                                    (CONS h
                                    (FILTER (\c. ~tautologous c) t)) [184]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,183;
                                ((!c.
                                      MEM c
                                      (ITLIST (incorporate cl) t cls)
                                      ==> clause c) /\
                                 clause cl /\
                                 clause h
                                 ==> (!c.
                                          MEM c
                                          (incorporate cl h
                                          (ITLIST (incorporate cl) t
                                          cls))
                                          ==> clause c) /\
                                     set_of_list
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls)) SUBSUMES
                                     set_of_list
                                     (ITLIST (incorporate cl) t cls) /\
                                     (tautologous h \/
                                      cl INSERT
                                      set_of_list
                                      (incorporate cl h
                                      (ITLIST (incorporate cl) t cls)) SUBSUMES
                                      set_of_list
                                      (CONS h
                                      (ITLIST (incorporate cl) t cls))))
                                ==> (!c.
                                         c IN
                                         set_of_list
                                         (incorporate cl h
                                         (ITLIST (incorporate cl) t
                                         cls))
                                         ==> clause c) /\
                                    set_of_list
                                    (incorporate cl h
                                    (ITLIST (incorporate cl) t cls)) UNION
                                    {cl} SUBSUMES
                                    set_of_list
                                    (CONS h
                                    (FILTER (\c. ~tautologous c) t)) [185]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,161,184;
                                (!c.
                                     c IN
                                     set_of_list
                                     (incorporate cl h
                                     (ITLIST (incorporate cl) t cls))
                                     ==> clause c) /\
                                set_of_list
                                (incorporate cl h
                                (ITLIST (incorporate cl) t cls)) UNION
                                {cl} SUBSUMES
                                set_of_list
                                (CONS h
                                (FILTER (\c. ~tautologous c) t)) [186]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "cl:form->bool";
     parse_term "h:form->bool";
     parse_term "ITLIST (incorporate cl) t cls"] INCORPORATE)),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,185;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,3,21,23,47,46,45,44,43,42,49,54,141,143,160,186;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "tautologous h")),4,3,21,23,47,46,45,44,43,42,49,54,141,143,144,159;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; MEM; FILTER]),4,3,21,23,47,46,45,44,43,42,49,54,141,142;
                          !added.
                              (!c. MEM c added ==> clause c)
                              ==> (!c.
                                       c IN
                                       set_of_list
                                       (ITLIST (incorporate cl) added
                                       cls)
                                       ==> clause c) /\
                                  set_of_list
                                  (ITLIST (incorporate cl) added cls) UNION
                                  {cl} SUBSUMES
                                  set_of_list
                                  (FILTER (\c. ~tautologous c) added) [187]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,21,23,47,46,45,44,43,42,49,54,139,140;
                          (!c. MEM c new ==> clause c)
                          ==> (!c.
                                   c IN
                                   set_of_list
                                   (ITLIST (incorporate cl) new cls)
                                   ==> clause c) /\
                              set_of_list
                              (ITLIST (incorporate cl) new cls) UNION
                              {cl} SUBSUMES
                              set_of_list
                              (FILTER (\c. ~tautologous c) new) [188]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "new:(form->bool)list"),
    (parse_term "added:(form->bool)list"))),4,3,21,23,47,46,45,44,43,42,49,54,187;
                          (!c.
                               c IN
                               set_of_list
                               (ITLIST (incorporate cl) new cls)
                               ==> clause c)
                          ==> (!c. MEM c new ==> clause c)
                          ==> set_of_list
                              (ITLIST (incorporate cl) new cls) UNION
                              {cl} SUBSUMES
                              set_of_list
                              (FILTER (\c. ~tautologous c) new) [189]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> a /\\ c) ==> a ==> b ==> c"))),4,3,21,23,47,46,45,44,43,42,49,54,188;
                          (!c. MEM c new ==> clause c)
                          ==> set_of_list
                              (ITLIST (incorporate cl) new cls) UNION
                              {cl} SUBSUMES
                              set_of_list
                              (FILTER (\c. ~tautologous c) new) [190]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!c. c IN set_of_list (ITLIST (incorporate cl) new cls)\n                     ==> clause c")),4,3,21,23,47,46,45,44,43,42,49,54,87,189;
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          set_of_list (FILTER (\c. ~tautologous c) new) [191]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!c. MEM c new ==> clause c")),4,3,21,23,47,46,45,44,43,42,49,54,74,87,190;
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          allntresolvents_sem M {cl}
                          (set_of_list used0 UNION {cl}) [192] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "allntresolvents_sem M {cl} (set_of_list used0 UNION {cl}) =\n    set_of_list(FILTER (\\c. ~(tautologous c)) new)")
  SUBST1_TAC),4,3,21,23,47,46,45,44,43,42,49,54,74,87,137,191;
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          allntresolvents_sem M {cl}
                          ((set_of_list used UNION sub0) UNION {cl}) [193] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "set_of_list(used:(form->bool)list) UNION sub0 =\n                set_of_list(used0)")
  SUBST1_TAC),4,3,21,23,47,46,45,44,43,42,49,54,74,87,129,192;
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          allntresolvents_sem M {cl}
                          (set_of_list used UNION sub0 UNION {cl}) [194]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM UNION_ASSOC]),4,3,21,23,47,46,45,44,43,42,49,54,74,87,193;
                          sub0 UNION
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) /\
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          allntresolvents_sem M {cl}
                          (set_of_list used UNION sub0 UNION {cl}) [195]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,23,47,46,45,44,43,42,49,54,74,87,126,194;
                          (sub0 UNION
                           set_of_list
                           (ITLIST (incorporate cl) new cls) UNION
                           {cl}) UNION
                          set_of_list (ITLIST (incorporate cl) new cls) UNION
                          {cl} SUBSUMES
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) UNION
                          allntresolvents_sem M {cl}
                          (set_of_list used UNION sub0 UNION {cl}) [196]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_UNION),4,3,21,23,47,46,45,44,43,42,49,54,74,87,195;
                          cl INSERT sub0 UNION
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) UNION
                          allntresolvents_sem M {cl}
                          (set_of_list used UNION sub0 UNION {cl}) [197]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"(x INSERT s) UNION t = (s UNION (t UNION {x})) UNION (t UNION {x})\"),\n      (SET_TAC [])) in\nGEN_REWRITE_TAC LAND_CONV [lemma2]"),4,3,21,23,47,46,45,44,43,42,49,54,74,87,196;
                          (!c. c IN sub0 ==> clause c) /\
                          (!c. c IN {cl} ==> clause c) [198]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN_INSERT; NOT_IN_EMPTY]),4,3,21,23,47,46,45,44,43,42,49,54,74,87;
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) UNION
                          allntresolvents_sem M {cl}
                          (set_of_list used UNION sub0 UNION {cl}) SUBSUMES
                          allntresolvents_sem M (sub0 UNION {cl})
                          (set_of_list used UNION sub0 UNION {cl}) [199]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALLNTRESOLVENTS_SEM_STEP),4,3,21,23,47,46,45,44,43,42,49,54,74,87,198;
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) UNION
                          allntresolvents_sem M {cl}
                          (set_of_list used UNION sub0 UNION {cl}) SUBSUMES
                          allntresolvents_sem M (cl INSERT sub0)
                          (set_of_list used UNION cl INSERT sub0) [200]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 = prove ((parse_term \"x INSERT s = s UNION {x}\"), (SET_TAC [])) in\nGEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [lemma1]"),4,3,21,23,47,46,45,44,43,42,49,54,74,87,199;
                          (!c.
                               c IN
                               cl INSERT sub0 UNION
                               set_of_list
                               (ITLIST (incorporate cl) new cls)
                               ==> clause c) /\
                          cl INSERT sub0 UNION
                          set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) UNION
                          allntresolvents_sem M {cl}
                          (set_of_list used UNION sub0 UNION {cl}) /\
                          allntresolvents_sem M sub0
                          (set_of_list used UNION sub0) UNION
                          allntresolvents_sem M {cl}
                          (set_of_list used UNION sub0 UNION {cl}) SUBSUMES
                          allntresolvents_sem M (cl INSERT sub0)
                          (set_of_list used UNION cl INSERT sub0) [201]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,21,23,47,46,45,44,43,42,49,54,74,87,89,197,200;
                          ?t.
                              (!c.
                                   c IN
                                   cl INSERT sub0 UNION
                                   set_of_list
                                   (ITLIST (incorporate cl) new cls)
                                   ==> clause c) /\
                              cl INSERT sub0 UNION
                              set_of_list
                              (ITLIST (incorporate cl) new cls) SUBSUMES
                              t /\
                              t SUBSUMES
                              allntresolvents_sem M (cl INSERT sub0)
                              (set_of_list used UNION cl INSERT sub0) [202]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "allntresolvents_sem M sub0 (set_of_list(used) UNION sub0) UNION\n    allntresolvents_sem M {cl} (set_of_list(used) UNION sub0 UNION {cl})")),4,3,21,23,47,46,45,44,43,42,49,54,74,87,201;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_TRANS),4,3,21,23,47,46,45,44,43,42,49,54,74,87,202;
                        (!c.
                             c IN
                             set_of_list
                             (ITLIST (incorporate cl) new cls)
                             ==> clause c) /\
                        ((!c.
                              c IN
                              set_of_list
                              (ITLIST (incorporate cl) new cls)
                              ==> clause c)
                         ==> cl INSERT sub0 UNION
                             set_of_list
                             (ITLIST (incorporate cl) new cls) SUBSUMES
                             allntresolvents_sem M (cl INSERT sub0)
                             (set_of_list used UNION cl INSERT sub0)) [203]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,23,47,46,45,44,43,42,49,54,74,85,86;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),4,3,21,23,47,46,45,44,43,42,49,54,74,203;
                      (!c.
                           c IN
                           set_of_list
                           (ITLIST (incorporate cl) new cls)
                           ==> clause c) /\
                      cl INSERT sub0 UNION
                      set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                      allntresolvents_sem M (cl INSERT sub0)
                      (set_of_list used UNION cl INSERT sub0) [204]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!c. MEM c new ==> clause c") ASSUME_TAC),4,3,21,23,47,46,45,44,43,42,49,54,72,73;
                      (!c. c IN cl INSERT sub0 ==> clause c) /\
                      (!c.
                           c IN
                           set_of_list
                           (ITLIST (incorporate cl) new cls)
                           ==> clause c) /\
                      cl INSERT sub0 UNION
                      set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                      allntresolvents_sem M (cl INSERT sub0)
                      (set_of_list used UNION cl INSERT sub0) [205]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,23,47,46,45,44,43,42,49,54,63,204;
                      (!c.
                           c IN
                           set_of_list
                           (ITLIST (incorporate cl) new cls)
                           ==> clause c) /\
                      (!c. c IN cl INSERT sub0 ==> clause c) /\
                      cl INSERT sub0 UNION
                      set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                      allntresolvents_sem M (cl INSERT sub0)
                      (set_of_list used UNION cl INSERT sub0) [206]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "b /\\ a /\\ c ==> a /\\ b /\\ c"))),4,3,21,23,47,46,45,44,43,42,49,54,205;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,23,47,46,45,44,43,42,49,54,55,206;
                    (!c.
                         c IN set_of_list (insert cl used0)
                         ==> clause c) /\
                    (!c.
                         c IN
                         set_of_list (ITLIST (incorporate cl) new cls)
                         ==> clause c) /\
                    (!c. c IN cl INSERT sub0 ==> clause c) /\
                    cl INSERT sub0 UNION
                    set_of_list (ITLIST (incorporate cl) new cls) SUBSUMES
                    allntresolvents_sem M (cl INSERT sub0)
                    (set_of_list used UNION cl INSERT sub0) [207]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "clause cl") ASSUME_TAC),4,3,21,23,47,46,45,44,43,42,49,52,53;
                    (!c.
                         c IN
                         set_of_list
                         (FST
                         (insert cl used0,
                          ITLIST (incorporate cl) new cls))
                         ==> clause c) /\
                    (!c.
                         c IN
                         set_of_list
                         (SND
                         (insert cl used0,
                          ITLIST (incorporate cl) new cls))
                         ==> clause c) /\
                    (!c. c IN cl INSERT sub0 ==> clause c) /\
                    cl INSERT sub0 UNION
                    set_of_list
                    (SND
                    (insert cl used0,ITLIST (incorporate cl) new cls)) SUBSUMES
                    allntresolvents_sem M (cl INSERT sub0)
                    (set_of_list used UNION cl INSERT sub0) [208]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FST; SND]),4,3,21,23,47,46,45,44,43,42,49,207;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,3,21,23,47,46,45,44,43,42,49,208;
                  (!c.
                       c IN
                       set_of_list
                       (FST
                       (let new = resolvents_sem M cl (CONS cl used0) in
                        insert cl used0,ITLIST (incorporate cl) new cls))
                       ==> clause c) /\
                  (!c.
                       c IN
                       set_of_list
                       (SND
                       (let new = resolvents_sem M cl (CONS cl used0) in
                        insert cl used0,ITLIST (incorporate cl) new cls))
                       ==> clause c) /\
                  (!c. c IN cl INSERT sub0 ==> clause c) /\
                  cl INSERT sub0 UNION
                  set_of_list
                  (SND
                  (let new = resolvents_sem M cl (CONS cl used0) in
                   insert cl used0,ITLIST (incorporate cl) new cls)) SUBSUMES
                  allntresolvents_sem M (cl INSERT sub0)
                  (set_of_list used UNION cl INSERT sub0) [209]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (LET_TAC),4,3,21,23,47,46,45,44,43,42,48;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL; HD; TL]),4,3,21,23,47,46,45,44,43,42,209;
                (?h t. unused0 = CONS h t)
                ==> (!c.
                         c IN
                         set_of_list
                         (FST
                         (if unused0 = []
                          then used0,unused0
                          else let new =
                                   resolvents_sem M (HD unused0)
                                   (CONS (HD unused0) used0) in
                               insert (HD unused0) used0,
                               ITLIST (incorporate (HD unused0)) new
                               (TL unused0)))
                         ==> clause c) /\
                    (!c.
                         c IN
                         set_of_list
                         (SND
                         (if unused0 = []
                          then used0,unused0
                          else let new =
                                   resolvents_sem M (HD unused0)
                                   (CONS (HD unused0) used0) in
                               insert (HD unused0) used0,
                               ITLIST (incorporate (HD unused0)) new
                               (TL unused0)))
                         ==> clause c) /\
                    (!c.
                         c IN
                         (if unused0 = []
                          then sub0
                          else HD unused0 INSERT sub0)
                         ==> clause c) /\
                    (if unused0 = []
                     then sub0
                     else HD unused0 INSERT sub0) UNION
                    set_of_list
                    (SND
                    (if unused0 = []
                     then used0,unused0
                     else let new =
                              resolvents_sem M (HD unused0)
                              (CONS (HD unused0) used0) in
                          insert (HD unused0) used0,
                          ITLIST (incorporate (HD unused0)) new
                          (TL unused0))) SUBSUMES
                    allntresolvents_sem M
                    (if unused0 = []
                     then sub0
                     else HD unused0 INSERT sub0)
                    (set_of_list used UNION
                     (if unused0 = []
                      then sub0
                      else HD unused0 INSERT sub0)) [210]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "cl:form->bool")
     (X_CHOOSE_THEN (parse_term "cls:(form->bool)list") SUBST_ALL_TAC))),4,3,21,23,25,27,32,31,30,29,41;
                (!c.
                     c IN
                     set_of_list
                     (FST
                     (if unused0 = []
                      then used0,unused0
                      else let new =
                               resolvents_sem M (HD unused0)
                               (CONS (HD unused0) used0) in
                           insert (HD unused0) used0,
                           ITLIST (incorporate (HD unused0)) new
                           (TL unused0)))
                     ==> clause c) /\
                (!c.
                     c IN
                     set_of_list
                     (SND
                     (if unused0 = []
                      then used0,unused0
                      else let new =
                               resolvents_sem M (HD unused0)
                               (CONS (HD unused0) used0) in
                           insert (HD unused0) used0,
                           ITLIST (incorporate (HD unused0)) new
                           (TL unused0)))
                     ==> clause c) /\
                (!c.
                     c IN
                     (if unused0 = []
                      then sub0
                      else HD unused0 INSERT sub0)
                     ==> clause c) /\
                (if unused0 = [] then sub0 else HD unused0 INSERT sub0) UNION
                set_of_list
                (SND
                (if unused0 = []
                 then used0,unused0
                 else let new =
                          resolvents_sem M (HD unused0)
                          (CONS (HD unused0) used0) in
                      insert (HD unused0) used0,
                      ITLIST (incorporate (HD unused0)) new
                      (TL unused0))) SUBSUMES
                allntresolvents_sem M
                (if unused0 = [] then sub0 else HD unused0 INSERT sub0)
                (set_of_list used UNION
                 (if unused0 = [] then sub0 else HD unused0 INSERT sub0)) [211]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC
  (ISPEC (parse_term "unused0:(form->bool)list") list_CASES)),4,3,21,23,25,27,32,31,30,29,33,210;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [step_sem]),4,3,21,23,25,27,32,31,30,29,211;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,21,23,25,27,28;
            (!c. c IN set_of_list used0 ==> clause c) /\
            (!c. c IN set_of_list unused0 ==> clause c) /\
            (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
            Sub_SEM M (used,unused) n UNION set_of_list unused0 SUBSUMES
            allntresolvents_sem M (Sub_SEM M (used,unused) n)
            (set_of_list used UNION Sub_SEM M (used,unused) n)
            ==> (!c.
                     c IN
                     set_of_list (FST (step_sem M (used0,unused0)))
                     ==> clause c) /\
                (!c.
                     c IN
                     set_of_list (SND (step_sem M (used0,unused0)))
                     ==> clause c) /\
                (!c.
                     c IN
                     (if unused0 = []
                      then Sub_SEM M (used,unused) n
                      else HD unused0 INSERT Sub_SEM M (used,unused) n)
                     ==> clause c) /\
                (if unused0 = []
                 then Sub_SEM M (used,unused) n
                 else HD unused0 INSERT Sub_SEM M (used,unused) n) UNION
                set_of_list (SND (step_sem M (used0,unused0))) SUBSUMES
                allntresolvents_sem M
                (if unused0 = []
                 then Sub_SEM M (used,unused) n
                 else HD unused0 INSERT Sub_SEM M (used,unused) n)
                (set_of_list used UNION
                 (if unused0 = []
                  then Sub_SEM M (used,unused) n
                  else HD unused0 INSERT Sub_SEM M (used,unused) n)) [212]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "sub0 = Sub_SEM M (used,unused) n")),4,3,21,23,25,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FST; SND]),4,3,21,23,25,212;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "unused0 = SND(ppp:(form->bool)list#(form->bool)list)")),4,3,21,23,24;
        (!c. c IN set_of_list (FST (FST ppp,SND ppp)) ==> clause c) /\
        (!c. c IN set_of_list (SND (FST ppp,SND ppp)) ==> clause c) /\
        (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
        Sub_SEM M (used,unused) n UNION
        set_of_list (SND (FST ppp,SND ppp)) SUBSUMES
        allntresolvents_sem M (Sub_SEM M (used,unused) n)
        (set_of_list used UNION Sub_SEM M (used,unused) n)
        ==> (!c.
                 c IN set_of_list (FST (step_sem M (FST ppp,SND ppp)))
                 ==> clause c) /\
            (!c.
                 c IN set_of_list (SND (step_sem M (FST ppp,SND ppp)))
                 ==> clause c) /\
            (!c.
                 c IN
                 (if SND (FST ppp,SND ppp) = []
                  then Sub_SEM M (used,unused) n
                  else HD (SND (FST ppp,SND ppp)) INSERT
                       Sub_SEM M (used,unused) n)
                 ==> clause c) /\
            (if SND (FST ppp,SND ppp) = []
             then Sub_SEM M (used,unused) n
             else HD (SND (FST ppp,SND ppp)) INSERT
                  Sub_SEM M (used,unused) n) UNION
            set_of_list (SND (step_sem M (FST ppp,SND ppp))) SUBSUMES
            allntresolvents_sem M
            (if SND (FST ppp,SND ppp) = []
             then Sub_SEM M (used,unused) n
             else HD (SND (FST ppp,SND ppp)) INSERT
                  Sub_SEM M (used,unused) n)
            (set_of_list used UNION
             (if SND (FST ppp,SND ppp) = []
              then Sub_SEM M (used,unused) n
              else HD (SND (FST ppp,SND ppp)) INSERT
                   Sub_SEM M (used,unused) n)) [213]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC (parse_term "used0 = FST(ppp:(form->bool)list#(form->bool)list)")),4,3,21,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC
  (SYM (ISPEC (parse_term "ppp:(form->bool)list#(form->bool)list") PAIR))),4,3,21,213;
      (!c.
           c IN set_of_list (FST (given_sem M n (used,unused)))
           ==> clause c) /\
      (!c.
           c IN set_of_list (SND (given_sem M n (used,unused)))
           ==> clause c) /\
      (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
      Sub_SEM M (used,unused) n UNION
      set_of_list (SND (given_sem M n (used,unused))) SUBSUMES
      allntresolvents_sem M (Sub_SEM M (used,unused) n)
      (set_of_list used UNION Sub_SEM M (used,unused) n)
      ==> (!c.
               c IN
               set_of_list
               (FST (step_sem M (given_sem M n (used,unused))))
               ==> clause c) /\
          (!c.
               c IN
               set_of_list
               (SND (step_sem M (given_sem M n (used,unused))))
               ==> clause c) /\
          (!c.
               c IN
               (if SND (given_sem M n (used,unused)) = []
                then Sub_SEM M (used,unused) n
                else HD (SND (given_sem M n (used,unused))) INSERT
                     Sub_SEM M (used,unused) n)
               ==> clause c) /\
          (if SND (given_sem M n (used,unused)) = []
           then Sub_SEM M (used,unused) n
           else HD (SND (given_sem M n (used,unused))) INSERT
                Sub_SEM M (used,unused) n) UNION
          set_of_list (SND (step_sem M (given_sem M n (used,unused)))) SUBSUMES
          allntresolvents_sem M
          (if SND (given_sem M n (used,unused)) = []
           then Sub_SEM M (used,unused) n
           else HD (SND (given_sem M n (used,unused))) INSERT
                Sub_SEM M (used,unused) n)
          (set_of_list used UNION
           (if SND (given_sem M n (used,unused)) = []
            then Sub_SEM M (used,unused) n
            else HD (SND (given_sem M n (used,unused))) INSERT
                 Sub_SEM M (used,unused) n)) [214]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "ppp = given_sem M n (used,unused)")),4,3,20;
      (!c. c IN Used_SEM M (used,unused) n ==> clause c) /\
      (!c. c IN Unused_SEM M (used,unused) n ==> clause c) /\
      (!c. c IN Sub_SEM M (used,unused) n ==> clause c) /\
      Sub_SEM M (used,unused) n UNION Unused_SEM M (used,unused) n SUBSUMES
      allntresolvents_sem M (Sub_SEM M (used,unused) n)
      (set_of_list used UNION Sub_SEM M (used,unused) n)
      ==> (!c. c IN Used_SEM M (used,unused) (SUC n) ==> clause c) /\
          (!c. c IN Unused_SEM M (used,unused) (SUC n) ==> clause c) /\
          (!c. c IN Sub_SEM M (used,unused) (SUC n) ==> clause c) /\
          Sub_SEM M (used,unused) (SUC n) UNION
          Unused_SEM M (used,unused) (SUC n) SUBSUMES
          allntresolvents_sem M (Sub_SEM M (used,unused) (SUC n))
          (set_of_list used UNION Sub_SEM M (used,unused) (SUC n)) [215]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Sub_SEM; Unused_SEM; Used_SEM; given_sem]),4,3,214;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_conj)) concl)),4,3,19,215;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,17,18;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More useful lemmas.                                                       *)
(* ------------------------------------------------------------------------- *)

let SUB_MONO_SUBSET = Miz3_inline.prove
 (`!init m n. m <= n ==> (Sub_SEM M init m) SUBSET (Sub_SEM M init n)`,
  ("@binding:Logic/givensem.ml:411:4:SUB_MONO_SUBSET:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!init m n. m <= n ==> Sub_SEM M init m SUBSET Sub_SEM M init n [1]
proof
  !m n init. m <= n ==> Sub_SEM M init m SUBSET Sub_SEM M init n [2]
  proof
    let m n be num;
    let init be (form->bool)list#(form->bool)list;
    !d. n = m + d ==> Sub_SEM M init m SUBSET Sub_SEM M init (m + d) [3]
    proof
      let d be num;
      Sub_SEM M init m SUBSET Sub_SEM M init (m + 0) [4]
        by REWRITE_TAC [ADD_CLAUSES; SUBSET_REFL];
      !d.
          Sub_SEM M init m SUBSET Sub_SEM M init (m + d)
          ==> Sub_SEM M init m SUBSET Sub_SEM M init (m + SUC d) [5]
      proof
        let d be num;
        assume Sub_SEM M init m SUBSET Sub_SEM M init (m + d) [6];
        SND (given_sem M (m + d) init) = []
        ==> Sub_SEM M init m SUBSET Sub_SEM M init (m + d) [7]
        proof
          assume (SND (given_sem M (m + d) init) = []) [8];
        qed by ACCEPT_TAC,6;
        ~(SND (given_sem M (m + d) init) = [])
        ==> Sub_SEM M init m SUBSET
            HD (SND (given_sem M (m + d) init)) INSERT
            Sub_SEM M init (m + d) [9]
        proof
          assume ~(SND (given_sem M (m + d) init) = []) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [SUBSET_TRANS; SUBSET; IN_INSERT]),6,10;
        Sub_SEM M init m SUBSET
        (if SND (given_sem M (m + d) init) = []
         then Sub_SEM M init (m + d)
         else HD (SND (given_sem M (m + d) init)) INSERT
              Sub_SEM M init (m + d)) [11]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,9;
        Sub_SEM M init m SUBSET Sub_SEM M init (SUC (m + d)) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Sub_SEM]),6,11;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; SUBSET_REFL]),6,12;
      !d. Sub_SEM M init m SUBSET Sub_SEM M init (m + d) [13]
        by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
      Sub_SEM M init m SUBSET Sub_SEM M init (m + d) [14]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),13;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),14;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let SUB_MONO = Miz3_inline.prove
 (`!init m n. m <= n ==> (Sub_SEM M init n) SUBSUMES (Sub_SEM M init m)`,
  ("@binding:Logic/givensem.ml:420:4:SUB_MONO:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall init m n. m <= n ==> Sub_SEM M init n SUBSUMES Sub_SEM M init m by MESON_TAC [SUBSUMES_SUBSET_REFL; SUB_MONO_SUBSET];
|miz}));;

let LENGTH_REPLACE = Miz3_inline.prove
 (`!cl current. LENGTH current <= LENGTH(replace cl current)`,
  ("@binding:Logic/givensem.ml:424:4:LENGTH_REPLACE:0", {miz|!cl current. LENGTH current <= LENGTH (replace cl current) [1]
proof
  let cl be form->bool;
  (LENGTH ([] :(form->bool)list) <= LENGTH [cl]) [2]
    by REWRITE_TAC [LENGTH; LE_0];
  LENGTH ([] :(form->bool)list) <=
  LENGTH (replace cl ([] :(form->bool)list)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [replace]),2;
  !h t.
      LENGTH t <= LENGTH (replace cl t)
      ==> LENGTH (CONS h t) <= LENGTH (replace cl (CONS h t)) [4]
  proof
    let h be form->bool;
    let t be (form->bool)list;
    assume LENGTH t <= LENGTH (replace cl t) [5];
    cl subsumes h ==> SUC (LENGTH t) <= LENGTH (CONS cl t) [6]
    proof
      assume cl subsumes h [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH; LE_SUC; LE_REFL]),5,7;
    ~(cl subsumes h) ==> SUC (LENGTH t) <= LENGTH (CONS h (replace cl t)) [8]
    proof
      assume ~(cl subsumes h) [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LENGTH; LE_SUC; LE_REFL]),5,9;
    SUC (LENGTH t) <=
    LENGTH (if cl subsumes h then CONS cl t else CONS h (replace cl t)) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,6,8;
    LENGTH (CONS h t) <=
    LENGTH (if cl subsumes h then CONS cl t else CONS h (replace cl t)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LENGTH; LE_0]),5,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [replace]),5,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let LENGTH_INCORPORATE = Miz3_inline.prove
 (`!gcl cl current. LENGTH current <= LENGTH(incorporate gcl cl current)`,
  ("@binding:Logic/givensem.ml:430:4:LENGTH_INCORPORATE:0", {miz|!gcl cl current. LENGTH current <= LENGTH (incorporate gcl cl current) [1]
proof
  let gcl cl be form->bool;
  let current be (form->bool)list;
  tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current)
  ==> LENGTH current <= LENGTH current [2]
  proof
    assume tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_REFL; LENGTH_REPLACE]),3;
  ~(tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current))
  ==> LENGTH current <= LENGTH (replace cl current) [4]
  proof
    assume ~(tautologous cl \/
             EX (\c. c subsumes cl) (CONS gcl current)) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_REFL; LENGTH_REPLACE]),5;
  LENGTH current <=
  LENGTH
  (if tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current)
   then current
   else replace cl current) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [incorporate]),6;
|miz}));;

let LENGTH_UNUSED_CHANGE = Miz3_inline.prove
 (`!init m n.
        LENGTH(SND(given_sem M m init))
        <= LENGTH (SND(given_sem M (m + n) init)) + n`,
  ("@binding:Logic/givensem.ml:435:4:LENGTH_UNUSED_CHANGE:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!init m n.
    LENGTH (SND (given_sem M m init)) <=
    LENGTH (SND (given_sem M (m + n) init)) + n [1]
proof
  !used unused m n.
      LENGTH (SND (given_sem M m (used,unused))) <=
      LENGTH (SND (given_sem M (m + n) (used,unused))) + n [2]
  proof
    let used unused be (form->bool)list;
    !m n.
    LENGTH (SND (given_sem M m (used,unused))) <=
    LENGTH (SND (given_sem M (m + n) (used,unused))) + n [3]
    proof
      let m be num;
      LENGTH (SND (given_sem M m (used,unused))) <=
      LENGTH (SND (given_sem M (m + 0) (used,unused))) + 0 [4]
        by REWRITE_TAC [ADD_CLAUSES; LE_REFL];
      !n.
          LENGTH (SND (given_sem M m (used,unused))) <=
          LENGTH (SND (given_sem M (m + n) (used,unused))) + n
          ==> LENGTH (SND (given_sem M m (used,unused))) <=
              LENGTH (SND (given_sem M (m + SUC n) (used,unused))) +
              SUC n [5]
      proof
        let n be num;
        assume LENGTH (SND (given_sem M m (used,unused))) <=
               LENGTH (SND (given_sem M (m + n) (used,unused))) + n [6];
        SND (given_sem M (m + n) (used,unused)) = []
        ==> LENGTH (SND (given_sem M m (used,unused))) <=
            SUC
            (LENGTH
             (SND
             (FST (given_sem M (m + n) (used,unused)),
              SND (given_sem M (m + n) (used,unused)))) +
             n) [7]
        proof
          assume (SND (given_sem M (m + n) (used,unused)) = []) [8];
          LENGTH (SND (given_sem M m (used,unused))) <=
          SUC (LENGTH (SND (given_sem M (m + n) (used,unused))) + n) [9]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "m <= n ==> m <= SUC n")]),6,8;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SND]),6,8,9;
        ~(SND (given_sem M (m + n) (used,unused)) = [])
        ==> LENGTH (SND (given_sem M m (used,unused))) <=
            SUC
            (LENGTH
             (SND
             (insert (HD (SND (given_sem M (m + n) (used,unused))))
              (FST (given_sem M (m + n) (used,unused))),
              ITLIST
              (incorporate
              (HD (SND (given_sem M (m + n) (used,unused)))))
              (resolvents_sem M
               (HD (SND (given_sem M (m + n) (used,unused))))
              (CONS (HD (SND (given_sem M (m + n) (used,unused))))
              (FST (given_sem M (m + n) (used,unused)))))
              (TL (SND (given_sem M (m + n) (used,unused)))))) +
             n) [10]
        proof
          assume ~(SND (given_sem M (m + n) (used,unused)) = []) [11];
          ~(([] :(form->bool)list) = ([] :(form->bool)list))
          ==> LENGTH ([] :(form->bool)list) + n <=
              SUC
              (LENGTH
               (ITLIST (incorporate (HD ([] :(form->bool)list)))
                (resolvents_sem M (HD ([] :(form->bool)list))
                (CONS (HD ([] :(form->bool)list))
                (FST (given_sem M (m + n) (used,unused)))))
               (TL ([] :(form->bool)list))) +
               n) [12]
            by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NOT_CONS_NIL; TL; LENGTH]),6;
          !h t.
              (~(t = [])
               ==> LENGTH t + n <=
                   SUC
                   (LENGTH
                    (ITLIST (incorporate (HD t))
                     (resolvents_sem M (HD t)
                     (CONS (HD t)
                     (FST (given_sem M (m + n) (used,unused)))))
                    (TL t)) +
                    n))
              ==> ~(CONS h t = [])
              ==> LENGTH (CONS h t) + n <=
                  SUC
                  (LENGTH
                   (ITLIST (incorporate (HD (CONS h t)))
                    (resolvents_sem M (HD (CONS h t))
                    (CONS (HD (CONS h t))
                    (FST (given_sem M (m + n) (used,unused)))))
                   (TL (CONS h t))) +
                   n) [13]
          proof
            let h be form->bool;
            let t be (form->bool)list;
            assume ~(t = [])
                   ==> LENGTH t + n <=
                       SUC
                       (LENGTH
                        (ITLIST (incorporate (HD t))
                         (resolvents_sem M (HD t)
                         (CONS (HD t)
                         (FST (given_sem M (m + n) (used,unused)))))
                        (TL t)) +
                        n) [14];
            LENGTH t <= LENGTH (ITLIST (incorporate h) [] t) [15]
              by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ITLIST; LE_REFL]),6,14;
            !h' t'.
                LENGTH t <= LENGTH (ITLIST (incorporate h) t' t)
                ==> LENGTH t <=
                    LENGTH (ITLIST (incorporate h) (CONS h' t') t) [16]
            proof
              let h' be form->bool;
              let t' be (form->bool)list;
              assume LENGTH t <= LENGTH (ITLIST (incorporate h) t' t) [17];
              LENGTH t <=
              LENGTH (incorporate h h' (ITLIST (incorporate h) t' t)) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LENGTH_INCORPORATE; LE_TRANS]),6,14,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ITLIST; LE_REFL]),6,14,17,18;
            !k. LENGTH t <= LENGTH (ITLIST (incorporate h) k t) [19]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),6,14,15,16;
            !k.
                LENGTH t <=
                LENGTH (ITLIST (incorporate (HD (CONS h t))) k t) [20]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HD]),6,14,19;
            LENGTH t <=
            LENGTH
            (ITLIST (incorporate (HD (CONS h t)))
             (resolvents_sem M (HD (CONS h t))
             (CONS (HD (CONS h t))
             (FST (given_sem M (m + n) (used,unused)))))
            t) [21] by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC
  ((parse_term
      "(resolvents_sem M (HD (CONS h t))\n                (CONS (HD (CONS h t))\n                      (FST (given_sem M (m + n) (used,unused)))))"),
    (parse_term "k:(form->bool)list"))),6,14,20;
            SUC (LENGTH t) + n <=
            SUC
            (LENGTH
             (ITLIST (incorporate (HD (CONS h t)))
              (resolvents_sem M (HD (CONS h t))
              (CONS (HD (CONS h t))
              (FST (given_sem M (m + n) (used,unused)))))
             t) +
             n) [22]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x <= y ==> SUC x + n <= SUC(y + n)"))),6,14,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL; TL; LENGTH]),6,14,22;
          !l.
              ~(l = [])
              ==> LENGTH l + n <=
                  SUC
                  (LENGTH
                   (ITLIST (incorporate (HD l))
                    (resolvents_sem M (HD l)
                    (CONS (HD l)
                    (FST (given_sem M (m + n) (used,unused)))))
                   (TL l)) +
                   n) [23]
            by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),6,12,13;
          ~(SND (given_sem M (m + n) (used,unused)) = [])
          ==> LENGTH (SND (given_sem M (m + n) (used,unused))) + n <=
              SUC
              (LENGTH
               (ITLIST
                (incorporate
                (HD (SND (given_sem M (m + n) (used,unused)))))
                (resolvents_sem M
                 (HD (SND (given_sem M (m + n) (used,unused))))
                (CONS (HD (SND (given_sem M (m + n) (used,unused))))
                (FST (given_sem M (m + n) (used,unused)))))
               (TL (SND (given_sem M (m + n) (used,unused))))) +
               n) [24] by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC
  ((parse_term "SND (given_sem M (m + n) (used,unused))"),
    (parse_term "l:(form->bool)list"))),6,23;
          LENGTH (SND (given_sem M (m + n) (used,unused))) + n <=
          SUC
          (LENGTH
           (ITLIST
            (incorporate
            (HD (SND (given_sem M (m + n) (used,unused)))))
            (resolvents_sem M
             (HD (SND (given_sem M (m + n) (used,unused))))
            (CONS (HD (SND (given_sem M (m + n) (used,unused))))
            (FST (given_sem M (m + n) (used,unused)))))
           (TL (SND (given_sem M (m + n) (used,unused))))) +
           n) [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(SND (given_sem M (m + n) (used,unused)) = [])")),6,11,24;
          LENGTH (SND (given_sem M m (used,unused))) <=
          LENGTH (SND (given_sem M (m + n) (used,unused))) + n /\
          LENGTH (SND (given_sem M (m + n) (used,unused))) + n <=
          SUC
          (LENGTH
           (ITLIST
            (incorporate
            (HD (SND (given_sem M (m + n) (used,unused)))))
            (resolvents_sem M
             (HD (SND (given_sem M (m + n) (used,unused))))
            (CONS (HD (SND (given_sem M (m + n) (used,unused))))
            (FST (given_sem M (m + n) (used,unused)))))
           (TL (SND (given_sem M (m + n) (used,unused))))) +
           n) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,11,25;
          ?n'.
              LENGTH (SND (given_sem M m (used,unused))) <= n' /\
              n' <=
              SUC
              (LENGTH
               (ITLIST
                (incorporate
                (HD (SND (given_sem M (m + n) (used,unused)))))
                (resolvents_sem M
                 (HD (SND (given_sem M (m + n) (used,unused))))
                (CONS (HD (SND (given_sem M (m + n) (used,unused))))
                (FST (given_sem M (m + n) (used,unused)))))
               (TL (SND (given_sem M (m + n) (used,unused))))) +
               n) [27]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term "LENGTH (SND (given_sem M (m + n) (used,unused))) + n")),6,11,26;
          LENGTH (SND (given_sem M m (used,unused))) <=
          SUC
          (LENGTH
           (ITLIST
            (incorporate
            (HD (SND (given_sem M (m + n) (used,unused)))))
            (resolvents_sem M
             (HD (SND (given_sem M (m + n) (used,unused))))
            (CONS (HD (SND (given_sem M (m + n) (used,unused))))
            (FST (given_sem M (m + n) (used,unused)))))
           (TL (SND (given_sem M (m + n) (used,unused))))) +
           n) [28]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LE_TRANS),6,11,27;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SND]),6,11,28;
        LENGTH (SND (given_sem M m (used,unused))) <=
        SUC
        (LENGTH
         (SND
         (if SND (given_sem M (m + n) (used,unused)) = []
          then FST (given_sem M (m + n) (used,unused)),
               SND (given_sem M (m + n) (used,unused))
          else insert (HD (SND (given_sem M (m + n) (used,unused))))
               (FST (given_sem M (m + n) (used,unused))),
               ITLIST
               (incorporate
               (HD (SND (given_sem M (m + n) (used,unused)))))
               (resolvents_sem M
                (HD (SND (given_sem M (m + n) (used,unused))))
               (CONS (HD (SND (given_sem M (m + n) (used,unused))))
               (FST (given_sem M (m + n) (used,unused)))))
               (TL (SND (given_sem M (m + n) (used,unused)))))) +
         n) [29] by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,10;
        LENGTH (SND (given_sem M m (used,unused))) <=
        SUC
        (LENGTH
         (SND
         (if SND (given_sem M (m + n) (used,unused)) = []
          then FST (given_sem M (m + n) (used,unused)),
               SND (given_sem M (m + n) (used,unused))
          else let new =
                   resolvents_sem M
                   (HD (SND (given_sem M (m + n) (used,unused))))
                   (CONS (HD (SND (given_sem M (m + n) (used,unused))))
                   (FST (given_sem M (m + n) (used,unused)))) in
               insert (HD (SND (given_sem M (m + n) (used,unused))))
               (FST (given_sem M (m + n) (used,unused))),
               ITLIST
               (incorporate
               (HD (SND (given_sem M (m + n) (used,unused)))))
               new
               (TL (SND (given_sem M (m + n) (used,unused)))))) +
         n) [30]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),6,29;
        LENGTH (SND (given_sem M m (used,unused))) <=
        SUC
        (LENGTH
         (SND
         (step_sem M
         (FST (given_sem M (m + n) (used,unused)),
          SND (given_sem M (m + n) (used,unused))))) +
         n) [31]
          by MIZ3_HOL_BRANCHES [""] 1 (PURE_REWRITE_TAC [step_sem]),6,30;
        LENGTH (SND (given_sem M m (used,unused))) <=
        SUC
        (LENGTH (SND (step_sem M (given_sem M (m + n) (used,unused)))) +
         n) [32]
          by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC
  (SYM (ISPEC (parse_term "given_sem M (m + n) (used,unused)") PAIR))),6,31;
        LENGTH (SND (given_sem M m (used,unused))) <=
        SUC
        (LENGTH (SND (given_sem M (SUC (m + n)) (used,unused))) + n) [33]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [given_sem]),6,32;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; LE_REFL]),6,33;
    qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
  !p1 p2 m n.
      LENGTH (SND (given_sem M m (p1,p2))) <=
      LENGTH (SND (given_sem M (m + n) (p1,p2))) + n [34]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "used:(form->bool)list"; parse_term "unused:(form->bool)list"]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),34;
|miz}));;

let LENGTH_UNUSED_ZERO = Miz3_inline.prove
 (`!used unused m n.
        (SND (given_sem M m (used,unused)) = [])
        ==> (SND (given_sem M (m + n) (used,unused)) = [])`,
  ("@binding:Logic/givensem.ml:463:4:LENGTH_UNUSED_ZERO:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
(!used unused m n.
    SND (given_sem M m (used,unused)) = []
    ==> SND (given_sem M (m + n) (used,unused)) = []) [1]
proof
  let used be (form->bool)list;
  (!unused m n.
      SND (given_sem M m (used,unused)) = []
      ==> SND (given_sem M (m + n) (used,unused)) = []) [2]
  proof
    let unused be (form->bool)list;
    (!m n.
    SND (given_sem M m (used,unused)) = []
    ==> SND (given_sem M (m + n) (used,unused)) = []) [3]
    proof
      let m be num;
      (SND (given_sem M m (used,unused)) = []
      ==> SND (given_sem M (m + 0) (used,unused)) = []) [4]
        by SIMP_TAC [ADD_CLAUSES];
      (!n.
          (SND (given_sem M m (used,unused)) = []
           ==> SND (given_sem M (m + n) (used,unused)) = [])
          ==> SND (given_sem M m (used,unused)) = []
          ==> SND (given_sem M (m + SUC n) (used,unused)) = []) [5]
      proof
        let n be num;
        assume (SND (given_sem M m (used,unused)) = []
               ==> SND (given_sem M (m + n) (used,unused)) = []) [6];
        (SND (given_sem M m (used,unused)) = []
        ==> SND
            (if SND (given_sem M (m + n) (used,unused)) = []
             then FST (given_sem M (m + n) (used,unused)),
                  SND (given_sem M (m + n) (used,unused))
             else let new =
                      resolvents_sem M
                      (HD (SND (given_sem M (m + n) (used,unused))))
                      (CONS
                       (HD (SND (given_sem M (m + n) (used,unused))))
                      (FST (given_sem M (m + n) (used,unused)))) in
                  insert (HD (SND (given_sem M (m + n) (used,unused))))
                  (FST (given_sem M (m + n) (used,unused))),
                  ITLIST
                  (incorporate
                  (HD (SND (given_sem M (m + n) (used,unused)))))
                  new
                  (TL (SND (given_sem M (m + n) (used,unused))))) =
            []) [7] by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC []),6;
        (SND (given_sem M m (used,unused)) = []
        ==> SND
            (step_sem M
            (FST (given_sem M (m + n) (used,unused)),
             SND (given_sem M (m + n) (used,unused)))) =
            []) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (PURE_REWRITE_TAC [step_sem]),6,7;
        (SND (given_sem M m (used,unused)) = []
        ==> SND (step_sem M (given_sem M (m + n) (used,unused))) = []) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC
  (SYM (ISPEC (parse_term "given_sem M (m + n) (used,unused)") PAIR))),6,8;
        (SND (given_sem M m (used,unused)) = []
        ==> SND (given_sem M (SUC (m + n)) (used,unused)) = []) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [given_sem]),6,9;
      qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [ADD_CLAUSES]),6,10;
    qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let REPLACE_SUBSUMES_SELF = Miz3_inline.prove
 (`!cl current n.
        n < LENGTH current
        ==> (EL n (replace cl current)) subsumes (EL n current)`,
  ("@binding:Logic/givensem.ml:473:4:REPLACE_SUBSUMES_SELF:0", {miz|!cl current n.
    n < LENGTH current
    ==> EL n (replace cl current) subsumes EL n current [1]
proof
  let cl be form->bool;
  !n.
      n < LENGTH ([] :(form->bool)list)
      ==> EL n (replace cl ([] :(form->bool)list)) subsumes
          EL n ([] :(form->bool)list) [2]
    by REWRITE_TAC [replace; LENGTH; CONJUNCT1 LT];
  !h t.
      (!n. n < LENGTH t ==> EL n (replace cl t) subsumes EL n t)
      ==> (!n.
               n < LENGTH (CONS h t)
               ==> EL n (replace cl (CONS h t)) subsumes
                   EL n (CONS h t)) [3]
  proof
    let h be form->bool;
    let t be (form->bool)list;
    assume !n. n < LENGTH t ==> EL n (replace cl t) subsumes EL n t [4];
    cl subsumes h
    ==> 0 < SUC (LENGTH t)
    ==> HD (CONS cl t) subsumes HD (CONS h t) [5]
    proof
      assume cl subsumes h [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [HD; TL; EL; subsumes_REFL; LT_SUC]),4,6;
    ~(cl subsumes h)
    ==> 0 < SUC (LENGTH t)
    ==> HD (CONS h (replace cl t)) subsumes HD (CONS h t) [7]
    proof
      assume ~(cl subsumes h) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [HD; TL; EL; subsumes_REFL; LT_SUC]),4,8;
    0 < SUC (LENGTH t)
    ==> HD (if cl subsumes h then CONS cl t else CONS h (replace cl t)) subsumes
    HD (CONS h t) [9] by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,7;
    0 < SUC (LENGTH t)
    ==> EL 0 (if cl subsumes h then CONS cl t else CONS h (replace cl t)) subsumes
    EL 0 (CONS h t) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EL]),4,9;
    !n.
    (n < SUC (LENGTH t)
    ==> EL n (if cl subsumes h then CONS cl t else CONS h (replace cl t)) subsumes
    EL n (CONS h t))
    ==> SUC n < SUC (LENGTH t)
    ==> EL (SUC n)
    (if cl subsumes h then CONS cl t else CONS h (replace cl t)) subsumes
    EL (SUC n) (CONS h t) [11]
    proof
      let n be num;
      assume n < SUC (LENGTH t)
             ==> EL n
                 (if cl subsumes h
                  then CONS cl t
                  else CONS h (replace cl t)) subsumes
                 EL n (CONS h t) [12];
      cl subsumes h
      ==> SUC n < SUC (LENGTH t)
      ==> EL n (TL (CONS cl t)) subsumes EL n (TL (CONS h t)) [13]
      proof
        assume cl subsumes h [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [HD; TL; EL; subsumes_REFL; LT_SUC]),4,12,14;
      ~(cl subsumes h)
      ==> SUC n < SUC (LENGTH t)
      ==> EL n (TL (CONS h (replace cl t))) subsumes
          EL n (TL (CONS h t)) [15]
      proof
        assume ~(cl subsumes h) [16];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [HD; TL; EL; subsumes_REFL; LT_SUC]),4,12,16;
      SUC n < SUC (LENGTH t)
      ==> EL n
          (TL
          (if cl subsumes h then CONS cl t else CONS h (replace cl t))) subsumes
          EL n (TL (CONS h t)) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,12,13,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EL]),4,12,17;
    !n.
    n < SUC (LENGTH t)
    ==> EL n (if cl subsumes h then CONS cl t else CONS h (replace cl t)) subsumes
    EL n (CONS h t) [18]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,10,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [replace; LENGTH; CONJUNCT1 LT]),4,18;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let INCORPORATE_SUBSUMES_SELF = Miz3_inline.prove
 (`!gcl cl current n.
        n < LENGTH current
        ==> (EL n (incorporate gcl cl current)) subsumes (EL n current)`,
  ("@binding:Logic/givensem.ml:482:4:INCORPORATE_SUBSUMES_SELF:0", {miz|!gcl cl current n.
    n < LENGTH current
    ==> EL n (incorporate gcl cl current) subsumes EL n current [1]
proof
  !gcl cl n current.
      n < LENGTH current
      ==> EL n (incorporate gcl cl current) subsumes EL n current [2]
  proof
    let gcl cl be form->bool;
    let n be num;
    let current be (form->bool)list;
    tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current)
    ==> n < LENGTH current
    ==> EL n current subsumes EL n current [3]
    proof
      assume tautologous cl \/
             EX (\c. c subsumes cl) (CONS gcl current) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [subsumes_REFL; REPLACE_SUBSUMES_SELF]),4;
    ~(tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current))
    ==> n < LENGTH current
    ==> EL n (replace cl current) subsumes EL n current [5]
    proof
      assume ~(tautologous cl \/
               EX (\c. c subsumes cl) (CONS gcl current)) [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [subsumes_REFL; REPLACE_SUBSUMES_SELF]),6;
    n < LENGTH current
    ==> EL n
    (if tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current)
     then current
     else replace cl current) subsumes
    EL n current [7] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [incorporate]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REPLACE_CLAUSE = Miz3_inline.prove
 (`!cl current.
        (!c. MEM c current ==> clause c) /\ clause cl
        ==> !c. MEM c (replace cl current) ==> clause c`,
  ("@binding:Logic/givensem.ml:489:4:REPLACE_CLAUSE:0", {miz|!cl current.
    (!c. MEM c current ==> clause c) /\ clause cl
    ==> (!c. MEM c (replace cl current) ==> clause c) [1]
proof
  let cl be form->bool;
  (!c. MEM c [] ==> clause c) /\ clause cl
  ==> (!c. MEM c (replace cl []) ==> clause c) [2]
    by SIMP_TAC [replace; MEM];
  !h t.
      ((!c. MEM c t ==> clause c) /\ clause cl
       ==> (!c. MEM c (replace cl t) ==> clause c))
      ==> (!c. MEM c (CONS h t) ==> clause c) /\ clause cl
      ==> (!c. MEM c (replace cl (CONS h t)) ==> clause c) [3]
  proof
    let h be form->bool;
    let t be (form->bool)list;
    assume (!c. MEM c t ==> clause c) /\ clause cl
           ==> (!c. MEM c (replace cl t) ==> clause c) [4];
    clause cl
    ==> (!c. c = h \/ MEM c t ==> clause c)
    ==> (!c.
    MEM c (if cl subsumes h then CONS cl t else CONS h (replace cl t))
    ==> clause c) [5]
    proof
      assume clause cl [6];
      assume !c. c = h \/ MEM c t ==> clause c [7];
      !c.
          MEM c
          (if cl subsumes h then CONS cl t else CONS h (replace cl t))
          ==> clause c [8]
      proof
        let c be form->bool;
        cl subsumes h ==> MEM c (CONS cl t) ==> clause c [9]
        proof
          assume cl subsumes h [10];
          c = cl \/ MEM c t ==> clause c [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,7,6,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MEM]),4,7,6,10,11;
        ~(cl subsumes h) ==> MEM c (CONS h (replace cl t)) ==> clause c [12]
        proof
          assume ~(cl subsumes h) [13];
          c = h \/ MEM c (replace cl t) ==> clause c [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,7,6,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MEM]),4,7,6,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,7,6,9,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),4,7,6,8;
    (!c. c = h \/ MEM c t ==> clause c) /\ clause cl
    ==> (!c.
    MEM c (if cl subsumes h then CONS cl t else CONS h (replace cl t))
    ==> clause c) [15] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [replace; MEM]),4,15;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let INCORPORATE_CLAUSE = Miz3_inline.prove
 (`(!c. MEM c current ==> clause c) /\ clause cl
   ==> !c. MEM c (incorporate gcl cl current) ==> clause c`,
  ("@binding:Logic/givensem.ml:497:4:INCORPORATE_CLAUSE:0", {miz|parameter gcl cl be form->bool;
parameter current be (form->bool)list;
(!c. MEM c current ==> clause c) /\ clause cl
==> (!c. MEM c (incorporate gcl cl current) ==> clause c) [1]
proof
  clause cl
  ==> (!c. MEM c current ==> clause c)
  ==> (!c. MEM c (incorporate gcl cl current) ==> clause c) [2]
  proof
    assume clause cl [3];
    assume !c. MEM c current ==> clause c [4];
    !c. MEM c (incorporate gcl cl current) ==> clause c [5]
    proof
      let c be form->bool;
      tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current)
      ==> MEM c current
      ==> clause c [6]
      proof
        assume tautologous cl \/
               EX (\c. c subsumes cl) (CONS gcl current) [7];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,7;
      ~(tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current))
      ==> MEM c (replace cl current)
      ==> clause c [8]
      proof
        assume ~(tautologous cl \/
                 EX (\c. c subsumes cl) (CONS gcl current)) [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REPLACE_CLAUSE]),4,3,9;
      MEM c
      (if tautologous cl \/ EX (\c. c subsumes cl) (CONS gcl current)
       then current
       else replace cl current)
      ==> clause c [10]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [incorporate]),4,3,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let INCORPORATE_CLAUSE_EL = Miz3_inline.prove
 (`(!c. MEM c current ==> clause c) /\ clause cl /\ p < LENGTH current
   ==> clause (EL p (incorporate gcl cl current))`,
  ("@binding:Logic/givensem.ml:504:4:INCORPORATE_CLAUSE_EL:0", {miz|parameter p be num;
parameter gcl cl be form->bool;
parameter current be (form->bool)list;
(forall c. MEM c current ==> clause c) /\
clause cl /\
p < LENGTH current
==> clause (EL p (incorporate gcl cl current)) by MESON_TAC [MEM_EL; INCORPORATE_CLAUSE; LENGTH_INCORPORATE; LTE_TRANS];
|miz}));;

let UNUSED_SUBSUMES_SELF = Miz3_inline.prove
 (`!used unused.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c)
        ==> !k m n. n + k < LENGTH(SND(given_sem M m (used,unused)))
                    ==> (EL n (SND(given_sem M (m + k) (used,unused))))
                    subsumes (EL (n + k) (SND(given_sem M m (used,unused))))`,
  ("@binding:Logic/givensem.ml:510:4:UNUSED_SUBSUMES_SELF:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!used unused.
    (!c. MEM c used ==> clause c) /\ (!c. MEM c unused ==> clause c)
    ==> (!k m n.
             n + k < LENGTH (SND (given_sem M m (used,unused)))
             ==> EL n (SND (given_sem M (m + k) (used,unused))) subsumes
                 EL (n + k) (SND (given_sem M m (used,unused)))) [1]
proof
  let used unused be (form->bool)list;
  (!c. MEM c unused ==> clause c)
  ==> (!c. MEM c used ==> clause c)
  ==> (!k m n.
           n + k < LENGTH (SND (given_sem M m (used,unused)))
           ==> EL n (SND (given_sem M (m + k) (used,unused))) subsumes
               EL (n + k) (SND (given_sem M m (used,unused)))) [2]
  proof
    assume !c. MEM c unused ==> clause c [3];
    assume !c. MEM c used ==> clause c [4];
    !m n.
    n + 0 < LENGTH (SND (given_sem M m (used,unused)))
    ==> EL n (SND (given_sem M (m + 0) (used,unused))) subsumes
    EL (n + 0) (SND (given_sem M m (used,unused))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ADD_CLAUSES; subsumes_REFL]),4,3;
    !k.
    (!m n.
    n + k < LENGTH (SND (given_sem M m (used,unused)))
    ==> EL n (SND (given_sem M (m + k) (used,unused))) subsumes
       EL (n + k) (SND (given_sem M m (used,unused))))
    ==> (!m n.
       n + SUC k < LENGTH (SND (given_sem M m (used,unused)))
       ==> EL n (SND (given_sem M (m + SUC k) (used,unused))) subsumes
           EL (n + SUC k) (SND (given_sem M m (used,unused)))) [6]
    proof
      let k be num;
      assume !m n.
                 n + k < LENGTH (SND (given_sem M m (used,unused)))
                 ==> EL n (SND (given_sem M (m + k) (used,unused))) subsumes
                     EL (n + k) (SND (given_sem M m (used,unused))) [7];
      !n m.
          SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))
          ==> EL n (SND (given_sem M (SUC (m + k)) (used,unused))) subsumes
              EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [8]
      proof
        let n m be num;
        assume SUC (n + k) < LENGTH (SND (given_sem M m (used,unused))) [9];
        LENGTH (SND (given_sem M m (used,unused))) <=
        LENGTH (SND (given_sem M (m + 1) (used,unused))) + 1
        ==> n + k < LENGTH (SND (given_sem M (m + 1) (used,unused))) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "SUC x < lm ==> lm <= lm1 + 1 ==> x < lm1"))),4,3,9,9;
        LENGTH (SND (given_sem M m (used,unused))) <=
        LENGTH (SND (given_sem M (m + 1) (used,unused))) + 1
        ==> n + k < LENGTH (SND (given_sem M (SUC m) (used,unused))) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD1]),4,3,9,10;
        n + k < LENGTH (SND (given_sem M (SUC m) (used,unused))) [12] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(used:(form->bool)list,unused:(form->bool)list)";
     parse_term "m:num";
     parse_term "1"] LENGTH_UNUSED_CHANGE)),4,3,9,11;
        SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))
        ==> LENGTH (SND (given_sem M m (used,unused))) <=
            SUC
            (LENGTH (SND (given_sem M (SUC (m + k)) (used,unused))) +
             k)
        ==> n < LENGTH (SND (given_sem M (SUC (m + k)) (used,unused))) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,3;
        SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))
        ==> LENGTH (SND (given_sem M m (used,unused))) <=
            LENGTH (SND (given_sem M (m + SUC k) (used,unused))) +
            SUC k
        ==> n < LENGTH (SND (given_sem M (SUC (m + k)) (used,unused))) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,3,13;
        LENGTH (SND (given_sem M m (used,unused))) <=
        LENGTH (SND (given_sem M (m + SUC k) (used,unused))) + SUC k
        ==> n < LENGTH (SND (given_sem M (SUC (m + k)) (used,unused))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))")),4,3,9,14;
        n < LENGTH (SND (given_sem M (SUC (m + k)) (used,unused))) [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(used:(form->bool)list,unused:(form->bool)list)";
     parse_term "m:num";
     parse_term "SUC k"] LENGTH_UNUSED_CHANGE)),4,3,9,15;
        MEM (EL n (SND (given_sem M (SUC (m + k)) (used,unused))))
        (SND (given_sem M (SUC (m + k)) (used,unused))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MEM_EL),4,3,9,16;
        EL n (SND (given_sem M (SUC (m + k)) (used,unused))) IN
        Unused_SEM M (used,unused) (SUC (m + k)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Unused_SEM; IN_SET_OF_LIST]),4,3,9,17;
        clause (EL n (SND (given_sem M (SUC (m + k)) (used,unused)))) [19] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "(EL n (SND (given_sem M (SUC (m + k)) (used,unused)))) IN\n                  Unused_SEM M(used,unused) (SUC(m + k))")
  (fun th -> ASM_MESON_TAC [th; GIVEN_INVARIANT])),4,3,9,18;
        !new.
            resolvents_sem M (HD (SND (given_sem M m (used,unused))))
            (CONS (HD (SND (given_sem M m (used,unused))))
            (FST (given_sem M m (used,unused)))) =
            new
            ==> EL (n + k)
                (SND
                (if SND (given_sem M m (used,unused)) = []
                 then FST (given_sem M m (used,unused)),
                      SND (given_sem M m (used,unused))
                 else insert (HD (SND (given_sem M m (used,unused))))
                      (FST (given_sem M m (used,unused))),
                      ITLIST
                      (incorporate
                      (HD (SND (given_sem M m (used,unused)))))
                      new
                      (TL (SND (given_sem M m (used,unused)))))) subsumes
                EL (SUC (n + k))
                (SND
                (FST (given_sem M m (used,unused)),
                 SND (given_sem M m (used,unused)))) [20]
        proof
          let new be (form->bool)list;
          assume resolvents_sem M
                 (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))) =
                 new [21];
          SND (given_sem M m (used,unused)) = []
          ==> EL (n + k)
              (SND
              (FST (given_sem M m (used,unused)),
               SND (given_sem M m (used,unused)))) subsumes
              EL (SUC (n + k))
              (SND
              (FST (given_sem M m (used,unused)),
               SND (given_sem M m (used,unused)))) [22]
          proof
            assume (SND (given_sem M m (used,unused)) = []) [23];
            SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))
            ==> EL (n + k) (SND (given_sem M m (used,unused))) subsumes
                EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH; LT]),4,3,21,23;
            EL (n + k) (SND (given_sem M m (used,unused))) subsumes
            EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))")),4,3,9,21,23,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SND]),4,3,9,21,23,25;
          ~(SND (given_sem M m (used,unused)) = [])
          ==> EL (n + k)
              (SND
              (insert (HD (SND (given_sem M m (used,unused))))
               (FST (given_sem M m (used,unused))),
               ITLIST
               (incorporate (HD (SND (given_sem M m (used,unused)))))
               new
               (TL (SND (given_sem M m (used,unused)))))) subsumes
              EL (SUC (n + k))
              (SND
              (FST (given_sem M m (used,unused)),
               SND (given_sem M m (used,unused)))) [26]
          proof
            assume ~(SND (given_sem M m (used,unused)) = []) [27];
            !c. c IN Unused_SEM M (used,unused) m ==> clause c [28]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [GIVEN_INVARIANT]),4,3,21,27;
            !c. MEM c (SND (given_sem M m (used,unused))) ==> clause c [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IN_SET_OF_LIST; GSYM Unused_SEM]),4,3,21,27,28;
            !gcl.
                HD (SND (given_sem M m (used,unused))) = gcl
                ==> ~(SND (given_sem M m (used,unused)) = [])
                ==> resolvents_sem M gcl
                    (CONS gcl (FST (given_sem M m (used,unused)))) =
                    new
                ==> (!c.
                         MEM c
                         (list_of_set
                         (allresolvents_sem M {gcl}
                         (gcl INSERT
                          set_of_list
                          (FST (given_sem M m (used,unused))))))
                         ==> clause c) [30]
            proof
              let gcl be form->bool;
              assume HD (SND (given_sem M m (used,unused))) = gcl [31];
              assume ~(SND (given_sem M m (used,unused)) = []) [32];
              assume resolvents_sem M gcl
                     (CONS gcl (FST (given_sem M m (used,unused)))) =
                     new [33];
              ~(([] :(form->bool)list) = ([] :(form->bool)list))
              ==> MEM (HD ([] :(form->bool)list))
                  ([] :(form->bool)list) [34]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [MEM; HD]),4,3,33,31;
              !h t.
                  (~(t = ([] :(form->bool)list)) ==> MEM (HD t) t)
                  ==> ~(CONS h t = ([] :(form->bool)list))
                  ==> MEM (HD (CONS h t)) (CONS h t) [35]
              proof
                let h be form->bool;
                let t be (form->bool)list;
                assume ~(t = []) ==> MEM (HD t) t [36];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [MEM; HD]),4,3,33,31,36;
              !l. ~(l = ([] :(form->bool)list)) ==> MEM (HD l) l [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,33,31,34,35;
              ~(SND (given_sem M m (used,unused)) = [])
              ==> MEM (HD (SND (given_sem M m (used,unused))))
                  (SND (given_sem M m (used,unused))) [38] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "SND(given_sem M m (used,unused))"),
    (parse_term "l:(form->bool)list"))),4,3,33,31,37;
              MEM (HD (SND (given_sem M m (used,unused))))
              (SND (given_sem M m (used,unused))) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(SND(given_sem M m (used,unused)) = [])")),4,3,33,32,31,38;
              MEM gcl (SND (given_sem M m (used,unused))) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "gcl"),4,3,33,32,31,39;
              gcl IN Unused_SEM M (used,unused) m [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [Unused_SEM; IN_SET_OF_LIST]),4,3,33,32,31,40;
              clause gcl [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "gcl IN Unused_SEM M(used,unused) m")
  (fun th -> ASM_MESON_TAC [th; GIVEN_INVARIANT])),4,3,33,32,31,41;
              (!c. c = gcl ==> clause gcl) /\
              (!c.
                   c = gcl \/ c IN Used_SEM M (used,unused) m
                   ==> clause c) [43] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "clause gcl")
  (fun th -> ASM_MESON_TAC [th; GIVEN_INVARIANT])),4,3,33,32,31,42;
              (!c. c = gcl ==> clause gcl) /\
              (!c.
                   c = gcl \/
                   c IN set_of_list (FST (given_sem M m (used,unused)))
                   ==> clause c) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM Used_SEM]),4,3,33,32,31,43;
              FINITE (Used_SEM M (used,unused) m) /\
              (!c. c = gcl ==> clause gcl) /\
              (!c.
                   c = gcl \/ c IN Used_SEM M (used,unused) m
                   ==> clause c) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [Used_SEM; FINITE_SET_OF_LIST]),4,3,33,32,31,44;
              FINITE (gcl INSERT Used_SEM M (used,unused) m) /\
              (!c. c = gcl ==> clause gcl) /\
              (!c.
                   c = gcl \/ c IN Used_SEM M (used,unused) m
                   ==> clause c) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_INSERT]),4,3,33,32,31,45;
              FINITE (gcl INSERT Used_SEM M (used,unused) m) /\
              (!c. c IN {gcl} ==> clause c) /\
              (!c.
                   c IN gcl INSERT Used_SEM M (used,unused) m
                   ==> clause c) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_INSERT; NOT_IN_EMPTY]),4,3,33,32,31,46;
              FINITE {gcl} /\
              FINITE (gcl INSERT Used_SEM M (used,unused) m) /\
              (!c. c IN {gcl} ==> clause c) /\
              (!c.
                   c IN gcl INSERT Used_SEM M (used,unused) m
                   ==> clause c) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [FINITE_RULES; FINITE_SET_OF_LIST]),4,3,33,32,31,47;
              FINITE
              (allresolvents_sem M {gcl}
              (gcl INSERT Used_SEM M (used,unused) m)) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALLRESOLVENTS_SEM_FINITE),4,3,33,32,31,48;
              !c.
                  MEM c
                  (list_of_set
                  (allresolvents_sem M {gcl}
                  (gcl INSERT Used_SEM M (used,unused) m))) =
                  (c IN
                   allresolvents_sem M {gcl}
                   (gcl INSERT Used_SEM M (used,unused) m)) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEM_LIST_OF_SET),4,3,33,32,31,49;
              (!c. c IN {gcl} ==> clause c) /\
              (!c.
                   c IN gcl INSERT Used_SEM M (used,unused) m
                   ==> clause c) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN_INSERT; NOT_IN_EMPTY]),4,3,33,32,31,43;
              !c.
                  c IN
                  allresolvents_sem M {gcl}
                  (gcl INSERT Used_SEM M (used,unused) m)
                  ==> clause c [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALLRESOLVENTS_SEM_CLAUSE),4,3,33,32,31,51;
              !c.
                  MEM c
                  (list_of_set
                  (allresolvents_sem M {gcl}
                  (gcl INSERT Used_SEM M (used,unused) m)))
                  ==> clause c [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!c. MEM c (list_of_set (allresolvents_sem M {gcl}\n                          (gcl INSERT Used_SEM M (used,unused) m))) <=>\n                      c IN (allresolvents_sem M {gcl}\n                           (gcl INSERT Used_SEM M (used,unused) m))")
  (fun th -> REWRITE_TAC [th])),4,3,33,32,31,50,52;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM Used_SEM]),4,3,33,32,31,53;
            !c.
                MEM c
                (list_of_set
                (allresolvents_sem M
                 {HD (SND (given_sem M m (used,unused)))}
                (HD (SND (given_sem M m (used,unused))) INSERT
                 set_of_list (FST (given_sem M m (used,unused))))))
                ==> clause c [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "gcl = HD (SND (given_sem M m (used,unused)))")),4,3,21,27,30;
            !c.
                MEM c
                (resolvents_sem M
                 (HD (SND (given_sem M m (used,unused))))
                (CONS (HD (SND (given_sem M m (used,unused))))
                (FST (given_sem M m (used,unused)))))
                ==> clause c [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [resolvents_sem; set_of_list]),4,3,21,27,54;
            !c. MEM c new ==> clause c [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "new"),4,3,21,27,55;
            (!c. MEM c new ==> clause c)
            ==> (!c.
                     MEM c (SND (given_sem M m (used,unused)))
                     ==> clause c)
            ==> SUC (n + k) <
                LENGTH (SND (given_sem M m (used,unused)))
            ==> EL (n + k)
                (ITLIST
                 (incorporate (HD (SND (given_sem M m (used,unused)))))
                 new
                (TL (SND (given_sem M m (used,unused))))) subsumes
                EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [57]
            proof
              assume !c. MEM c new ==> clause c [58];
              ~(([] :(form->bool)list) = ([] :(form->bool)list))
              ==> (!c. MEM c ([] :(form->bool)list) ==> clause c)
              ==> SUC (n + k) < LENGTH ([] :(form->bool)list)
              ==> EL (n + k)
                  (ITLIST (incorporate (HD ([] :(form->bool)list))) new
                  (TL ([] :(form->bool)list))) subsumes
                  EL (SUC (n + k)) ([] :(form->bool)list) [59]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [NOT_CONS_NIL; EL; HD; TL]),4,3,21,58;
              !h t.
                  (~(t = [])
                   ==> (!c. MEM c t ==> clause c)
                   ==> SUC (n + k) < LENGTH t
                   ==> EL (n + k)
                       (ITLIST (incorporate (HD t)) new (TL t)) subsumes
                       EL (SUC (n + k)) t)
                  ==> ~(CONS h t = [])
                  ==> (!c. MEM c (CONS h t) ==> clause c)
                  ==> SUC (n + k) < LENGTH (CONS h t)
                  ==> EL (n + k)
                      (ITLIST (incorporate (HD (CONS h t))) new
                      (TL (CONS h t))) subsumes
                      EL (SUC (n + k)) (CONS h t) [60]
              proof
                let h be form->bool;
                let t be (form->bool)list;
                assume ~(t = [])
                       ==> (!c. MEM c t ==> clause c)
                       ==> SUC (n + k) < LENGTH t
                       ==> EL (n + k)
                           (ITLIST (incorporate (HD t)) new (TL t)) subsumes
                           EL (SUC (n + k)) t [61];
                !p.
                    (!c. MEM c [] ==> clause c)
                    ==> (!c. MEM c (CONS h t) ==> clause c)
                    ==> p < LENGTH t
                    ==> EL p (ITLIST (incorporate h) [] t) subsumes
                        EL p t [62]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [ITLIST; subsumes_REFL]),4,3,21,61;
                !h' t'.
                    (!p.
                         (!c. MEM c t' ==> clause c)
                         ==> (!c. MEM c (CONS h t) ==> clause c)
                         ==> p < LENGTH t
                         ==> EL p (ITLIST (incorporate h) t' t) subsumes
                             EL p t)
                    ==> (!p.
                             (!c. MEM c (CONS h' t') ==> clause c)
                             ==> (!c. MEM c (CONS h t) ==> clause c)
                             ==> p < LENGTH t
                             ==> EL p
                                 (ITLIST (incorporate h) (CONS h' t')
                                 t) subsumes
                                 EL p t) [63]
                proof
                  let h' be form->bool;
                  let t' be (form->bool)list;
                  assume !p.
                             (!c. MEM c t' ==> clause c)
                             ==> (!c. MEM c (CONS h t) ==> clause c)
                             ==> p < LENGTH t
                             ==> EL p (ITLIST (incorporate h) t' t) subsumes
                                 EL p t [64];
                  !p.
                      (!c. MEM c (CONS h' t') ==> clause c)
                      ==> (!c. MEM c (CONS h t) ==> clause c)
                      ==> p < LENGTH t
                      ==> EL p
                          (incorporate h h'
                          (ITLIST (incorporate h) t' t)) subsumes
                          EL p t [65]
                  proof
                    let p be num;
                    p < LENGTH t
                    ==> (!c. MEM c (CONS h t) ==> clause c)
                    ==> (!c. MEM c (CONS h' t') ==> clause c)
                    ==> EL p
                        (incorporate h h'
                        (ITLIST (incorporate h) t' t)) subsumes
                        EL p t [66]
                    proof
                      assume p < LENGTH t [67];
                      assume !c. MEM c (CONS h t) ==> clause c [68];
                      assume !c. MEM c (CONS h' t') ==> clause c [69];
                      !c. MEM c t' ==> clause c [70]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM]),4,3,21,61,69,68,67;
                      !current gcl new.
                          (!c. MEM c current ==> clause c) /\
                          (!c. MEM c new ==> clause c)
                          ==> (!c.
                                   MEM c
                                   (ITLIST (incorporate gcl) new
                                   current)
                                   ==> clause c) [71]
                      proof
                        let current be (form->bool)list;
                        !gcl new.
                            (!c. MEM c current ==> clause c) /\
                            (!c. MEM c new ==> clause c)
                            ==> (!c.
                                     MEM c
                                     (ITLIST (incorporate gcl) new
                                     current)
                                     ==> clause c) [72]
                        proof
                          let gcl be form->bool;
                          (!c. MEM c current ==> clause c) /\
                          (!c. MEM c [] ==> clause c)
                          ==> (!c.
                                   MEM c
                                   (ITLIST (incorporate gcl) []
                                   current)
                                   ==> clause c) [73]
                            from REWRITE_TAC [ITLIST; MEM];
                          !h t.
                              ((!c. MEM c current ==> clause c) /\
                               (!c. MEM c t ==> clause c)
                               ==> (!c.
                                        MEM c
                                        (ITLIST (incorporate gcl) t
                                        current)
                                        ==> clause c))
                              ==> (!c. MEM c current ==> clause c) /\
                                  (!c. MEM c (CONS h t) ==> clause c)
                              ==> (!c.
                                       MEM c
                                       (ITLIST (incorporate gcl)
                                        (CONS h t)
                                       current)
                                       ==> clause c) [74]
                          proof
                            let h be form->bool;
                            let t be (form->bool)list;
                            assume (!c. MEM c current ==> clause c) /\
                                   (!c. MEM c t ==> clause c)
                                   ==> (!c.
                                            MEM c
                                            (ITLIST (incorporate gcl) t
                                            current)
                                            ==> clause c) [75];
                            !c.
                                MEM c
                                (incorporate gcl h
                                (ITLIST (incorporate gcl) t current))
                                ==> (!c. c = h \/ MEM c t ==> clause c)
                                ==> (!c. MEM c current ==> clause c)
                                ==> clause c [76]
                            proof
                              let c be form->bool;
                              assume MEM c
                                     (incorporate gcl h
                                     (ITLIST (incorporate gcl) t
                                     current)) [77];
                              assume !c. c = h \/ MEM c t ==> clause c [78];
                              assume !c. MEM c current ==> clause c [79];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [INCORPORATE_CLAUSE]),75,79,78,77;
                            (!c. MEM c current ==> clause c) /\
                            (!c. c = h \/ MEM c t ==> clause c)
                            ==> (!c.
                                     MEM c
                                     (incorporate gcl h
                                     (ITLIST (incorporate gcl) t
                                     current))
                                     ==> clause c) [80]
                              by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),75,76;
                          qed
                            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST; MEM]),75,80;
                        qed
                          by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),73,74;
                      qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),72;
                      (!c. MEM c t ==> clause c) /\
                      (!c. MEM c t' ==> clause c) [81]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM]),4,3,21,61,69,68,67;
                      !c.
                          MEM c (ITLIST (incorporate h) t' t)
                          ==> clause c [82] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!current gcl new.\n        (!c. MEM c current ==> clause c) /\\\n        (!c. MEM c new ==> clause c)\n        ==> !c. MEM c (ITLIST (incorporate gcl) new current)\n                ==> clause c")
  MATCH_MP_TAC),4,3,21,61,69,68,67,71,81;
                      clause h' [83]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEM]),4,3,21,61,69,68,67;
                      !gcl current lis.
                          LENGTH current <=
                          LENGTH (ITLIST (incorporate gcl) lis current) [84]
                      proof
                        let gcl be form->bool;
                        !current lis.
                            LENGTH current <=
                            LENGTH
                            (ITLIST (incorporate gcl) lis current) [85]
                        proof
                          let current be (form->bool)list;
                          LENGTH current <=
                          LENGTH (ITLIST (incorporate gcl) [] current) [86]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ITLIST; LE_REFL]),4,3,21,61,69,68,67;
                          !h'' t''.
                              LENGTH current <=
                              LENGTH
                              (ITLIST (incorporate gcl) t'' current)
                              ==> LENGTH current <=
                                  LENGTH
                                  (ITLIST (incorporate gcl)
                                   (CONS h'' t'')
                                  current) [87]
                          proof
                            let h'' be form->bool;
                            let t'' be (form->bool)list;
                            assume LENGTH current <=
                                   LENGTH
                                   (ITLIST (incorporate gcl) t''
                                   current) [88];
                            LENGTH current <=
                            LENGTH
                            (incorporate gcl h''
                            (ITLIST (incorporate gcl) t'' current)) [89]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_TRANS; LENGTH_INCORPORATE]),4,3,21,61,69,68,67,88;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; LE_REFL]),4,3,21,61,69,68,67,88,89;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,21,61,69,68,67,86,87;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,3,21,61,69,68,67,85;
                      p < LENGTH (ITLIST (incorporate h) t' t) [90] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!gcl current lis.\n        LENGTH(current) <= LENGTH(ITLIST (incorporate gcl) lis current)")
  (fun th -> ASM_MESON_TAC [LTE_TRANS; th])),4,3,21,61,69,68,67,84;
                      clause h' /\
                      p < LENGTH (ITLIST (incorporate h) t' t) [91]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,61,69,68,67,83,90;
                      (!c.
                           MEM c (ITLIST (incorporate h) t' t)
                           ==> clause c) /\
                      clause h' /\
                      p < LENGTH (ITLIST (incorporate h) t' t) [92]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,61,69,68,67,82,91;
                      clause
                      (EL p
                      (incorporate h h' (ITLIST (incorporate h) t' t))) [93]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INCORPORATE_CLAUSE_EL),4,3,21,61,69,68,67,92;
                      EL p
                      (incorporate h h' (ITLIST (incorporate h) t' t)) subsumes
                      EL p (ITLIST (incorporate h) t' t) [94]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INCORPORATE_SUBSUMES_SELF),4,3,21,61,69,68,67,90;
                      clause
                      (EL p
                      (incorporate h h' (ITLIST (incorporate h) t' t))) /\
                      EL p
                      (incorporate h h' (ITLIST (incorporate h) t' t)) subsumes
                      EL p (ITLIST (incorporate h) t' t) [95]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,21,61,69,68,67,93,94;
                      EL p (ITLIST (incorporate h) t' t) subsumes
                      EL p t
                      ==> EL p
                          (incorporate h h'
                          (ITLIST (incorporate h) t' t)) subsumes
                          EL p t [96] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ONCE_REWRITE_RULE
     [TAUT (parse_term "a /\\ b /\\ c ==> d <=> a /\\ b ==> c ==> d")]
     subsumes_TRANS)),4,3,21,61,69,68,67,95;
                      ((!c. MEM c t' ==> clause c)
                       ==> EL p (ITLIST (incorporate h) t' t) subsumes
                           EL p t)
                      ==> EL p
                          (incorporate h h'
                          (ITLIST (incorporate h) t' t)) subsumes
                          EL p t [97]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,21,61,69,68,67,70,96;
                      ((!c. MEM c t' ==> clause c)
                       ==> (!c. MEM c (CONS h t) ==> clause c)
                       ==> p < LENGTH t
                       ==> EL p (ITLIST (incorporate h) t' t) subsumes
                           EL p t)
                      ==> EL p
                          (incorporate h h'
                          (ITLIST (incorporate h) t' t)) subsumes
                          EL p t [98]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,21,61,69,68,67,97;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:num")))),4,3,21,61,64,69,68,67,98;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,21,61,64,66;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; subsumes_REFL]),4,3,21,61,64,65;
                !new p.
                    (!c. MEM c new ==> clause c)
                    ==> (!c. MEM c (CONS h t) ==> clause c)
                    ==> p < LENGTH t
                    ==> EL p (ITLIST (incorporate h) new t) subsumes
                        EL p t [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,21,61,62,63;
                !p.
                    (!c. MEM c new ==> clause c)
                    ==> (!c. MEM c (CONS h t) ==> clause c)
                    ==> p < LENGTH t
                    ==> EL p (ITLIST (incorporate h) new t) subsumes
                        EL p t [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "new:(form->bool)list"), (parse_term "new:(form->bool)list"))),4,3,21,61,99;
                (!c. MEM c new ==> clause c)
                ==> (!c. MEM c (CONS h t) ==> clause c)
                ==> n + k < LENGTH t
                ==> EL (n + k) (ITLIST (incorporate h) new t) subsumes
                    EL (n + k) t [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n + k:num"), (parse_term "p:num"))),4,3,21,61,100;
                (!c. MEM c (CONS h t) ==> clause c)
                ==> n + k < LENGTH t
                ==> EL (n + k) (ITLIST (incorporate h) new t) subsumes
                    EL (n + k) t [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!c. MEM c new ==> clause c")),4,3,21,58,61,101;
                (!c. MEM c (CONS h t) ==> clause c)
                ==> SUC (n + k) < LENGTH (CONS h t)
                ==> EL (n + k) (ITLIST (incorporate h) new t) subsumes
                    EL (n + k) t [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH; LT_SUC]),4,3,21,58,61,102;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL; EL; HD; TL]),4,3,21,58,61,103;
              !l.
                  ~(l = [])
                  ==> (!c. MEM c l ==> clause c)
                  ==> SUC (n + k) < LENGTH l
                  ==> EL (n + k)
                      (ITLIST (incorporate (HD l)) new (TL l)) subsumes
                      EL (SUC (n + k)) l [104]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,21,58,59,60;
              ~(SND (given_sem M m (used,unused)) = [])
              ==> (!c.
                       MEM c (SND (given_sem M m (used,unused)))
                       ==> clause c)
              ==> SUC (n + k) <
                  LENGTH (SND (given_sem M m (used,unused)))
              ==> EL (n + k)
                  (ITLIST
                   (incorporate
                   (HD (SND (given_sem M m (used,unused)))))
                   new
                  (TL (SND (given_sem M m (used,unused))))) subsumes
                  EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [105] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "SND(given_sem M m (used,unused))"),
    (parse_term "l:(form->bool)list"))),4,3,21,58,104;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(SND (given_sem M m (used,unused)) = [])")),4,3,21,27,58,105;
            (!c.
                 MEM c (SND (given_sem M m (used,unused))) ==> clause c)
            ==> SUC (n + k) <
                LENGTH (SND (given_sem M m (used,unused)))
            ==> EL (n + k)
                (ITLIST
                 (incorporate (HD (SND (given_sem M m (used,unused)))))
                 new
                (TL (SND (given_sem M m (used,unused))))) subsumes
                EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [106]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!c. MEM c new ==> clause c") MP_TAC),4,3,21,27,56,57;
            SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))
            ==> EL (n + k)
                (ITLIST
                 (incorporate (HD (SND (given_sem M m (used,unused)))))
                 new
                (TL (SND (given_sem M m (used,unused))))) subsumes
                EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [107] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!c. MEM c (SND (given_sem M m (used,unused))) ==> clause c")
  MP_TAC),4,3,21,27,29,106;
            EL (n + k)
            (ITLIST
             (incorporate (HD (SND (given_sem M m (used,unused)))))
             new
            (TL (SND (given_sem M m (used,unused))))) subsumes
            EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [108]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))")),4,3,9,21,27,107;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SND]),4,3,9,21,27,108;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,9,21,22,26;
        EL (n + k)
        (SND
        (if SND (given_sem M m (used,unused)) = []
         then FST (given_sem M m (used,unused)),
              SND (given_sem M m (used,unused))
         else let new =
                  resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                  (CONS (HD (SND (given_sem M m (used,unused))))
                  (FST (given_sem M m (used,unused)))) in
              insert (HD (SND (given_sem M m (used,unused))))
              (FST (given_sem M m (used,unused))),
              ITLIST
              (incorporate (HD (SND (given_sem M m (used,unused)))))
              new
              (TL (SND (given_sem M m (used,unused)))))) subsumes
        EL (SUC (n + k))
        (SND
        (FST (given_sem M m (used,unused)),
         SND (given_sem M m (used,unused)))) [109]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (LET_TAC),4,3,9,20;
        EL (n + k)
        (SND
        (step_sem M
        (FST (given_sem M m (used,unused)),
         SND (given_sem M m (used,unused))))) subsumes
        EL (SUC (n + k))
        (SND
        (FST (given_sem M m (used,unused)),
         SND (given_sem M m (used,unused)))) [110]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (PURE_REWRITE_TAC [step_sem]),4,3,9,109;
        EL (n + k) (SND (step_sem M (given_sem M m (used,unused)))) subsumes
        EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [111]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "given_sem M m (used,unused)") PAIR))),4,3,9,110;
        EL (n + k) (SND (given_sem M (SUC m) (used,unused))) subsumes
        EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [112]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [given_sem]),4,3,9,111;
        clause (EL n (SND (given_sem M (SUC (m + k)) (used,unused)))) /\
        EL (n + k) (SND (given_sem M (SUC m) (used,unused))) subsumes
        EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [113]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,9,19,112;
        EL n (SND (given_sem M (SUC (m + k)) (used,unused))) subsumes
        EL (n + k) (SND (given_sem M (SUC m) (used,unused)))
        ==> EL n (SND (given_sem M (SUC (m + k)) (used,unused))) subsumes
            EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [114] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (ONCE_REWRITE_RULE
     [TAUT (parse_term "a /\\ b /\\ c ==> d <=> a /\\ c ==> b ==> d")]
     subsumes_TRANS)),4,3,9,113;
        (n + k < LENGTH (SND (given_sem M (SUC m) (used,unused)))
         ==> EL n (SND (given_sem M (SUC (m + k)) (used,unused))) subsumes
             EL (n + k) (SND (given_sem M (SUC m) (used,unused))))
        ==> EL n (SND (given_sem M (SUC (m + k)) (used,unused))) subsumes
            EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [115]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,3,9,12,114;
        (n + k < LENGTH (SND (given_sem M (SUC m) (used,unused)))
         ==> EL n (SND (given_sem M (SUC m + k) (used,unused))) subsumes
             EL (n + k) (SND (given_sem M (SUC m) (used,unused))))
        ==> EL n (SND (given_sem M (SUC (m + k)) (used,unused))) subsumes
            EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [116]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,3,9,115;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "SUC m"; parse_term "n:num"]))),4,3,7,9,116;
      !m n.
          SUC (n + k) < LENGTH (SND (given_sem M m (used,unused)))
          ==> EL n (SND (given_sem M (SUC (m + k)) (used,unused))) subsumes
              EL (SUC (n + k)) (SND (given_sem M m (used,unused))) [117]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; subsumes_REFL]),4,3,7,117;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let SUB_SUBSUMES_UNUSED = Miz3_inline.prove
 (`(!c. MEM c used ==> clause c) /\
   (!c. MEM c unused ==> clause c)
   ==> !n. Sub_SEM M (used,unused)
              (n + LENGTH(SND(given_sem M n (used,unused))))
           SUBSUMES (Sub_SEM M (used,unused) n UNION
                     Unused_SEM M(used,unused) n)`,
  ("@binding:Logic/givensem.ml:624:4:SUB_SUBSUMES_UNUSED:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
parameter used unused be (form->bool)list;
(!c. MEM c used ==> clause c) /\ (!c. MEM c unused ==> clause c)
==> (!n.
         Sub_SEM M (used,unused)
         (n + LENGTH (SND (given_sem M n (used,unused)))) SUBSUMES
         Sub_SEM M (used,unused) n UNION Unused_SEM M (used,unused) n) [1]
proof
  (!c. MEM c unused ==> clause c)
  ==> (!c. MEM c used ==> clause c)
  ==> (!n.
           Sub_SEM M (used,unused)
           (n + LENGTH (SND (given_sem M n (used,unused)))) SUBSUMES
           Sub_SEM M (used,unused) n UNION Unused_SEM M (used,unused) n) [2]
  proof
    assume !c. MEM c unused ==> clause c [3];
    assume !c. MEM c used ==> clause c [4];
    !m n.
    Sub_SEM M (used,unused) (m + n) SUBSUMES
    Sub_SEM M (used,unused) m UNION
    set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))) [5]
    proof
      let m be num;
      Sub_SEM M (used,unused) m SUBSUMES
      Sub_SEM M (used,unused) m UNION
      set_of_list (FIRSTN 0 (SND (given_sem M m (used,unused)))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [FIRSTN; set_of_list; UNION_EMPTY; SUBSUMES_REFL]),4,3;
      Sub_SEM M (used,unused) (m + 0) SUBSUMES
      Sub_SEM M (used,unused) m UNION
      set_of_list (FIRSTN 0 (SND (given_sem M m (used,unused)))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,3,6;
      !n.
          Sub_SEM M (used,unused) (m + n) SUBSUMES
          Sub_SEM M (used,unused) m UNION
          set_of_list (FIRSTN n (SND (given_sem M m (used,unused))))
          ==> Sub_SEM M (used,unused) (m + SUC n) SUBSUMES
              Sub_SEM M (used,unused) m UNION
              set_of_list
              (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [8]
      proof
        let n be num;
        assume Sub_SEM M (used,unused) (m + n) SUBSUMES
               Sub_SEM M (used,unused) m UNION
               set_of_list
               (FIRSTN n (SND (given_sem M m (used,unused)))) [9];
        SND (given_sem M (m + n) (used,unused)) = []
        ==> Sub_SEM M (used,unused) (m + n) SUBSUMES
            Sub_SEM M (used,unused) m UNION
            set_of_list
            (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [10]
        proof
          assume (SND (given_sem M (m + n) (used,unused)) = []) [11];
          LENGTH (SND (given_sem M m (used,unused))) <=
          LENGTH (SND (given_sem M (m + n) (used,unused))) + n /\
          LENGTH (SND (given_sem M (m + n) (used,unused))) + n <= n [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH_UNUSED_CHANGE; LENGTH; ADD_CLAUSES; LE_REFL]),4,3,9,11;
          ?n'.
              LENGTH (SND (given_sem M m (used,unused))) <= n' /\
              n' <= n [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "LENGTH(SND (given_sem M (m + n) (used,unused))) + n")),4,3,9,11,12;
          LENGTH (SND (given_sem M m (used,unused))) <= n [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,9,11,13;
          FIRSTN (SUC n) (SND (given_sem M m (used,unused))) =
          FIRSTN n (SND (given_sem M m (used,unused))) [15] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "LENGTH(SND (given_sem M m (used,unused))) <= n")
  (fun th ->
     MESON_TAC
       [th;
       FIRSTN_TRIVIAL;
       LE_REFL;
       ARITH_RULE (parse_term "x <= n ==> x <= SUC n")])),4,3,9,11,14;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "FIRSTN (SUC n) (SND(given_sem M m (used,unused))) =\n                  FIRSTN n (SND(given_sem M m (used,unused)))")
  (fun th -> ASM_REWRITE_TAC [th])),4,3,9,11,15;
        ~(SND (given_sem M (m + n) (used,unused)) = [])
        ==> HD (SND (given_sem M (m + n) (used,unused))) INSERT
            Sub_SEM M (used,unused) (m + n) SUBSUMES
            Sub_SEM M (used,unused) m UNION
            set_of_list
            (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [16]
        proof
          assume ~(SND (given_sem M (m + n) (used,unused)) = []) [17];
          (SND (given_sem M m (used,unused)) = []
          ==> HD (SND (given_sem M (m + n) (used,unused))) INSERT
              Sub_SEM M (used,unused) (m + n) SUBSUMES
              Sub_SEM M (used,unused) m UNION set_of_list []) [18]
          proof
            assume (SND (given_sem M m (used,unused)) = []) [19];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LENGTH_UNUSED_ZERO]),4,3,9,17,19;
          ~(SND (given_sem M m (used,unused)) = [])
          ==> HD (SND (given_sem M (m + n) (used,unused))) INSERT
              Sub_SEM M (used,unused) (m + n) SUBSUMES
              Sub_SEM M (used,unused) m UNION
              set_of_list
              (CONS (HD (SND (given_sem M m (used,unused))))
              (FIRSTN n (TL (SND (given_sem M m (used,unused)))))) [20]
          proof
            assume ~(SND (given_sem M m (used,unused)) = []) [21];
            ~(([] :(form->bool)list) = ([] :(form->bool)list))
            ==> MEM (HD ([] :(form->bool)list)) ([] :(form->bool)list) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [MEM; HD]),4,3,9,21;
            !h t.
                (~(t = ([] :(form->bool)list)) ==> MEM (HD t) t)
                ==> ~(CONS h t = ([] :(form->bool)list))
                ==> MEM (HD (CONS h t)) (CONS h t) [23]
            proof
              let h be form->bool;
              let t be (form->bool)list;
              assume ~(t = []) ==> MEM (HD t) t [24];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [MEM; HD]),4,3,9,21,24;
            !l. ~(l = ([] :(form->bool)list)) ==> MEM (HD l) l [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,9,21,22,23;
            ~(SND (given_sem M (m + n) (used,unused)) = [])
            ==> MEM (HD (SND (given_sem M (m + n) (used,unused))))
                (SND (given_sem M (m + n) (used,unused))) [26] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "SND(given_sem M(m + n) (used,unused))"),
    (parse_term "l:(form->bool)list"))),4,3,9,21,25;
            ~(SND (given_sem M (m + n) (used,unused)) = [])
            ==> HD (SND (given_sem M (m + n) (used,unused))) IN
                Unused_SEM M (used,unused) (m + n) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Unused_SEM; IN_SET_OF_LIST]),4,3,9,21,26;
            HD (SND (given_sem M (m + n) (used,unused))) IN
            Unused_SEM M (used,unused) (m + n) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(SND(given_sem M (m + n) (used,unused)) = [])")),4,3,9,17,21,27;
            HD (SND (given_sem M (m + n) (used,unused))) IN
            Unused_SEM M (used,unused) (m + n)
            ==> (!c.
                     c = HD (SND (given_sem M (m + n) (used,unused))) \/
                     c IN Sub_SEM M (used,unused) (m + n)
                     ==> clause c) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [GIVEN_INVARIANT]),4,3,9,17,21;
            !c.
                c = HD (SND (given_sem M (m + n) (used,unused))) \/
                c IN Sub_SEM M (used,unused) (m + n)
                ==> clause c [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "HD(SND(given_sem M (m + n) (used,unused))) IN\n      Unused_SEM M (used,unused) (m + n)")
  MP_TAC),4,3,9,17,21,28,29;
            !c.
                c IN
                HD (SND (given_sem M (m + n) (used,unused))) INSERT
                Sub_SEM M (used,unused) (m + n)
                ==> clause c [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT]),4,3,9,17,21,30;
            {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
            {HD (SND (given_sem M (m + n) (used,unused)))} /\
            Sub_SEM M (used,unused) (m + n) SUBSUMES
            Sub_SEM M (used,unused) m UNION
            set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))) [32]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSUMES_REFL]),4,3,9,17,21;
            {HD (SND (given_sem M (m + n) (used,unused)))} UNION
            Sub_SEM M (used,unused) (m + n) SUBSUMES
            {HD (SND (given_sem M (m + n) (used,unused)))} UNION
            Sub_SEM M (used,unused) m UNION
            set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_UNION),4,3,9,17,21,32;
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            Sub_SEM M (used,unused) (m + n) SUBSUMES
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            (Sub_SEM M (used,unused) m UNION
             set_of_list (FIRSTN n (SND (given_sem M m (used,unused))))) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let lemma = prove ((parse_term \"x INSERT s = {x} UNION s\"), (SET_TAC [])) in\nONCE_REWRITE_TAC [lemma]"),4,3,9,17,21,33;
            ~(SND (given_sem M m (used,unused)) = [])
            ==> {HD (SND (given_sem M m (used,unused)))} UNION
                set_of_list
                (FIRSTN n (TL (SND (given_sem M m (used,unused))))) =
                HD (SND (given_sem M m (used,unused))) INSERT
                set_of_list
                (FIRSTN n (TL (SND (given_sem M m (used,unused))))) [35]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),4,3,9,17;
            ~(SND (given_sem M m (used,unused)) = [])
            ==> {HD (SND (given_sem M m (used,unused)))} UNION
                set_of_list
                (FIRSTN n (TL (SND (given_sem M m (used,unused))))) =
                set_of_list
                (CONS (HD (SND (given_sem M m (used,unused))))
                (FIRSTN n (TL (SND (given_sem M m (used,unused)))))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list]),4,3,9,17,35;
            {HD (SND (given_sem M m (used,unused)))} UNION
            set_of_list
            (FIRSTN n (TL (SND (given_sem M m (used,unused))))) =
            set_of_list
            (CONS (HD (SND (given_sem M m (used,unused))))
            (FIRSTN n (TL (SND (given_sem M m (used,unused)))))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(SND (given_sem M m (used,unused)) = [])")),4,3,9,17,21,36;
            {HD (SND (given_sem M m (used,unused)))} UNION
            set_of_list
            (FIRSTN n (TL (SND (given_sem M m (used,unused))))) =
            set_of_list
            (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FIRSTN]),4,3,9,17,21,37;
            LENGTH (SND (given_sem M m (used,unused))) <= n
            ==> set_of_list
                (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
                set_of_list
                (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [39]
            proof
              assume LENGTH (SND (given_sem M m (used,unused))) <= n [40];
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) SUBSET
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {HD (SND (given_sem M (m + n) (used,unused)))} [41]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC [SUBSET; IN_UNION]),4,3,9,17,21,40;
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) SUBSUMES
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) /\
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) SUBSET
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {HD (SND (given_sem M (m + n) (used,unused)))} [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES_REFL]),4,3,9,17,21,40,41;
              ?s.
                  s SUBSUMES
                  set_of_list
                  (FIRSTN n (SND (given_sem M m (used,unused)))) /\
                  s SUBSET
                  set_of_list
                  (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                  {HD (SND (given_sem M (m + n) (used,unused)))} [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "set_of_list(FIRSTN n (SND (given_sem M m (used,unused))))")),4,3,9,17,21,40,42;
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_SUBSET),4,3,9,17,21,40,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FIRSTN_SHORT]),4,3,9,17,21,40,44;
            ~(LENGTH (SND (given_sem M m (used,unused))) <= n)
            ==> set_of_list
                (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
                set_of_list
                (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [45]
            proof
              assume ~(LENGTH (SND (given_sem M m (used,unused))) <= n) [46];
              !c.
                  MEM c (FIRSTN n (SND (given_sem M m (used,unused)))) \/
                  c = HD (SND (given_sem M (m + n) (used,unused)))
                  ==> clause c [47]
              proof
                let c be form->bool;
                c IN Unused_SEM M (used,unused) m ==> clause c [48]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [GIVEN_INVARIANT]),4,3,9,17,21,46;
                MEM c (SND (given_sem M m (used,unused))) ==> clause c [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IN_SET_OF_LIST; GSYM Unused_SEM]),4,3,9,17,21,46,48;
                MEM c (FIRSTN n (SND (given_sem M m (used,unused))))
                ==> clause c [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP FIRSTN_SUBLIST))),4,3,9,17,21,46,49;
                clause (HD (SND (given_sem M (m + n) (used,unused)))) [51] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "(HD(SND (given_sem M (m + n) (used,unused)))) IN\n      Unused_SEM M(used,unused) (m + n)")
  (fun th -> ASM_MESON_TAC [th; GIVEN_INVARIANT])),4,3,9,17,21,46,28;
                c = HD (SND (given_sem M (m + n) (used,unused)))
                ==> clause c [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,9,17,21,46,51;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),4,3,9,17,21,46,50,52;
              !c.
                  c IN
                  set_of_list
                  (FIRSTN n (SND (given_sem M m (used,unused)))) \/
                  c = HD (SND (given_sem M (m + n) (used,unused)))
                  ==> clause c [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SET_OF_LIST]),4,3,9,17,21,46,47;
              !c.
                  c IN
                  set_of_list
                  (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                  {HD (SND (given_sem M (m + n) (used,unused)))}
                  ==> clause c [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_INSERT; NOT_IN_EMPTY]),4,3,9,17,21,46,53;
              ~(LENGTH (SND (given_sem M m (used,unused))) <= n)
              ==> 0 + n < LENGTH (SND (given_sem M m (used,unused))) [55]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),4,3,9,17,21;
              0 + n < LENGTH (SND (given_sem M m (used,unused))) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(LENGTH (SND (given_sem M m (used,unused))) <= n)")),4,3,9,17,21,46,55;
              (!k m n.
                   n + k < LENGTH (SND (given_sem M m (used,unused)))
                   ==> EL n (SND (given_sem M (m + k) (used,unused))) subsumes
                       EL (n + k) (SND (given_sem M m (used,unused))))
              ==> EL 0 (SND (given_sem M (m + n) (used,unused))) subsumes
                  EL (0 + n) (SND (given_sem M m (used,unused))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,9,17,21,46,56;
              ((!c. MEM c used ==> clause c) /\
               (!c. MEM c unused ==> clause c)
               ==> (!k m n.
                        n + k <
                        LENGTH (SND (given_sem M m (used,unused)))
                        ==> EL n
                            (SND (given_sem M (m + k) (used,unused))) subsumes
                            EL (n + k)
                            (SND (given_sem M m (used,unused)))))
              ==> EL 0 (SND (given_sem M (m + n) (used,unused))) subsumes
                  EL (0 + n) (SND (given_sem M m (used,unused))) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,17,21,46,57;
              EL 0 (SND (given_sem M (m + n) (used,unused))) subsumes
              EL (0 + n) (SND (given_sem M m (used,unused))) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "used:(form->bool)list";
     parse_term "unused:(form->bool)list"] UNUSED_SUBSUMES_SELF)),4,3,9,17,21,46,58;
              EL 0 (SND (given_sem M (m + n) (used,unused))) subsumes
              EL n (SND (given_sem M m (used,unused))) [60] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV)
  [ARITH_RULE (parse_term "n = 0 + n")]),4,3,9,17,21,46,59;
              HD (SND (given_sem M (m + n) (used,unused))) subsumes
              EL n (SND (given_sem M m (used,unused))) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM (CONJUNCT1 EL)]),4,3,9,17,21,46,60;
              !cl'.
                  cl' = EL n (SND (given_sem M m (used,unused)))
                  ==> (?cl.
                           cl =
                           HD (SND (given_sem M (m + n) (used,unused))) /\
                           cl subsumes cl') [62] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "HD(SND(given_sem M (m + n) (used,unused))) subsumes\n    (EL n (SND (given_sem M m (used,unused))))")
  (fun th -> MESON_TAC [th])),4,3,9,17,21,46,61;
              {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
              {EL n (SND (given_sem M m (used,unused)))} [63]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES; IN_INSERT; NOT_IN_EMPTY]),4,3,9,17,21,46,62;
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) SUBSUMES
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) /\
              {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
              {EL n (SND (given_sem M m (used,unused)))} [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES_REFL]),4,3,9,17,21,46,63;
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {EL n (SND (given_sem M m (used,unused)))} [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_UNION),4,3,9,17,21,46,64;
              (!x.
                   x IN
                   set_of_list
                   (FIRSTN (SUC n) (SND (given_sem M m (used,unused))))
                   ==> x IN
                       set_of_list
                       (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                       {EL n (SND (given_sem M m (used,unused)))})
              ==> set_of_list
                  (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) SUBSET
                  set_of_list
                  (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                  {EL n (SND (given_sem M m (used,unused)))} [66]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [SUBSET; IN_UNION; IN_INSERT; NOT_IN_EMPTY]),4,3,9,17,21,46;
              (!x.
                   MEM x
                   (FIRSTN (SUC n) (SND (given_sem M m (used,unused))))
                   ==> MEM x
                       (APPEND
                        (FIRSTN n (SND (given_sem M m (used,unused))))
                       [EL n (SND (given_sem M m (used,unused)))]))
              ==> set_of_list
                  (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) SUBSET
                  set_of_list
                  (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                  {EL n (SND (given_sem M m (used,unused)))} [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM IN_SET_OF_LIST; SET_OF_LIST_APPEND; set_of_list]),4,3,9,17,21,46,66;
              set_of_list
              (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) SUBSET
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {EL n (SND (given_sem M m (used,unused)))} [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (GEN (parse_term "x:form->bool")
     (ISPECL
        [parse_term "x:form->bool";
        parse_term "n:num";
        parse_term "SND (given_sem M m (used,unused))"] FIRSTN_SUC))),4,3,9,17,21,46,67;
              set_of_list
              (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) SUBSUMES
              set_of_list
              (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) /\
              set_of_list
              (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) SUBSET
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {EL n (SND (given_sem M m (used,unused)))} [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSUMES_REFL]),4,3,9,17,21,46,68;
              ?s.
                  s SUBSUMES
                  set_of_list
                  (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) /\
                  s SUBSET
                  set_of_list
                  (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                  {EL n (SND (given_sem M m (used,unused)))} [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "set_of_list (FIRSTN (SUC n) (SND (given_sem M m (used,unused))))")),4,3,9,17,21,46,69;
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {EL n (SND (given_sem M m (used,unused)))} SUBSUMES
              set_of_list
              (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_SUBSET),4,3,9,17,21,46,70;
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {EL n (SND (given_sem M m (used,unused)))} /\
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {EL n (SND (given_sem M m (used,unused)))} SUBSUMES
              set_of_list
              (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,17,21,46,65,71;
              (!c.
                   c IN
                   set_of_list
                   (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                   {HD (SND (given_sem M (m + n) (used,unused)))}
                   ==> clause c) /\
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {EL n (SND (given_sem M m (used,unused)))} /\
              set_of_list
              (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
              {EL n (SND (given_sem M m (used,unused)))} SUBSUMES
              set_of_list
              (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,17,21,46,54,72;
              ?t.
                  (!c.
                       c IN
                       set_of_list
                       (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                       {HD (SND (given_sem M (m + n) (used,unused)))}
                       ==> clause c) /\
                  set_of_list
                  (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
                  {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
                  t /\
                  t SUBSUMES
                  set_of_list
                  (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "set_of_list(FIRSTN n (SND (given_sem M m (used,unused)))) UNION\n    {(EL n (SND (given_sem M m (used,unused))))}")),4,3,9,17,21,46,73;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_TRANS),4,3,9,17,21,46,74;
            set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
            {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
            set_of_list
            (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "LENGTH(SND (given_sem M m (used,unused))) <= n")),4,3,9,17,21,39,45;
            set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
            {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
            {HD (SND (given_sem M m (used,unused)))} UNION
            set_of_list
            (FIRSTN n (TL (SND (given_sem M m (used,unused))))) [76] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{(HD (SND (given_sem M m (used,unused))))} UNION\n    set_of_list(FIRSTN n (TL (SND (given_sem M m (used,unused))))) =\n    set_of_list(FIRSTN (SUC n) (SND (given_sem M m (used,unused))))")
  SUBST1_TAC),4,3,9,17,21,38,75;
            Sub_SEM M (used,unused) m SUBSUMES
            Sub_SEM M (used,unused) m /\
            set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
            {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
            {HD (SND (given_sem M m (used,unused)))} UNION
            set_of_list
            (FIRSTN n (TL (SND (given_sem M m (used,unused))))) [77]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSUMES_REFL]),4,3,9,17,21,76;
            Sub_SEM M (used,unused) m UNION
            set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))) UNION
            {HD (SND (given_sem M (m + n) (used,unused)))} SUBSUMES
            Sub_SEM M (used,unused) m UNION
            {HD (SND (given_sem M m (used,unused)))} UNION
            set_of_list
            (FIRSTN n (TL (SND (given_sem M m (used,unused))))) [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_UNION),4,3,9,17,21,77;
            {HD (SND (given_sem M (m + n) (used,unused)))} UNION
            Sub_SEM M (used,unused) m UNION
            set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))) SUBSUMES
            Sub_SEM M (used,unused) m UNION
            {HD (SND (given_sem M m (used,unused)))} UNION
            set_of_list
            (FIRSTN n (TL (SND (given_sem M m (used,unused))))) [79]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV
  [AC UNION_ACI (parse_term "s UNION t UNION u = t UNION u UNION s")]),4,3,9,17,21,78;
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            (Sub_SEM M (used,unused) m UNION
             set_of_list (FIRSTN n (SND (given_sem M m (used,unused))))) SUBSUMES
            Sub_SEM M (used,unused) m UNION
            HD (SND (given_sem M m (used,unused))) INSERT
            set_of_list
            (FIRSTN n (TL (SND (given_sem M m (used,unused))))) [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let lemma = prove ((parse_term \"x INSERT s = {x} UNION s\"), (SET_TAC [])) in\nONCE_REWRITE_TAC [lemma]"),4,3,9,17,21,79;
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            (Sub_SEM M (used,unused) m UNION
             set_of_list (FIRSTN n (SND (given_sem M m (used,unused))))) SUBSUMES
            Sub_SEM M (used,unused) m UNION
            set_of_list
            (CONS (HD (SND (given_sem M m (used,unused))))
            (FIRSTN n (TL (SND (given_sem M m (used,unused)))))) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [set_of_list]),4,3,9,17,21,80;
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            Sub_SEM M (used,unused) (m + n) SUBSUMES
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            (Sub_SEM M (used,unused) m UNION
             set_of_list (FIRSTN n (SND (given_sem M m (used,unused))))) /\
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            (Sub_SEM M (used,unused) m UNION
             set_of_list (FIRSTN n (SND (given_sem M m (used,unused))))) SUBSUMES
            Sub_SEM M (used,unused) m UNION
            set_of_list
            (CONS (HD (SND (given_sem M m (used,unused))))
            (FIRSTN n (TL (SND (given_sem M m (used,unused)))))) [82]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,17,21,34,81;
            (!c.
                 c IN
                 HD (SND (given_sem M (m + n) (used,unused))) INSERT
                 Sub_SEM M (used,unused) (m + n)
                 ==> clause c) /\
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            Sub_SEM M (used,unused) (m + n) SUBSUMES
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            (Sub_SEM M (used,unused) m UNION
             set_of_list (FIRSTN n (SND (given_sem M m (used,unused))))) /\
            HD (SND (given_sem M (m + n) (used,unused))) INSERT
            (Sub_SEM M (used,unused) m UNION
             set_of_list (FIRSTN n (SND (given_sem M m (used,unused))))) SUBSUMES
            Sub_SEM M (used,unused) m UNION
            set_of_list
            (CONS (HD (SND (given_sem M m (used,unused))))
            (FIRSTN n (TL (SND (given_sem M m (used,unused)))))) [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,17,21,31,82;
            ?t.
                (!c.
                     c IN
                     HD (SND (given_sem M (m + n) (used,unused))) INSERT
                     Sub_SEM M (used,unused) (m + n)
                     ==> clause c) /\
                HD (SND (given_sem M (m + n) (used,unused))) INSERT
                Sub_SEM M (used,unused) (m + n) SUBSUMES
                t /\
                t SUBSUMES
                Sub_SEM M (used,unused) m UNION
                set_of_list
                (CONS (HD (SND (given_sem M m (used,unused))))
                (FIRSTN n (TL (SND (given_sem M m (used,unused)))))) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "HD(SND (given_sem M (m + n) (used,unused))) INSERT\n    (Sub_SEM M (used,unused) m UNION\n     set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))))")),4,3,9,17,21,83;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSUMES_TRANS),4,3,9,17,21,84;
          HD (SND (given_sem M (m + n) (used,unused))) INSERT
          Sub_SEM M (used,unused) (m + n) SUBSUMES
          Sub_SEM M (used,unused) m UNION
          set_of_list
          (if SND (given_sem M m (used,unused)) = []
           then []
           else CONS (HD (SND (given_sem M m (used,unused))))
                (FIRSTN n (TL (SND (given_sem M m (used,unused)))))) [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,9,17,18,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FIRSTN]),4,3,9,17,85;
        (if SND (given_sem M (m + n) (used,unused)) = []
         then Sub_SEM M (used,unused) (m + n)
         else HD (SND (given_sem M (m + n) (used,unused))) INSERT
              Sub_SEM M (used,unused) (m + n)) SUBSUMES
        Sub_SEM M (used,unused) m UNION
        set_of_list
        (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,3,9,10,16;
        Sub_SEM M (used,unused) (SUC (m + n)) SUBSUMES
        Sub_SEM M (used,unused) m UNION
        set_of_list
        (FIRSTN (SUC n) (SND (given_sem M m (used,unused)))) [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Sub_SEM]),4,3,9,86;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,3,9,87;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,7,8;
    (!m n.
    Sub_SEM M (used,unused) (m + n) SUBSUMES
    Sub_SEM M (used,unused) m UNION
    set_of_list (FIRSTN n (SND (given_sem M m (used,unused)))))
    ==> (!n.
    Sub_SEM M (used,unused)
    (n + LENGTH (SND (given_sem M n (used,unused)))) SUBSUMES
    Sub_SEM M (used,unused) n UNION Unused_SEM M (used,unused) n) [88]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_REFL; FIRSTN_TRIVIAL; Unused_SEM]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!m n. Sub_SEM M (used,unused) (m + n) SUBSUMES\n          Sub_SEM M (used,unused) m UNION\n          set_of_list(FIRSTN n (SND(given_sem M m (used,unused))))")
  MP_TAC),4,3,5,88;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Separation into levels.                                                   *)
(* ------------------------------------------------------------------------- *)

let break_sem = new_recursive_definition num_RECURSION
  `(break_sem M init 0 = LENGTH(SND(given_sem M 0 init))) /\
   (break_sem M init (SUC n) =
        break_sem M init n +
        LENGTH(SND(given_sem M (break_sem M init n) init)))`;;

let level_sem = new_definition
  `level_sem M init n = Sub_SEM M init (break_sem M init n)`;;

let LEVEL_0 = Miz3_inline.prove
 (`!used unused.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c)
        ==> level_sem M (used,unused) 0 SUBSUMES set_of_list(unused)`,
  ("@binding:Logic/givensem.ml:751:4:LEVEL_0:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall used unused.
    (forall c. MEM c used ==> clause c) /\
    (forall c. MEM c unused ==> clause c)
    ==> level_sem M (used,unused) 0 SUBSUMES set_of_list unused
proof
  let used unused be (form->bool)list;
  assume (forall c. MEM c used ==> clause c) /\
  (forall c. MEM c unused ==> clause c) [hyp];
  forall n.
      Sub_SEM M (used,unused)
      (n + LENGTH (SND (given_sem M n (used,unused)))) SUBSUMES
      Sub_SEM M (used,unused) n UNION Unused_SEM M (used,unused) n [fact] by MATCH_MP SUB_SUBSUMES_UNUSED, hyp;
  Sub_SEM M (used,unused)
  (0 + LENGTH (SND (given_sem M 0 (used,unused)))) SUBSUMES
  Sub_SEM M (used,unused) 0 UNION Unused_SEM M (used,unused) 0
  ==> level_sem M (used,unused) 0 SUBSUMES set_of_list unused [sufficient2] by REWRITE_TAC [ADD_CLAUSES; Sub_SEM; UNION_EMPTY; Unused_SEM; given_sem; level_sem; break_sem];
  (forall n.
       Sub_SEM M (used,unused)
       (n + LENGTH (SND (given_sem M n (used,unused)))) SUBSUMES
       Sub_SEM M (used,unused) n UNION Unused_SEM M (used,unused) n)
  ==> level_sem M (used,unused) 0 SUBSUMES set_of_list unused [sufficient] by DISCH_THEN ((o) MP_TAC (SPEC `0`)), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let LEVEL_STEP = Miz3_inline.prove
 (`!used unused.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c)
        ==> !n. level_sem M (used,unused) (SUC n) SUBSUMES
                allntresolvents_sem M (level_sem M (used,unused) (n))
                                (set_of_list(used) UNION
                                 level_sem M (used,unused) (n))`,
  ("@binding:Logic/givensem.ml:762:4:LEVEL_STEP:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall used unused.
    (forall c. MEM c used ==> clause c) /\
    (forall c. MEM c unused ==> clause c)
    ==> (forall n.
             level_sem M (used,unused) (SUC n) SUBSUMES
             allntresolvents_sem M (level_sem M (used,unused) n)
             (set_of_list used UNION level_sem M (used,unused) n))
proof
  let used unused be (form->bool)list;
  assume (forall c. MEM c used ==> clause c) /\
  (forall c. MEM c unused ==> clause c) [hyp];
  let n be num;
  exists t.
      (forall c. c IN level_sem M (used,unused) (SUC n) ==> clause c) /\
      level_sem M (used,unused) (SUC n) SUBSUMES t /\
      t SUBSUMES
      allntresolvents_sem M (level_sem M (used,unused) n)
      (set_of_list used UNION level_sem M (used,unused) n) [sufficient]
  proof
    take Sub_SEM M (used,unused) (break_sem M (used,unused) n) UNION
    Unused_SEM M (used,unused) (break_sem M (used,unused) n);
    forall c.
        c IN Sub_SEM M (used,unused) (break_sem M (used,unused) (SUC n))
        ==> clause c [branch] by ASM_MESON_TAC [GIVEN_INVARIANT], hyp;
    Sub_SEM M (used,unused) (break_sem M (used,unused) (SUC n)) SUBSUMES
    Sub_SEM M (used,unused) (break_sem M (used,unused) n) UNION
    Unused_SEM M (used,unused) (break_sem M (used,unused) n) [branch2] by (REWRITE_TAC [break_sem] THEN ASM_SIMP_TAC [SUB_SUBSUMES_UNUSED]), hyp;
    Sub_SEM M (used,unused) (break_sem M (used,unused) n) UNION
    Unused_SEM M (used,unused) (break_sem M (used,unused) n) SUBSUMES
    allntresolvents_sem M
    (Sub_SEM M (used,unused) (break_sem M (used,unused) n))
    (set_of_list used UNION
     Sub_SEM M (used,unused) (break_sem M (used,unused) n)) [branch3] by ASM_MESON_TAC [GIVEN_INVARIANT], hyp;
    (forall c.
         c IN Sub_SEM M (used,unused) (break_sem M (used,unused) (SUC n))
         ==> clause c) /\
    Sub_SEM M (used,unused) (break_sem M (used,unused) (SUC n)) SUBSUMES
    Sub_SEM M (used,unused) (break_sem M (used,unused) n) UNION
    Unused_SEM M (used,unused) (break_sem M (used,unused) n) /\
    Sub_SEM M (used,unused) (break_sem M (used,unused) n) UNION
    Unused_SEM M (used,unused) (break_sem M (used,unused) n) SUBSUMES
    allntresolvents_sem M
    (Sub_SEM M (used,unused) (break_sem M (used,unused) n))
    (set_of_list used UNION
     Sub_SEM M (used,unused) (break_sem M (used,unused) n)) [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
  qed by REWRITE_TAC [level_sem], sufficient2;
qed by MATCH_MP_TAC SUBSUMES_TRANS, sufficient;
|miz}));;

let level_CLAUSE = Miz3_inline.prove
 (`!used unused.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c)
        ==> !n c. c IN (level_sem M (used,unused) n) ==> clause c`,
  ("@binding:Logic/givensem.ml:783:4:level_CLAUSE:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!(used:(form->bool)list) (unused:(form->bool)list).
    (!(c:form->bool).
         (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
         (used:(form->bool)list)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (!(c:form->bool).
         (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
         (unused:(form->bool)list)
         ==> (clause:(form->bool)->bool) (c:form->bool))
    ==> (!(n:num) (c:form->bool).
             (c:form->bool) IN
             (level_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
             (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             ((used:(form->bool)list),(unused:(form->bool)list))
             (n:num)
             ==> (clause:(form->bool)->bool) (c:form->bool)) [1]
proof
  !(used:(form->bool)list) (unused:(form->bool)list).
      (!(c:form->bool).
           (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
           (used:(form->bool)list)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(c:form->bool).
           (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
           (unused:(form->bool)list)
           ==> (clause:(form->bool)->bool) (c:form->bool))
      ==> (!(n:num) (c:form->bool).
               (c:form->bool) IN
               (Sub_SEM:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
               (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               ((used:(form->bool)list),(unused:(form->bool)list))
               ((break_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->num)
                (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                ((used:(form->bool)list),(unused:(form->bool)list))
               (n:num))
               ==> (clause:(form->bool)->bool) (c:form->bool)) [2]
    by MESON_TAC [GIVEN_INVARIANT];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [level_sem]),2;
|miz}));;

let BREAK_MONO = Miz3_inline.prove
 (`!init m n. m <= n ==> break_sem M init m <= break_sem M init n`,
  ("@binding:Logic/givensem.ml:790:4:BREAK_MONO:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!init m n. m <= n ==> break_sem M init m <= break_sem M init n [1]
proof
  !init m d. break_sem M init m <= break_sem M init (m + d) [2]
  proof
    let init be (form->bool)list#(form->bool)list;
    !m d. break_sem M init m <= break_sem M init (m + d) [3]
    proof
      let m be num;
      break_sem M init m <= break_sem M init (m + 0) [4]
        by REWRITE_TAC [ADD_CLAUSES; break_sem; LE_REFL];
      !d.
          break_sem M init m <= break_sem M init (m + d)
          ==> break_sem M init m <= break_sem M init (m + SUC d) [5]
      proof
        let d be num;
        assume break_sem M init m <= break_sem M init (m + d) [6];
        break_sem M init m <=
        break_sem M init (m + d) +
        LENGTH (SND (given_sem M (break_sem M init (m + d)) init)) [7]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LE_TRANS; LE_ADD]),6;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; break_sem; LE_REFL]),6,7;
    qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!init m d. break_sem M init m <= break_sem M init (m + d)")
  (fun th -> MESON_TAC [th; LE_EXISTS])),2;
|miz}));;

let level_MONO_SUBSET = Miz3_inline.prove
 (`!used unused.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c)
        ==> !m n. m <= n
                  ==> level_sem M (used,unused) m SUBSET level_sem M (used,unused) n`,
  ("@binding:Logic/givensem.ml:798:4:level_MONO_SUBSET:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!(used:(form->bool)list) (unused:(form->bool)list).
    (!(c:form->bool).
         (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
         (used:(form->bool)list)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (!(c:form->bool).
         (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
         (unused:(form->bool)list)
         ==> (clause:(form->bool)->bool) (c:form->bool))
    ==> (!(m:num) (n:num).
             (m:num) <= (n:num)
             ==> (level_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
                 (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                 ((used:(form->bool)list),(unused:(form->bool)list))
                 (m:num) SUBSET
                 (level_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
                 (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                 ((used:(form->bool)list),(unused:(form->bool)list))
                 (n:num)) [1]
proof
  !(used:(form->bool)list) (unused:(form->bool)list).
      (!(c:form->bool).
           (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
           (used:(form->bool)list)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(c:form->bool).
           (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
           (unused:(form->bool)list)
           ==> (clause:(form->bool)->bool) (c:form->bool))
      ==> (!(m:num) (n:num).
               (m:num) <= (n:num)
               ==> (Sub_SEM:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
                   (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                   ((used:(form->bool)list),(unused:(form->bool)list))
                   ((break_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->num)
                    (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    ((used:(form->bool)list),(unused:(form->bool)list))
                   (m:num)) SUBSET
                   (Sub_SEM:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
                   (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                   ((used:(form->bool)list),(unused:(form->bool)list))
                   ((break_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->num)
                    (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    ((used:(form->bool)list),(unused:(form->bool)list))
                   (n:num))) [2]
    by MESON_TAC [SUB_MONO_SUBSET; BREAK_MONO];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [level_sem]),2;
|miz}));;

let level_MONO = Miz3_inline.prove
 (`!used unused.
        (!c. MEM c used ==> clause c) /\
        (!c. MEM c unused ==> clause c)
        ==> !m n. m <= n
                  ==> level_sem M (used,unused) n SUBSUMES level_sem M (used,unused) m`,
  ("@binding:Logic/givensem.ml:806:4:level_MONO:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!(used:(form->bool)list) (unused:(form->bool)list).
    (!(c:form->bool).
         (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
         (used:(form->bool)list)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (!(c:form->bool).
         (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
         (unused:(form->bool)list)
         ==> (clause:(form->bool)->bool) (c:form->bool))
    ==> (!(m:num) (n:num).
             (m:num) <= (n:num)
             ==> (level_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
                 (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                 ((used:(form->bool)list),(unused:(form->bool)list))
                 (n:num) SUBSUMES
                 (level_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
                 (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                 ((used:(form->bool)list),(unused:(form->bool)list))
                 (m:num)) [1]
proof
  !(used:(form->bool)list) (unused:(form->bool)list).
      (!(c:form->bool).
           (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
           (used:(form->bool)list)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(c:form->bool).
           (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
           (unused:(form->bool)list)
           ==> (clause:(form->bool)->bool) (c:form->bool))
      ==> (!(m:num) (n:num).
               (m:num) <= (n:num)
               ==> (Sub_SEM:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
                   (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                   ((used:(form->bool)list),(unused:(form->bool)list))
                   ((break_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->num)
                    (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    ((used:(form->bool)list),(unused:(form->bool)list))
                   (n:num)) SUBSUMES
                   (Sub_SEM:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
                   (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                   ((used:(form->bool)list),(unused:(form->bool)list))
                   ((break_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->num)
                    (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    ((used:(form->bool)list),(unused:(form->bool)list))
                   (m:num))) [2] by MESON_TAC [SUB_MONO; BREAK_MONO];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [level_sem]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show how subsumption propagates through resolvents_sem.                    *)
(* ------------------------------------------------------------------------- *)

let ISARESOLVENT_SEM_SUBSUME_L = Miz3_inline.prove
 (`!p p' q r.
        clause p /\ clause p' /\ clause q /\
        p' subsumes p /\ isaresolvent_sem M r (p,q)
        ==> p' subsumes r \/
            ?r'. isaresolvent_sem M r' (p',q) /\ r' subsumes r`,
  ("@binding:Logic/givensem.ml:818:4:ISARESOLVENT_SEM_SUBSUME_L:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall p p' q r.
    clause p /\
    clause p' /\
    clause q /\
    p' subsumes p /\
    isaresolvent_sem M r (p,q)
    ==> p' subsumes r \/
        (exists r'. isaresolvent_sem M r' (p',q) /\ r' subsumes r)
proof
  now [first]
    let p p' q r be form->bool;
    assume clause p [hyp];
    assume clause p' [hyp2];
    assume clause q [hyp3];
    assume p' subsumes p [hyp4];
    assume isaresolvent r (p,q) [hyp5];
    assume ~(forall v. holds M v (interp p)) [hyp6];
    thus p' subsumes r \/
    (exists r'.
         (isaresolvent r' (p',q) /\
          (~(forall v. holds M v (interp p')) \/
           ~(forall v. holds M v (interp q)))) /\
         r' subsumes r) by ASM_MESON_TAC [HOLDS_INTERP_SUBSUME; ISARESOLVENT_SUBSUME_L], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
  end;
  now [second]
    let p p' q r be form->bool;
    assume clause p [hyp7];
    assume clause p' [hyp8];
    assume clause q [hyp9];
    assume p' subsumes p [hyp10];
    assume isaresolvent r (p,q) [hyp11];
    assume ~(forall v. holds M v (interp q)) [hyp12];
    thus p' subsumes r \/
    (exists r'.
         (isaresolvent r' (p',q) /\
          (~(forall v. holds M v (interp p')) \/
           ~(forall v. holds M v (interp q)))) /\
         r' subsumes r) by ASM_MESON_TAC [HOLDS_INTERP_SUBSUME; ISARESOLVENT_SUBSUME_L], hyp7, hyp8, hyp9, hyp10, hyp11, hyp12;
  end;
  forall p p' q r.
      clause p /\
      clause p' /\
      clause q /\
      p' subsumes p /\
      isaresolvent r (p,q) /\
      (~(forall v. holds M v (interp p)) \/
       ~(forall v. holds M v (interp q)))
      ==> p' subsumes r \/
          (exists r'.
               (isaresolvent r' (p',q) /\
                (~(forall v. holds M v (interp p')) \/
                 ~(forall v. holds M v (interp q)))) /\
               r' subsumes r) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [isaresolvent_sem], sufficient;
|miz}));;

let ISARESOLVENT_SEM_SUBSUME_R = Miz3_inline.prove
 (`!p q q' r.
        clause p /\ clause q /\ clause q' /\
        q' subsumes q /\ isaresolvent_sem M r (p,q)
        ==> q' subsumes r \/
            ?r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r`,
  ("@binding:Logic/givensem.ml:827:4:ISARESOLVENT_SEM_SUBSUME_R:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall p q q' r.
    clause p /\
    clause q /\
    clause q' /\
    q' subsumes q /\
    isaresolvent_sem M r (p,q)
    ==> q' subsumes r \/
        (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r)
proof
  let p q q' r be form->bool;
  assume clause p /\
  clause q /\
  clause q' /\
  q' subsumes q /\
  isaresolvent_sem M r (p,q) [hyp];
  now [sufficient3]
    let r' be form->bool;
    assume isaresolvent_sem M r' (q,p) [hyp2];
    assume r' subsumes r [hyp3];
    thus q' subsumes r \/
    (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r)
    proof
      now [first]
        assume q' subsumes r' [hyp4];
        thus q' subsumes r \/
        (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r)
        proof
          exists cl2. clause q' /\ q' subsumes cl2 /\ cl2 subsumes r [sufficient7]
          proof
            take r';
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4;
          q' subsumes r [sufficient6] by MATCH_MP_TAC subsumes_TRANS, sufficient7;
        qed by DISJ1_TAC, hyp, hyp2, hyp3, hyp4, sufficient6;
      end;
      (exists r''. isaresolvent_sem M r'' (q',p) /\ r'' subsumes r')
      ==> q' subsumes r \/
          (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r) [second]
      proof
        now [sufficient8]
          let r'' be form->bool;
          assume isaresolvent_sem M r'' (q',p) [hyp5];
          assume r'' subsumes r' [hyp6];
          thus q' subsumes r \/
          (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r)
          proof
            (clause p /\ clause q' /\ isaresolvent_sem M r'' (q',p)
             ==> (exists cl'. isaresolvent_sem M cl' (p,q') /\ cl' subsumes r''))
            ==> (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r) [sufficient10] by (ASM_REWRITE_TAC [] THEN ASM MESON_TAC [ISARESOLVENT_SEM_CLAUSE; subsumes_TRANS]), hyp, hyp2, hyp3, hyp5, hyp6;
            exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r [sufficient9] by MP_TAC
              (SPECL
                 [`p:form->bool`;
                 `q':form->bool`;
                 `r'':form->bool`] ISARESOLVENT_SEM_SYM), hyp, hyp2, hyp3, hyp5, hyp6, sufficient10;
          qed by DISJ2_TAC, hyp, hyp2, hyp3, hyp5, hyp6, sufficient9;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `r'':form->bool` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, sufficient8;
      q' subsumes r' \/
      (exists r''. isaresolvent_sem M r'' (q',p) /\ r'' subsumes r')
      ==> q' subsumes r \/
          (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r) [sufficient5] by DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC), hyp, hyp2, hyp3, first, second;
      (clause q /\
       clause q' /\
       clause p /\
       q' subsumes q /\
       isaresolvent_sem M r' (q,p)
       ==> q' subsumes r' \/
           (exists r''. isaresolvent_sem M r'' (q',p) /\ r'' subsumes r'))
      ==> q' subsumes r \/
          (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r) [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient5;
    qed by MP_TAC
      (SPECL
         [`q:form->bool`;
         `q':form->bool`;
         `p:form->bool`;
         `r':form->bool`] ISARESOLVENT_SEM_SUBSUME_L), hyp, hyp2, hyp3, sufficient4;
  end;
  (exists cl'. isaresolvent_sem M cl' (q,p) /\ cl' subsumes r)
  ==> q' subsumes r \/
      (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `r':form->bool` STRIP_ASSUME_TAC), hyp, sufficient3;
  (clause q /\ clause p /\ isaresolvent_sem M r (p,q)
   ==> (exists cl'. isaresolvent_sem M cl' (q,p) /\ cl' subsumes r))
  ==> q' subsumes r \/
      (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`q:form->bool`;
     `p:form->bool`;
     `r:form->bool`] ISARESOLVENT_SEM_SYM), hyp, sufficient;
|miz}));;

let ISARESOLVENT_SEM_SUBSUME = Miz3_inline.prove
 (`!p p' q q' r.
        clause p /\ clause p' /\ clause q /\ clause q' /\
        p' subsumes p /\ q' subsumes q /\ isaresolvent_sem M r (p,q)
        ==> p' subsumes r \/ q' subsumes r \/
            ?r'. isaresolvent_sem M r' (p',q') /\ r' subsumes r`,
  ("@binding:Logic/givensem.ml:851:4:ISARESOLVENT_SEM_SUBSUME:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall p p' q q' r.
    clause p /\
    clause p' /\
    clause q /\
    clause q' /\
    p' subsumes p /\
    q' subsumes q /\
    isaresolvent_sem M r (p,q)
    ==> p' subsumes r \/
        q' subsumes r \/
        (exists r'. isaresolvent_sem M r' (p',q') /\ r' subsumes r)
proof
  let p p' q q' r be form->bool;
  assume clause p /\
  clause p' /\
  clause q /\
  clause q' /\
  p' subsumes p /\
  q' subsumes q /\
  isaresolvent_sem M r (p,q) [hyp];
  now [first]
    assume q' subsumes r [hyp2];
    thus p' subsumes r \/
    q' subsumes r \/
    (exists r'. isaresolvent_sem M r' (p',q') /\ r' subsumes r) by ASM_REWRITE_TAC [], hyp, hyp2;
  end;
  (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r)
  ==> p' subsumes r \/
      q' subsumes r \/
      (exists r'. isaresolvent_sem M r' (p',q') /\ r' subsumes r) [second]
  proof
    now [sufficient3]
      let r' be form->bool;
      assume isaresolvent_sem M r' (p,q') [hyp3];
      assume r' subsumes r [hyp4];
      thus p' subsumes r \/
      q' subsumes r \/
      (exists r'. isaresolvent_sem M r' (p',q') /\ r' subsumes r)
      proof
        (clause p /\
         clause p' /\
         clause q' /\
         p' subsumes p /\
         isaresolvent_sem M r' (p,q')
         ==> p' subsumes r' \/
             (exists r''. isaresolvent_sem M r'' (p',q') /\ r'' subsumes r'))
        ==> p' subsumes r \/
            q' subsumes r \/
            (exists r'. isaresolvent_sem M r' (p',q') /\ r' subsumes r) [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [subsumes_TRANS; ISARESOLVENT_SEM_CLAUSE]), hyp, hyp3, hyp4;
      qed by MP_TAC
        (SPECL
           [`p:form->bool`;
           `p':form->bool`;
           `q':form->bool`;
           `r':form->bool`] ISARESOLVENT_SEM_SUBSUME_L), hyp, hyp3, hyp4, sufficient4;
    end;
  qed by DISCH_THEN (X_CHOOSE_THEN `r':form->bool` STRIP_ASSUME_TAC), hyp, sufficient3;
  q' subsumes r \/
  (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r)
  ==> p' subsumes r \/
      q' subsumes r \/
      (exists r'. isaresolvent_sem M r' (p',q') /\ r' subsumes r) [sufficient2] by DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC), hyp, first, second;
  (clause p /\
   clause q /\
   clause q' /\
   q' subsumes q /\
   isaresolvent_sem M r (p,q)
   ==> q' subsumes r \/
       (exists r'. isaresolvent_sem M r' (p,q') /\ r' subsumes r))
  ==> p' subsumes r \/
      q' subsumes r \/
      (exists r'. isaresolvent_sem M r' (p',q') /\ r' subsumes r) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`p:form->bool`;
     `q:form->bool`;
     `q':form->bool`;
     `r:form->bool`] ISARESOLVENT_SEM_SUBSUME_R), hyp, sufficient;
|miz}));;

let ALLRESOLVENTS_SEM_SUBSUME_L = Miz3_inline.prove
 (`!s t u.
      (!c. c IN s ==> clause c) /\
      (!c. c IN t ==> clause c) /\
      (!c. c IN u ==> clause c) /\
      s SUBSUMES t
      ==> (s UNION (allresolvents_sem M s u)) SUBSUMES
          (allresolvents_sem M t u)`,
  ("@binding:Logic/givensem.ml:870:4:ALLRESOLVENTS_SEM_SUBSUME_L:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!(s:(form->bool)->bool) (t:(form->bool)->bool) (u:(form->bool)->bool).
    (!(c:form->bool).
         (c:form->bool) IN (s:(form->bool)->bool)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (!(c:form->bool).
         (c:form->bool) IN (t:(form->bool)->bool)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (!(c:form->bool).
         (c:form->bool) IN (u:(form->bool)->bool)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (s:(form->bool)->bool) SUBSUMES (t:(form->bool)->bool)
    ==> (s:(form->bool)->bool) UNION
        (allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
        (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
        (s:(form->bool)->bool)
        (u:(form->bool)->bool) SUBSUMES
        (allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
        (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
        (t:(form->bool)->bool)
        (u:(form->bool)->bool) [1]
proof
  !(s:(form->bool)->bool) (t:(form->bool)->bool) (u:(form->bool)->bool).
      (!(c:form->bool).
           (c:form->bool) IN (s:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(c:form->bool).
           (c:form->bool) IN (t:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(c:form->bool).
           (c:form->bool) IN (u:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(cl':form->bool).
           (cl':form->bool) IN (t:(form->bool)->bool)
           ==> (?(cl:form->bool).
                    (cl:form->bool) IN (s:(form->bool)->bool) /\
                    (cl:form->bool) subsumes (cl':form->bool)))
      ==> (!(cl':form->bool).
               (?(c1:form->bool) (c2:form->bool).
                    (c1:form->bool) IN (t:(form->bool)->bool) /\
                    (c2:form->bool) IN (u:(form->bool)->bool) /\
                    (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
                    (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    (cl':form->bool)
                    ((c1:form->bool),(c2:form->bool)))
               ==> (?(cl:form->bool).
                        ((cl:form->bool) IN (s:(form->bool)->bool) \/
                         (?(c1:form->bool) (c2:form->bool).
                              (c1:form->bool) IN (s:(form->bool)->bool) /\
                              (c2:form->bool) IN (u:(form->bool)->bool) /\
                              (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
                              (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                              (cl:form->bool)
                              ((c1:form->bool),(c2:form->bool)))) /\
                        (cl:form->bool) subsumes (cl':form->bool))) [2]
    by MESON_TAC [ISARESOLVENT_SEM_SUBSUME_L; subsumes_REFL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSUMES; IN_UNION; allresolvents_sem; IN_ELIM_THM]),2;
|miz}));;

let ALLRESOLVENTS_SEM_SUBSUME_R = Miz3_inline.prove
 (`!s t u.
      (!c. c IN s ==> clause c) /\
      (!c. c IN t ==> clause c) /\
      (!c. c IN u ==> clause c) /\
      t SUBSUMES u
      ==> (t UNION (allresolvents_sem M s t)) SUBSUMES
          (allresolvents_sem M s u)`,
  ("@binding:Logic/givensem.ml:881:4:ALLRESOLVENTS_SEM_SUBSUME_R:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!(s:(form->bool)->bool) (t:(form->bool)->bool) (u:(form->bool)->bool).
    (!(c:form->bool).
         (c:form->bool) IN (s:(form->bool)->bool)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (!(c:form->bool).
         (c:form->bool) IN (t:(form->bool)->bool)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (!(c:form->bool).
         (c:form->bool) IN (u:(form->bool)->bool)
         ==> (clause:(form->bool)->bool) (c:form->bool)) /\
    (t:(form->bool)->bool) SUBSUMES (u:(form->bool)->bool)
    ==> (t:(form->bool)->bool) UNION
        (allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
        (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
        (s:(form->bool)->bool)
        (t:(form->bool)->bool) SUBSUMES
        (allresolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->((form->bool)->bool)->((form->bool)->bool)->(form->bool)->bool)
        (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
        (s:(form->bool)->bool)
        (u:(form->bool)->bool) [1]
proof
  !(s:(form->bool)->bool) (t:(form->bool)->bool) (u:(form->bool)->bool).
      (!(c:form->bool).
           (c:form->bool) IN (s:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(c:form->bool).
           (c:form->bool) IN (t:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(c:form->bool).
           (c:form->bool) IN (u:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (c:form->bool)) /\
      (!(cl':form->bool).
           (cl':form->bool) IN (u:(form->bool)->bool)
           ==> (?(cl:form->bool).
                    (cl:form->bool) IN (t:(form->bool)->bool) /\
                    (cl:form->bool) subsumes (cl':form->bool)))
      ==> (!(cl':form->bool).
               (?(c1:form->bool) (c2:form->bool).
                    (c1:form->bool) IN (s:(form->bool)->bool) /\
                    (c2:form->bool) IN (u:(form->bool)->bool) /\
                    (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
                    (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    (cl':form->bool)
                    ((c1:form->bool),(c2:form->bool)))
               ==> (?(cl:form->bool).
                        ((cl:form->bool) IN (t:(form->bool)->bool) \/
                         (?(c1:form->bool) (c2:form->bool).
                              (c1:form->bool) IN (s:(form->bool)->bool) /\
                              (c2:form->bool) IN (t:(form->bool)->bool) /\
                              (isaresolvent_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)#(form->bool)->bool)
                              (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                              (cl:form->bool)
                              ((c1:form->bool),(c2:form->bool)))) /\
                        (cl:form->bool) subsumes (cl':form->bool))) [2]
    by MESON_TAC [ISARESOLVENT_SEM_SUBSUME_R; subsumes_REFL];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSUMES; IN_UNION; allresolvents_sem; IN_ELIM_THM]),2;
|miz}));;

let ALLRESOLVENTS_SEM_SUBSUME = Miz3_inline.prove
 (`!s t s' t'.
      (!c. c IN s ==> clause c) /\
      (!c. c IN s' ==> clause c) /\
      (!c. c IN t ==> clause c) /\
      (!c. c IN t' ==> clause c) /\
      s SUBSUMES s' /\ t SUBSUMES t'
      ==> (s UNION t UNION (allresolvents_sem M s t)) SUBSUMES
          (allresolvents_sem M s' t')`,
  ("@binding:Logic/givensem.ml:892:4:ALLRESOLVENTS_SEM_SUBSUME:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall s t s' t'.
    (forall c. c IN s ==> clause c) /\
    (forall c. c IN s' ==> clause c) /\
    (forall c. c IN t ==> clause c) /\
    (forall c. c IN t' ==> clause c) /\
    s SUBSUMES s' /\
    t SUBSUMES t'
    ==> s UNION t UNION allresolvents_sem M s t SUBSUMES
        allresolvents_sem M s' t'
proof
  let s t s' t' be (form->bool)->bool;
  assume (forall c. c IN s ==> clause c) /\
  (forall c. c IN s' ==> clause c) /\
  (forall c. c IN t ==> clause c) /\
  (forall c. c IN t' ==> clause c) /\
  s SUBSUMES s' /\
  t SUBSUMES t' [hyp];
  exists t''.
      (forall c.
           c IN s UNION t UNION allresolvents_sem M s t ==> clause c) /\
      s UNION t UNION allresolvents_sem M s t SUBSUMES t'' /\
      t'' SUBSUMES allresolvents_sem M s' t' [sufficient]
  proof
    take s UNION allresolvents_sem M s t';
    forall c. c IN s \/ c IN t \/ c IN allresolvents_sem M s t ==> clause c [sufficient2] by ASM_MESON_TAC [ALLRESOLVENTS_SEM_CLAUSE], hyp;
  qed by ASM_SIMP_TAC
    [ALLRESOLVENTS_SEM_SUBSUME_L;
    ALLRESOLVENTS_SEM_SUBSUME_R;
    SUBSUMES_UNION;
    SUBSUMES_REFL;
    IN_UNION], hyp, sufficient2;
qed by MATCH_MP_TAC SUBSUMES_TRANS, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show how the tautology elimination doesn't hurt us.                       *)
(* ------------------------------------------------------------------------- *)

let ISARESOLVENT_SEM_TAUTOLOGY_L = Miz3_inline.prove
 (`!p q r.
      clause p /\ clause q /\
      tautologous(p) /\ isaresolvent_sem M r (p,q)
      ==> tautologous(r) \/ q subsumes r`,
  ("@binding:Logic/givensem.ml:912:4:ISARESOLVENT_SEM_TAUTOLOGY_L:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall p q r.
    clause p /\ clause q /\ tautologous p /\ isaresolvent_sem M r (p,q)
    ==> tautologous r \/ q subsumes r by MESON_TAC [isaresolvent_sem; ISARESOLVENT_TAUTOLOGY_L];
|miz}));;

let TAUTOLOGOUS_SUBSUMES = Miz3_inline.prove
 (`!p q. p subsumes q /\ tautologous(p) ==> tautologous(q)`,
  ("@binding:Logic/givensem.ml:919:4:TAUTOLOGOUS_SUBSUMES:0", {miz|forall p q. p subsumes q /\ tautologous p ==> tautologous q by MESON_TAC [subsumes; tautologous; SUBSET; TAUTOLOGOUS_INSTANCE];
|miz}));;

let ISARESOLVENT_SEM_TAUTOLOGY_R = Miz3_inline.prove
 (`!p q r.
      clause p /\ clause q /\
      tautologous(p) /\ isaresolvent_sem M r (q,p)
      ==> tautologous(r) \/ q subsumes r`,
  ("@binding:Logic/givensem.ml:923:4:ISARESOLVENT_SEM_TAUTOLOGY_R:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
forall p q r.
    clause p /\ clause q /\ tautologous p /\ isaresolvent_sem M r (q,p)
    ==> tautologous r \/ q subsumes r by MESON_TAC
  [ISARESOLVENT_SEM_SYM;
  ISARESOLVENT_SEM_TAUTOLOGY_L;
  subsumes_TRANS;
  TAUTOLOGOUS_SUBSUMES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that everything in the levels comes from initial unused or one of    *)
(* the new resolvents generated. Hence, unless it was in the initial unused, *)
(* it will be detected if we just scan the new resolvents each cycle.        *)
(* ------------------------------------------------------------------------- *)

let UNUSED_FROMNEW = Miz3_inline.prove
 (`!used unused c n.
        MEM c (SND(given_sem M n (used,unused)))
        ==> MEM c unused \/
            ?m. m < n /\
                MEM c (resolvents_sem M
                         (HD(SND(given_sem M m (used,unused))))
                         (CONS (HD(SND(given_sem M m (used,unused))))
                               (FST(given_sem M m (used,unused)))))`,
  ("@binding:Logic/givensem.ml:937:4:UNUSED_FROMNEW:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!used unused c n.
    MEM c (SND (given_sem M n (used,unused)))
    ==> MEM c unused \/
        (?m.
             m < n /\
             MEM c
             (resolvents_sem M (HD (SND (given_sem M m (used,unused))))
             (CONS (HD (SND (given_sem M m (used,unused))))
             (FST (given_sem M m (used,unused)))))) [1]
proof
  let used be (form->bool)list;
  !unused c n.
      MEM c (SND (given_sem M n (used,unused)))
      ==> MEM c unused \/
          (?m.
               m < n /\
               MEM c
               (resolvents_sem M
                (HD (SND (given_sem M m (used,unused))))
               (CONS (HD (SND (given_sem M m (used,unused))))
               (FST (given_sem M m (used,unused)))))) [2]
  proof
    let unused be (form->bool)list;
    !c n.
    MEM c (SND (given_sem M n (used,unused)))
    ==> MEM c unused \/
    (?m.
       m < n /\
       MEM c
       (resolvents_sem M (HD (SND (given_sem M m (used,unused))))
       (CONS (HD (SND (given_sem M m (used,unused))))
       (FST (given_sem M m (used,unused)))))) [3]
    proof
      let c be form->bool;
      MEM c (SND (given_sem M 0 (used,unused)))
      ==> MEM c unused \/
          (?m.
               m < 0 /\
               MEM c
               (resolvents_sem M
                (HD (SND (given_sem M m (used,unused))))
               (CONS (HD (SND (given_sem M m (used,unused))))
               (FST (given_sem M m (used,unused)))))) [4]
        by SIMP_TAC [given_sem];
      !n.
          (MEM c (SND (given_sem M n (used,unused)))
           ==> MEM c unused \/
               (?m.
                    m < n /\
                    MEM c
                    (resolvents_sem M
                     (HD (SND (given_sem M m (used,unused))))
                    (CONS (HD (SND (given_sem M m (used,unused))))
                    (FST (given_sem M m (used,unused)))))))
          ==> MEM c (SND (given_sem M (SUC n) (used,unused)))
          ==> MEM c unused \/
              (?m.
                   m < SUC n /\
                   MEM c
                   (resolvents_sem M
                    (HD (SND (given_sem M m (used,unused))))
                   (CONS (HD (SND (given_sem M m (used,unused))))
                   (FST (given_sem M m (used,unused)))))) [5]
      proof
        let n be num;
        assume MEM c (SND (given_sem M n (used,unused)))
               ==> MEM c unused \/
                   (?m.
                        m < n /\
                        MEM c
                        (resolvents_sem M
                         (HD (SND (given_sem M m (used,unused))))
                        (CONS (HD (SND (given_sem M m (used,unused))))
                        (FST (given_sem M m (used,unused)))))) [6];
        SND (given_sem M n (used,unused)) = []
        ==> MEM c
            (SND
            (FST (given_sem M n (used,unused)),
             SND (given_sem M n (used,unused))))
        ==> MEM c unused \/
            (?m.
                 m < SUC n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))))) [7]
        proof
          assume (SND (given_sem M n (used,unused)) = []) [8];
          MEM c (SND (given_sem M n (used,unused)))
          ==> MEM c unused \/
              (?m.
                   m < SUC n /\
                   MEM c
                   (resolvents_sem M
                    (HD (SND (given_sem M m (used,unused))))
                   (CONS (HD (SND (given_sem M m (used,unused))))
                   (FST (given_sem M m (used,unused)))))) [9]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "x < n ==> x < SUC n")]),6,8;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),6,8,9;
        ~(SND (given_sem M n (used,unused)) = [])
        ==> MEM c
            (SND
            (let new =
                 resolvents_sem M
                 (HD (SND (given_sem M n (used,unused))))
                 (CONS (HD (SND (given_sem M n (used,unused))))
                 (FST (given_sem M n (used,unused)))) in
             insert (HD (SND (given_sem M n (used,unused))))
             (FST (given_sem M n (used,unused))),
             ITLIST
             (incorporate (HD (SND (given_sem M n (used,unused)))))
             new
             (TL (SND (given_sem M n (used,unused))))))
        ==> MEM c unused \/
            (?m.
                 m < SUC n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))))) [10]
        proof
          assume ~(SND (given_sem M n (used,unused)) = []) [11];
          !new.
              resolvents_sem M (HD (SND (given_sem M n (used,unused))))
              (CONS (HD (SND (given_sem M n (used,unused))))
              (FST (given_sem M n (used,unused)))) =
              new
              ==> MEM c
                  (SND
                  (insert (HD (SND (given_sem M n (used,unused))))
                   (FST (given_sem M n (used,unused))),
                   ITLIST
                   (incorporate
                   (HD (SND (given_sem M n (used,unused)))))
                   new
                   (TL (SND (given_sem M n (used,unused))))))
              ==> MEM c unused \/
                  (?m.
                       m < SUC n /\
                       MEM c
                       (resolvents_sem M
                        (HD (SND (given_sem M m (used,unused))))
                       (CONS (HD (SND (given_sem M m (used,unused))))
                       (FST (given_sem M m (used,unused)))))) [12]
          proof
            let new be (form->bool)list;
            assume resolvents_sem M
                   (HD (SND (given_sem M n (used,unused))))
                   (CONS (HD (SND (given_sem M n (used,unused))))
                   (FST (given_sem M n (used,unused)))) =
                   new [13];
            MEM c new
            ==> MEM c unused \/
                (?m.
                     m < SUC n /\
                     MEM c
                     (resolvents_sem M
                      (HD (SND (given_sem M m (used,unused))))
                     (CONS (HD (SND (given_sem M m (used,unused))))
                     (FST (given_sem M m (used,unused)))))) [14]
            proof
              assume MEM c new [15];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LT]),6,11,13,15;
            MEM c (TL (SND (given_sem M n (used,unused))))
            ==> MEM c unused \/
                (?m.
                     m < SUC n /\
                     MEM c
                     (resolvents_sem M
                      (HD (SND (given_sem M m (used,unused))))
                     (CONS (HD (SND (given_sem M m (used,unused))))
                     (FST (given_sem M m (used,unused)))))) [16]
            proof
              assume MEM c (TL (SND (given_sem M n (used,unused)))) [17];
              ~(([] :(form->bool)list) = ([] :(form->bool)list))
              ==> MEM c (TL ([] :(form->bool)list))
              ==> MEM c ([] :(form->bool)list) [18]
                by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [MEM; TL]),6,13;
              !h t.
                  (~(t = []) ==> MEM c (TL t) ==> MEM c t)
                  ==> ~(CONS h t = [])
                  ==> MEM c (TL (CONS h t))
                  ==> MEM c (CONS h t) [19]
              proof
                let h be form->bool;
                let t be (form->bool)list;
                assume ~(t = []) ==> MEM c (TL t) ==> MEM c t [20];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [MEM; TL]),6,13,20;
              !l. ~(l = []) ==> MEM c (TL l) ==> MEM c l [21]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),6,13,18,19;
              ~(SND (given_sem M n (used,unused)) = [])
              ==> MEM c (TL (SND (given_sem M n (used,unused))))
              ==> MEM c (SND (given_sem M n (used,unused))) [22] by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC
  ((parse_term "SND (given_sem M n (used,unused))"),
    (parse_term "l:(form->bool)list"))),6,13,21;
              MEM c (TL (SND (given_sem M n (used,unused))))
              ==> MEM c (SND (given_sem M n (used,unused))) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(SND (given_sem M n (used,unused)) = [])")),6,11,13,22;
              MEM c (SND (given_sem M n (used,unused))) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM c (TL (SND (given_sem M n (used,unused))))")),6,11,13,17,23;
              MEM c unused \/
              (?m.
                   m < n /\
                   MEM c
                   (resolvents_sem M
                    (HD (SND (given_sem M m (used,unused))))
                   (CONS (HD (SND (given_sem M m (used,unused))))
                   (FST (given_sem M m (used,unused))))))
              ==> MEM c unused \/
                  (?m.
                       m < SUC n /\
                       MEM c
                       (resolvents_sem M
                        (HD (SND (given_sem M m (used,unused))))
                       (CONS (HD (SND (given_sem M m (used,unused))))
                       (FST (given_sem M m (used,unused)))))) [25]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [ARITH_RULE (parse_term "x < n ==> x < SUC n")]),6,11,13,17;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MEM c (SND (given_sem M n (used,unused)))")
  (fun th -> FIRST_ASSUM ((o) MP_TAC (C MATCH_MP th)))),6,11,13,17,24,25;
            MEM c new \/ MEM c (TL (SND (given_sem M n (used,unused))))
            ==> MEM c unused \/
                (?m.
                     m < SUC n /\
                     MEM c
                     (resolvents_sem M
                      (HD (SND (given_sem M m (used,unused))))
                     (CONS (HD (SND (given_sem M m (used,unused))))
                     (FST (given_sem M m (used,unused)))))) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),6,11,13,14,16;
            MEM c
            (ITLIST
             (incorporate (HD (SND (given_sem M n (used,unused)))))
             new
            (TL (SND (given_sem M n (used,unused)))))
            ==> MEM c unused \/
                (?m.
                     m < SUC n /\
                     MEM c
                     (resolvents_sem M
                      (HD (SND (given_sem M m (used,unused))))
                     (CONS (HD (SND (given_sem M m (used,unused))))
                     (FST (given_sem M m (used,unused)))))) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP ITLIST_INCORPORATE_FROMNEW))),6,11,13,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SND]),6,11,13,27;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LET_TAC),6,11,12;
        MEM c
        (SND
        (if SND (given_sem M n (used,unused)) = []
         then FST (given_sem M n (used,unused)),
              SND (given_sem M n (used,unused))
         else let new =
                  resolvents_sem M
                  (HD (SND (given_sem M n (used,unused))))
                  (CONS (HD (SND (given_sem M n (used,unused))))
                  (FST (given_sem M n (used,unused)))) in
              insert (HD (SND (given_sem M n (used,unused))))
              (FST (given_sem M n (used,unused))),
              ITLIST
              (incorporate (HD (SND (given_sem M n (used,unused)))))
              new
              (TL (SND (given_sem M n (used,unused))))))
        ==> MEM c unused \/
            (?m.
                 m < SUC n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))))) [28]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,10;
        MEM c
        (SND
        (step_sem M
        (FST (given_sem M n (used,unused)),
         SND (given_sem M n (used,unused)))))
        ==> MEM c unused \/
            (?m.
                 m < SUC n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))))) [29]
          by MIZ3_HOL_BRANCHES [""] 1 (PURE_REWRITE_TAC [step_sem]),6,28;
        MEM c (SND (step_sem M (given_sem M n (used,unused))))
        ==> MEM c unused \/
            (?m.
                 m < SUC n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))))) [30]
          by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (SYM (ISPEC (parse_term "given_sem M n (used,unused)") PAIR))),6,29;
      qed by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [given_sem]),6,30;
    qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let SUB_FROMNEW = Miz3_inline.prove
 (`!used unused c n.
        c IN Sub_SEM M (used,unused) n
        ==> MEM c unused \/
            ?m. m < n /\
                MEM c (resolvents_sem M
                         (HD(SND(given_sem M m (used,unused))))
                         (CONS (HD(SND(given_sem M m (used,unused))))
                               (FST(given_sem M m (used,unused)))))`,
  ("@binding:Logic/givensem.ml:964:4:SUB_FROMNEW:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!used unused c n.
    c IN Sub_SEM M (used,unused) n
    ==> MEM c unused \/
        (?m.
             m < n /\
             MEM c
             (resolvents_sem M (HD (SND (given_sem M m (used,unused))))
             (CONS (HD (SND (given_sem M m (used,unused))))
             (FST (given_sem M m (used,unused)))))) [1]
proof
  let used be (form->bool)list;
  !unused c n.
      c IN Sub_SEM M (used,unused) n
      ==> MEM c unused \/
          (?m.
               m < n /\
               MEM c
               (resolvents_sem M
                (HD (SND (given_sem M m (used,unused))))
               (CONS (HD (SND (given_sem M m (used,unused))))
               (FST (given_sem M m (used,unused)))))) [2]
  proof
    let unused be (form->bool)list;
    !c n.
    c IN Sub_SEM M (used,unused) n
    ==> MEM c unused \/
    (?m.
       m < n /\
       MEM c
       (resolvents_sem M (HD (SND (given_sem M m (used,unused))))
       (CONS (HD (SND (given_sem M m (used,unused))))
       (FST (given_sem M m (used,unused)))))) [3]
    proof
      let c be form->bool;
      c IN Sub_SEM M (used,unused) 0
      ==> MEM c unused \/
          (?m.
               m < 0 /\
               MEM c
               (resolvents_sem M
                (HD (SND (given_sem M m (used,unused))))
               (CONS (HD (SND (given_sem M m (used,unused))))
               (FST (given_sem M m (used,unused)))))) [4]
        by REWRITE_TAC [Sub_SEM; NOT_IN_EMPTY];
      !n.
          (c IN Sub_SEM M (used,unused) n
           ==> MEM c unused \/
               (?m.
                    m < n /\
                    MEM c
                    (resolvents_sem M
                     (HD (SND (given_sem M m (used,unused))))
                    (CONS (HD (SND (given_sem M m (used,unused))))
                    (FST (given_sem M m (used,unused)))))))
          ==> c IN Sub_SEM M (used,unused) (SUC n)
          ==> MEM c unused \/
              (?m.
                   m < SUC n /\
                   MEM c
                   (resolvents_sem M
                    (HD (SND (given_sem M m (used,unused))))
                   (CONS (HD (SND (given_sem M m (used,unused))))
                   (FST (given_sem M m (used,unused)))))) [5]
      proof
        let n be num;
        assume c IN Sub_SEM M (used,unused) n
               ==> MEM c unused \/
                   (?m.
                        m < n /\
                        MEM c
                        (resolvents_sem M
                         (HD (SND (given_sem M m (used,unused))))
                        (CONS (HD (SND (given_sem M m (used,unused))))
                        (FST (given_sem M m (used,unused)))))) [6];
        SND (given_sem M n (used,unused)) = []
        ==> c IN Sub_SEM M (used,unused) n
        ==> MEM c unused \/
            (?m.
                 m < SUC n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))))) [7]
        proof
          assume (SND (given_sem M n (used,unused)) = []) [8];
        qed
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "x < n ==> x < SUC n")]),6,8;
        ~(SND (given_sem M n (used,unused)) = [])
        ==> c IN
            HD (SND (given_sem M n (used,unused))) INSERT
            Sub_SEM M (used,unused) n
        ==> MEM c unused \/
            (?m.
                 m < SUC n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))))) [9]
        proof
          assume ~(SND (given_sem M n (used,unused)) = []) [10];
          c = HD (SND (given_sem M n (used,unused)))
          ==> MEM c unused \/
              (?m.
                   m < SUC n /\
                   MEM c
                   (resolvents_sem M
                    (HD (SND (given_sem M m (used,unused))))
                   (CONS (HD (SND (given_sem M m (used,unused))))
                   (FST (given_sem M m (used,unused)))))) [11]
          proof
            assume c = HD (SND (given_sem M n (used,unused))) [12];
            ~(([] :(form->bool)list) = ([] :(form->bool)list))
            ==> MEM (HD ([] :(form->bool)list)) ([] :(form->bool)list) [13]
              by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [MEM; TL; HD]),6,12;
            !h t.
                (~(t = ([] :(form->bool)list)) ==> MEM (HD t) t)
                ==> ~(CONS h t = ([] :(form->bool)list))
                ==> MEM (HD (CONS h t)) (CONS h t) [14]
            proof
              let h be form->bool;
              let t be (form->bool)list;
              assume ~(t = []) ==> MEM (HD t) t [15];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [MEM; TL; HD]),6,12,15;
            !l. ~(l = ([] :(form->bool)list)) ==> MEM (HD l) l [16]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),6,12,13,14;
            ~(SND (given_sem M n (used,unused)) = [])
            ==> MEM (HD (SND (given_sem M n (used,unused))))
                (SND (given_sem M n (used,unused))) [17] by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC
  ((parse_term "SND (given_sem M n (used,unused))"),
    (parse_term "l:(form->bool)list"))),6,12,16;
            ~(SND (given_sem M n (used,unused)) = [])
            ==> MEM c (SND (given_sem M n (used,unused))) [18]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,12,17;
            MEM c (SND (given_sem M n (used,unused))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(SND (given_sem M n (used,unused)) = [])")),6,10,12,18;
            MEM c unused \/
            (?m.
                 m < n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused))))))
            ==> MEM c unused \/
                (?m.
                     m < SUC n /\
                     MEM c
                     (resolvents_sem M
                      (HD (SND (given_sem M m (used,unused))))
                     (CONS (HD (SND (given_sem M m (used,unused))))
                     (FST (given_sem M m (used,unused)))))) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC [ARITH_RULE (parse_term "x < n ==> x < SUC n")]),6,10,12;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MEM c (SND(given_sem M n (used,unused)))")
  (fun th -> MP_TAC (MATCH_MP UNUSED_FROMNEW th))),6,10,12,19,20;
          c IN Sub_SEM M (used,unused) n
          ==> MEM c unused \/
              (?m.
                   m < SUC n /\
                   MEM c
                   (resolvents_sem M
                    (HD (SND (given_sem M m (used,unused))))
                   (CONS (HD (SND (given_sem M m (used,unused))))
                   (FST (given_sem M m (used,unused)))))) [21]
          proof
            assume c IN Sub_SEM M (used,unused) n [22];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "x < n ==> x < SUC n")]),6,10,22;
          c = HD (SND (given_sem M n (used,unused))) \/
          c IN Sub_SEM M (used,unused) n
          ==> MEM c unused \/
              (?m.
                   m < SUC n /\
                   MEM c
                   (resolvents_sem M
                    (HD (SND (given_sem M m (used,unused))))
                   (CONS (HD (SND (given_sem M m (used,unused))))
                   (FST (given_sem M m (used,unused)))))) [23]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),6,10,11,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_INSERT]),6,10,23;
        c IN
        (if SND (given_sem M n (used,unused)) = []
         then Sub_SEM M (used,unused) n
         else HD (SND (given_sem M n (used,unused))) INSERT
              Sub_SEM M (used,unused) n)
        ==> MEM c unused \/
            (?m.
                 m < SUC n /\
                 MEM c
                 (resolvents_sem M
                  (HD (SND (given_sem M m (used,unused))))
                 (CONS (HD (SND (given_sem M m (used,unused))))
                 (FST (given_sem M m (used,unused)))))) [24]
          by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Sub_SEM; NOT_IN_EMPTY]),6,24;
    qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let LEVEL_FROMNEW = Miz3_inline.prove
 (`!used unused c n.
        c IN level_sem M (used,unused) n
        ==> MEM c unused \/
            ?m. MEM c (resolvents_sem M
                         (HD(SND(given_sem M m (used,unused))))
                         (CONS (HD(SND(given_sem M m (used,unused))))
                               (FST(given_sem M m (used,unused)))))`,
  ("@binding:Logic/givensem.ml:990:4:LEVEL_FROMNEW:0", {miz|parameter M be (num->bool)#(num->(num)list->num)#(num->(num)list->bool);
!(used:(form->bool)list) (unused:(form->bool)list) (c:form->bool) (n:num).
    (c:form->bool) IN
    (level_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
    (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    ((used:(form->bool)list),(unused:(form->bool)list))
    (n:num)
    ==> (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
        (unused:(form->bool)list) \/
        (?(m:num).
             (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
             ((resolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)list->(form->bool)list)
              (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
              ((HD:(form->bool)list->form->bool)
              ((SND:(form->bool)list#(form->bool)list->(form->bool)list)
              ((given_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(form->bool)list#(form->bool)list->(form->bool)list#(form->bool)list)
               (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (m:num)
              ((used:(form->bool)list),(unused:(form->bool)list)))))
             ((CONS:(form->bool)->(form->bool)list->(form->bool)list)
              ((HD:(form->bool)list->form->bool)
              ((SND:(form->bool)list#(form->bool)list->(form->bool)list)
              ((given_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(form->bool)list#(form->bool)list->(form->bool)list#(form->bool)list)
               (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (m:num)
              ((used:(form->bool)list),(unused:(form->bool)list)))))
             ((FST:(form->bool)list#(form->bool)list->(form->bool)list)
             ((given_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(form->bool)list#(form->bool)list->(form->bool)list#(form->bool)list)
              (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
              (m:num)
             ((used:(form->bool)list),(unused:(form->bool)list))))))) [1]
proof
  !(used:(form->bool)list) (unused:(form->bool)list) (c:form->bool) (n:num).
      (c:form->bool) IN
      (Sub_SEM:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->(form->bool)->bool)
      (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
      ((used:(form->bool)list),(unused:(form->bool)list))
      ((break_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)list#(form->bool)list->num->num)
       (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
       ((used:(form->bool)list),(unused:(form->bool)list))
      (n:num))
      ==> (MEM:(form->bool)->(form->bool)list->bool) (c:form->bool)
          (unused:(form->bool)list) \/
          (?(m:num).
               (MEM:(form->bool)->(form->bool)list->bool)
               (c:form->bool)
               ((resolvents_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(form->bool)->(form->bool)list->(form->bool)list)
                (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                ((HD:(form->bool)list->form->bool)
                ((SND:(form->bool)list#(form->bool)list->(form->bool)list)
                ((given_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(form->bool)list#(form->bool)list->(form->bool)list#(form->bool)list)
                 (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                 (m:num)
                ((used:(form->bool)list),(unused:(form->bool)list)))))
               ((CONS:(form->bool)->(form->bool)list->(form->bool)list)
                ((HD:(form->bool)list->form->bool)
                ((SND:(form->bool)list#(form->bool)list->(form->bool)list)
                ((given_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(form->bool)list#(form->bool)list->(form->bool)list#(form->bool)list)
                 (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                 (m:num)
                ((used:(form->bool)list),(unused:(form->bool)list)))))
               ((FST:(form->bool)list#(form->bool)list->(form->bool)list)
               ((given_sem:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(form->bool)list#(form->bool)list->(form->bool)list#(form->bool)list)
                (M:(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (m:num)
               ((used:(form->bool)list),(unused:(form->bool)list))))))) [2]
    by MESON_TAC [SUB_FROMNEW];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [level_sem]),2;
|miz}));;

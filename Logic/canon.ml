(* ========================================================================= *)
(* Canonical models in FOL and their use to derive classic metatheorems.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Domain of a canonical model for given language.                           *)
(* ------------------------------------------------------------------------- *)

let terms_RULES,terms_INDUCT,terms_CASES = new_inductive_definition
  `(!x. terms fns (V x)) /\
   (!f l. (f,LENGTH l) IN fns /\ ALL (terms fns) l
          ==> terms fns (Fn f l))`;;

(* ------------------------------------------------------------------------- *)
(* A few obvious lemmas.                                                     *)
(* ------------------------------------------------------------------------- *)

let STUPID_CANONDOM_LEMMA = Miz3_inline.prove
 (`!t. t IN terms(FST L) ==> functions_term t SUBSET (FST L)`,
  ("@binding:Logic/canon.ml:18:4:STUPID_CANONDOM_LEMMA:0", {miz|parameter L be (num#num->bool)#?199316;
!(t:term).
    (t:term) IN
    (terms:(num#num->bool)->term->bool)
    ((FST:(num#num->bool)#?199316->num#num->bool)
    (L:(num#num->bool)#?199316))
    ==> (functions_term:term->num#num->bool) (t:term) SUBSET
        (FST:(num#num->bool)#?199316->num#num->bool)
        (L:(num#num->bool)#?199316) [1]
proof
  !(f:num) (l:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term).
           (functions_term:term->num#num->bool) (t:term) SUBSET
           (FST:(num#num->bool)#?199316->num#num->bool)
           (L:(num#num->bool)#?199316))
      (l:(term)list)
      ==> (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
          (FST:(num#num->bool)#?199316->num#num->bool)
          (L:(num#num->bool)#?199316)
      ==> ((f:num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
          (LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          (l:(term)list)) SUBSET
          (FST:(num#num->bool)#?199316->num#num->bool)
          (L:(num#num->bool)#?199316) [2]
  proof
    let f be num;
    let l be (term)list;
    assume (ALL:(term->bool)->(term)list->bool)
           (\(t:term).
                (functions_term:term->num#num->bool) (t:term) SUBSET
                (FST:(num#num->bool)#?199316->num#num->bool)
                (L:(num#num->bool)#?199316))
           (l:(term)list) [3];
    assume (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (FST:(num#num->bool)#?199316->num#num->bool)
           (L:(num#num->bool)#?199316) [4];
    (ALL:((num#num->bool)->bool)->(num#num->bool)list->bool)
    (\(x:num#num->bool).
         (x:num#num->bool) SUBSET
         (FST:(num#num->bool)#?199316->num#num->bool)
         (L:(num#num->bool)#?199316))
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    (l:(term)list)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [ALL_MAP; o_DEF]),4,3;
    (LIST_UNION:(num#num->bool)list->num#num->bool)
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    (l:(term)list)) SUBSET
    (FST:(num#num->bool)#?199316->num#num->bool)
    (L:(num#num->bool)#?199316) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"a SUBSET s /\\\\ b SUBSET s ==> (a UNION b) SUBSET s\"),\n      (SET_TAC [])) in\nlet lemma2 =\n  prove\n    ((parse_term \"!l. ALL (\\\\x. x SUBSET s) l ==> LIST_UNION l SUBSET s\"),\n      (then_\n         (then_\n            (then_\n               (then_ LIST_INDUCT_TAC\n                  (REWRITE_TAC [ALL; LIST_UNION; EMPTY_SUBSET]))\n               (REPEAT STRIP_TAC)) (MATCH_MP_TAC lemma0)) (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma2"),4,3,5;
    (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
    (FST:(num#num->bool)#?199316->num#num->bool)
    (L:(num#num->bool)#?199316) /\
    (LIST_UNION:(num#num->bool)list->num#num->bool)
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    (l:(term)list)) SUBSET
    (FST:(num#num->bool)#?199316->num#num->bool)
    (L:(num#num->bool)#?199316) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"a IN s /\\\\ b SUBSET s ==> (a INSERT b) SUBSET s\"),\n      (SET_TAC [])) in\nMATCH_MP_TAC lemma1"),4,3,7;
  !(f:num) (l:(term)list).
      (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
      (FST:(num#num->bool)#?199316->num#num->bool)
      (L:(num#num->bool)#?199316) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term).
           (functions_term:term->num#num->bool) (t:term) SUBSET
           (FST:(num#num->bool)#?199316->num#num->bool)
           (L:(num#num->bool)#?199316))
      (l:(term)list)
      ==> ((f:num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
          (LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          (l:(term)list)) SUBSET
          (FST:(num#num->bool)#?199316->num#num->bool)
          (L:(num#num->bool)#?199316) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  (!(x:num).
       (functions_term:term->num#num->bool) ((V:num->term) (x:num)) SUBSET
       (FST:(num#num->bool)#?199316->num#num->bool)
       (L:(num#num->bool)#?199316)) /\
  (!(f:num) (l:(term)list).
       (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
       (FST:(num#num->bool)#?199316->num#num->bool)
       (L:(num#num->bool)#?199316) /\
       (ALL:(term->bool)->(term)list->bool)
       (\(t:term).
            (functions_term:term->num#num->bool) (t:term) SUBSET
            (FST:(num#num->bool)#?199316->num#num->bool)
            (L:(num#num->bool)#?199316))
       (l:(term)list)
       ==> (functions_term:term->num#num->bool)
           ((Fn:num->(term)list->term) (f:num) (l:(term)list)) SUBSET
           (FST:(num#num->bool)#?199316->num#num->bool)
           (L:(num#num->bool)#?199316)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; EMPTY_SUBSET]),8;
  !(t:term).
      (terms:(num#num->bool)->term->bool)
      ((FST:(num#num->bool)#?199316->num#num->bool)
      (L:(num#num->bool)#?199316))
      (t:term)
      ==> (functions_term:term->num#num->bool) (t:term) SUBSET
          (FST:(num#num->bool)#?199316->num#num->bool)
          (L:(num#num->bool)#?199316) [10]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC terms_INDUCT),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),10;
|miz}));;

let FINITE_SUBSET_INSTANCE = Miz3_inline.prove
 (`!t'. FINITE(t')
        ==> t' SUBSET { formsubst v p | P(v) /\ p IN s}
            ==> ?t. FINITE(t) /\ t SUBSET s /\
                    t' SUBSET {formsubst v p | P(v) /\ p IN t}`,
  ("@binding:Logic/canon.ml:34:4:FINITE_SUBSET_INSTANCE:0", {miz|parameter s be form->bool;
parameter P be (num->term)->bool;
!(t':form->bool).
    (FINITE:(form->bool)->bool) (t':form->bool)
    ==> (t':form->bool) SUBSET
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (P:(num->term)->bool) (v':num->term) /\
        (p:form) IN (s:form->bool)}
    ==> (?(t:form->bool).
             (FINITE:(form->bool)->bool) (t:form->bool) /\
             (t:form->bool) SUBSET (s:form->bool) /\
             (t':form->bool) SUBSET
             {(formsubst:(num->term)->form->form) (v':num->term)
              (p:form) | (P:(num->term)->bool) (v':num->term) /\
                         (p:form) IN (t:form->bool)}) [1]
proof
  (FINITE:(form->bool)->bool) {} /\ {} SUBSET (s:form->bool) [2]
    by REWRITE_TAC [FINITE_RULES; EMPTY_SUBSET];
  ?(t:form->bool).
      (FINITE:(form->bool)->bool) (t:form->bool) /\
      (t:form->bool) SUBSET (s:form->bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "EMPTY:form->bool")),2;
  {} SUBSET
  {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
  (P:(num->term)->bool) (v':num->term) /\
  (p:form) IN (s:form->bool)}
  ==> (?(t:form->bool).
           (FINITE:(form->bool)->bool) (t:form->bool) /\
           (t:form->bool) SUBSET (s:form->bool) /\
           {} SUBSET
           {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
           (P:(num->term)->bool) (v':num->term) /\
           (p:form) IN (t:form->bool)}) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EMPTY_SUBSET]),3;
  (((!) :(form->bool)->bool)
   (\(x :form).
    (((!) :((form->bool)->bool)->bool)
     (\(s' :form->bool).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            (s' :form->bool))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :((num->term)->bool)->bool)
              (\(v' :num->term).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((/\) :bool->bool->bool)
                     ((P :(num->term)->bool) (v' :num->term)))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool))))
                  (((formsubst :(num->term)->form->form)
                    (v' :num->term)) (p :form)))))))))))
         (((?) :((form->bool)->bool)->bool)
          (\(t :form->bool).
           ((((/\) :bool->bool->bool)
             ((FINITE :(form->bool)->bool) (t :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (t :form->bool)) (s :form->bool)))
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (s' :form->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :((num->term)->bool)->bool)
                 (\(v' :num->term).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (t :form->bool))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form))))))))))))))))
       ((((==>) :bool->bool->bool)
         ((((SUBSET) :(form->bool)->(form->bool)->bool)
           ((((INSERT) :form->(form->bool)->form->bool) (x :form))
            (s' :form->bool)))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :((num->term)->bool)->bool)
             (\(v' :num->term).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((P :(num->term)->bool) (v' :num->term)))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))))
                 (((formsubst :(num->term)->form->form)
                   (v' :num->term)) (p :form)))))))))))
        (((?) :((form->bool)->bool)->bool)
         (\(t :form->bool).
          ((((/\) :bool->bool->bool)
            ((FINITE :(form->bool)->bool) (t :form->bool)))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (t :form->bool)) (s :form->bool)))
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              ((((INSERT) :form->(form->bool)->form->bool) (x :form))
               (s' :form->bool)))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v' :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (t :form->bool))))
                    (((formsubst :(num->term)->form->form)
                      (v' :num->term)) (p :form)))))))))))))))))))) [5]
  proof
    let x be form;
    let s' be form->bool;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(form->bool)->(form->bool)->bool)
          (s' :form->bool))
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :((num->term)->bool)->bool)
            (\(v' :num->term).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((/\) :bool->bool->bool)
                   ((P :(num->term)->bool) (v' :num->term)))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (s :form->bool))))
                (((formsubst :(num->term)->form->form) (v' :num->term))
                 (p :form)))))))))))
       (((?) :((form->bool)->bool)->bool)
        (\(t :form->bool).
         ((((/\) :bool->bool->bool)
           ((FINITE :(form->bool)->bool) (t :form->bool)))
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (t :form->bool)) (s :form->bool)))
           ((((SUBSET) :(form->bool)->(form->bool)->bool)
             (s' :form->bool))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :((num->term)->bool)->bool)
               (\(v' :num->term).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((/\) :bool->bool->bool)
                      ((P :(num->term)->bool) (v' :num->term)))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (t :form->bool))))
                   (((formsubst :(num->term)->form->form)
                     (v' :num->term)) (p :form))))))))))))))))
     ((((==>) :bool->bool->bool)
       ((((SUBSET) :(form->bool)->(form->bool)->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (x :form))
          (s' :form->bool)))
        ((GSPEC :(form->bool)->form->bool)
         (\(v :form).
          (((?) :((num->term)->bool)->bool)
           (\(v' :num->term).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((/\) :bool->bool->bool)
                  ((P :(num->term)->bool) (v' :num->term)))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))))
               (((formsubst :(num->term)->form->form) (v' :num->term))
                (p :form)))))))))))
      (((?) :((form->bool)->bool)->bool)
       (\(t :form->bool).
        ((((/\) :bool->bool->bool)
          ((FINITE :(form->bool)->bool) (t :form->bool)))
         ((((/\) :bool->bool->bool)
           ((((SUBSET) :(form->bool)->(form->bool)->bool)
             (t :form->bool)) (s :form->bool)))
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            ((((INSERT) :form->(form->bool)->form->bool) (x :form))
             (s' :form->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :((num->term)->bool)->bool)
              (\(v' :num->term).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((/\) :bool->bool->bool)
                     ((P :(num->term)->bool) (v' :num->term)))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (t :form->bool))))
                  (((formsubst :(num->term)->form->form)
                    (v' :num->term)) (p :form)))))))))))))))) [6]
    proof
      assume (s':form->bool) SUBSET
             {(formsubst:(num->term)->form->form) (v':num->term)
              (p:form) | (P:(num->term)->bool) (v':num->term) /\
                         (p:form) IN (s:form->bool)}
             ==> (?(t:form->bool).
                      (FINITE:(form->bool)->bool) (t:form->bool) /\
                      (t:form->bool) SUBSET (s:form->bool) /\
                      (s':form->bool) SUBSET
                      {(formsubst:(num->term)->form->form)
                       (v':num->term)
                       (p:form) | (P:(num->term)->bool) (v':num->term) /\
                                  (p:form) IN (t:form->bool)}) [7];
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(form->bool)->(form->bool)->bool)
          (s' :form->bool))
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :((num->term)->bool)->bool)
            (\(v' :num->term).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((/\) :bool->bool->bool)
                   ((P :(num->term)->bool) (v' :num->term)))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (s :form->bool))))
                (((formsubst :(num->term)->form->form) (v' :num->term))
                 (p :form)))))))))))
       ((((==>) :bool->bool->bool)
         ((((IN) :form->(form->bool)->bool) (x :form))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :((num->term)->bool)->bool)
             (\(v' :num->term).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((P :(num->term)->bool) (v' :num->term)))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))))
                 (((formsubst :(num->term)->form->form)
                   (v' :num->term)) (p :form)))))))))))
        ((((==>) :bool->bool->bool)
          (((?) :((form->bool)->bool)->bool)
           (\(t :form->bool).
            ((((/\) :bool->bool->bool)
              ((FINITE :(form->bool)->bool) (t :form->bool)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (t :form->bool)) (s :form->bool)))
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (s' :form->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v' :num->term).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (t :form->bool))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))))))
         (((?) :((form->bool)->bool)->bool)
          (\(t :form->bool).
           ((((/\) :bool->bool->bool)
             ((FINITE :(form->bool)->bool) (t :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (t :form->bool)) (s :form->bool)))
             ((((/\) :bool->bool->bool)
               ((((IN) :form->(form->bool)->bool) (x :form))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :((num->term)->bool)->bool)
                   (\(v' :num->term).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((/\) :bool->bool->bool)
                          ((P :(num->term)->bool) (v' :num->term)))
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (t :form->bool))))
                       (((formsubst :(num->term)->form->form)
                         (v' :num->term)) (p :form)))))))))))
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (s' :form->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v' :num->term).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (t :form->bool))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))))))))) [8]
      proof
        assume (s':form->bool) SUBSET
               {(formsubst:(num->term)->form->form) (v':num->term)
                (p:form) | (P:(num->term)->bool) (v':num->term) /\
                           (p:form) IN (s:form->bool)} [9];
        assume (x:form) IN
               {(formsubst:(num->term)->form->form) (v':num->term)
               (p:form) | (P:(num->term)->bool) (v':num->term) /\
                         (p:form) IN (s:form->bool)} [10];
        (((!) :((form->bool)->bool)->bool)
         (\(t0 :form->bool).
          ((((==>) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (s' :form->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v' :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (t0 :form->bool))))
                    (((formsubst :(num->term)->form->form)
                      (v' :num->term)) (p :form)))))))))))
           ((((==>) :bool->bool->bool)
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (t0 :form->bool)) (s :form->bool)))
            ((((==>) :bool->bool->bool)
              ((FINITE :(form->bool)->bool) (t0 :form->bool)))
             (((?) :((form->bool)->bool)->bool)
              (\(t :form->bool).
               ((((/\) :bool->bool->bool)
                 ((FINITE :(form->bool)->bool) (t :form->bool)))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(form->bool)->(form->bool)->bool)
                    (t :form->bool)) (s :form->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (x :form))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :((num->term)->bool)->bool)
                       (\(v' :num->term).
                        (((?) :(form->bool)->bool)
                         (\(p :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((/\) :bool->bool->bool)
                              ((P :(num->term)->bool) (v' :num->term)))
                             ((((IN) :form->(form->bool)->bool)
                               (p :form)) (t :form->bool))))
                           (((formsubst :(num->term)->form->form)
                             (v' :num->term)) (p :form)))))))))))
                  ((((SUBSET) :(form->bool)->(form->bool)->bool)
                    (s' :form->bool))
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :((num->term)->bool)->bool)
                      (\(v' :num->term).
                       (((?) :(form->bool)->bool)
                        (\(p :form).
                         ((((SETSPEC :form->bool->form->bool)
                            (v :form))
                           ((((/\) :bool->bool->bool)
                             ((P :(num->term)->bool) (v' :num->term)))
                            ((((IN) :form->(form->bool)->bool)
                              (p :form)) (t :form->bool))))
                          (((formsubst :(num->term)->form->form)
                            (v' :num->term)) (p :form)))))))))))))))))))) [11]
        proof
          let t0 be form->bool;
          assume (s':form->bool) SUBSET
                 {(formsubst:(num->term)->form->form) (v':num->term)
                  (p:form) | (P:(num->term)->bool) (v':num->term) /\
                             (p:form) IN (t0:form->bool)} [12];
          assume (t0:form->bool) SUBSET (s:form->bool) [13];
          assume (FINITE:(form->bool)->bool) (t0:form->bool) [14];
          (((!) :((num->term)->bool)->bool)
           (\(v :num->term).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((P :(num->term)->bool) (v :num->term)))
                 ((((IN) :form->(form->bool)->bool)
                   (((@) :(form->bool)->form)
                    (\(p :form).
                     (((?) :((num->term)->bool)->bool)
                      (\(v :num->term).
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((P :(num->term)->bool) (v :num->term)))
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (s :form->bool))))
                        ((((=) :form->form->bool) (x :form))
                         (((formsubst :(num->term)->form->form)
                           (v :num->term)) (p :form)))))))))
                  (s :form->bool))))
               ((((=) :form->form->bool) (x :form))
                (((formsubst :(num->term)->form->form) (v :num->term))
                 (((@) :(form->bool)->form)
                  (\(p :form).
                   (((?) :((num->term)->bool)->bool)
                    (\(v :num->term).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool))))
                      ((((=) :form->form->bool) (x :form))
                       (((formsubst :(num->term)->form->form)
                         (v :num->term)) (p :form))))))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :form->(form->bool)->bool)
                 (((@) :(form->bool)->form)
                  (\(p :form).
                   (((?) :((num->term)->bool)->bool)
                    (\(v :num->term).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool))))
                      ((((=) :form->form->bool) (x :form))
                       (((formsubst :(num->term)->form->form)
                         (v :num->term)) (p :form)))))))))
                (s :form->bool)))
              ((((/\) :bool->bool->bool)
                ((((IN) :form->(form->bool)->bool) (x :form))
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     (((?) :((num->term)->bool)->bool)
                      (\(v' :num->term).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((/\) :bool->bool->bool)
                           ((P :(num->term)->bool) (v' :num->term)))
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           ((((INSERT) :form->(form->bool)->form->bool)
                             (((@) :(form->bool)->form)
                              (\(p :form).
                               (((?) :((num->term)->bool)->bool)
                                (\(v :num->term).
                                 ((((/\) :bool->bool->bool)
                                   ((((/\) :bool->bool->bool)
                                     ((P :(num->term)->bool)
                                      (v :num->term)))
                                    ((((IN) :form->(form->bool)->bool)
                                      (p :form)) (s :form->bool))))
                                  ((((=) :form->form->bool) (x :form))
                                   (((formsubst :(num->term)->form->form)
                                     (v :num->term)) (p :form)))))))))
                            (t0 :form->bool)))))
                        (((formsubst :(num->term)->form->form)
                          (v' :num->term)) (p :form)))))))))))
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (s' :form->bool))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    (((?) :((num->term)->bool)->bool)
                     (\(v' :num->term).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((/\) :bool->bool->bool)
                          ((P :(num->term)->bool) (v' :num->term)))
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          ((((INSERT) :form->(form->bool)->form->bool)
                            (((@) :(form->bool)->form)
                             (\(p :form).
                              (((?) :((num->term)->bool)->bool)
                               (\(v :num->term).
                                ((((/\) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((P :(num->term)->bool)
                                     (v :num->term)))
                                   ((((IN) :form->(form->bool)->bool)
                                     (p :form)) (s :form->bool))))
                                 ((((=) :form->form->bool) (x :form))
                                  (((formsubst :(num->term)->form->form)
                                    (v :num->term)) (p :form)))))))))
                           (t0 :form->bool)))))
                       (((formsubst :(num->term)->form->form)
                         (v' :num->term)) (p :form))))))))))))))) [15]
          proof
            let v be num->term;
            (?(v:num->term) (p:form).
                 ((P:(num->term)->bool) (v:num->term) /\
                  (p:form) IN (s:form->bool)) /\
                 (x:form) =
                 (formsubst:(num->term)->form->form) (v:num->term)
                 (p:form))
            ==> (!(x:form).
                     (x:form) IN (s':form->bool)
                     ==> (?(v:num->term) (p:form).
                              ((P:(num->term)->bool) (v:num->term) /\
                               (p:form) IN (t0:form->bool)) /\
                              (x:form) =
                              (formsubst:(num->term)->form->form)
                              (v:num->term)
                              (p:form)))
            ==> (!(q:form).
                     ((P:(num->term)->bool) (v:num->term) /\
                      (q:form) IN (s:form->bool)) /\
                     (x:form) =
                     (formsubst:(num->term)->form->form) (v:num->term)
                     (q:form)
                     ==> (q:form) IN (s:form->bool) /\
                         (?(p:form) (v:num->term).
                              ((P:(num->term)->bool) (v:num->term) /\
                               ((p:form) = (q:form) \/
                                (p:form) IN (t0:form->bool))) /\
                              (x:form) =
                              (formsubst:(num->term)->form->form)
                              (v:num->term)
                              (p:form)) /\
                         (!(x:form).
                              (x:form) IN (s':form->bool)
                              ==> (?(p:form) (v:num->term).
                                       ((P:(num->term)->bool)
                                        (v:num->term) /\
                                        ((p:form) = (q:form) \/
                                         (p:form) IN (t0:form->bool))) /\
                                       (x:form) =
                                       (formsubst:(num->term)->form->form)
                                       (v:num->term)
                                       (p:form)))) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),7,9,14,13;
            ((((==>) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (x :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v' :num->term).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             ((((==>) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (s' :form->bool))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :((num->term)->bool)->bool)
                   (\(v' :num->term).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((/\) :bool->bool->bool)
                          ((P :(num->term)->bool) (v' :num->term)))
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (t0 :form->bool))))
                       (((formsubst :(num->term)->form->form)
                         (v' :num->term)) (p :form)))))))))))
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((P :(num->term)->bool) (v :num->term)))
                     ((((IN) :form->(form->bool)->bool) (q :form))
                      (s :form->bool))))
                   ((((=) :form->form->bool) (x :form))
                    (((formsubst :(num->term)->form->form)
                      (v :num->term)) (q :form)))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (q :form))
                    (s :form->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (x :form))
                     ((GSPEC :(form->bool)->form->bool)
                      (\(v :form).
                       (((?) :(form->bool)->bool)
                        (\(p :form).
                         (((?) :((num->term)->bool)->bool)
                          (\(v' :num->term).
                           ((((SETSPEC :form->bool->form->bool)
                              (v :form))
                             ((((/\) :bool->bool->bool)
                               ((P :(num->term)->bool) (v' :num->term)))
                              ((((IN) :form->(form->bool)->bool)
                                (p :form))
                               ((((INSERT) :form->(form->bool)->form->bool)
                                 (q :form)) (t0 :form->bool)))))
                            (((formsubst :(num->term)->form->form)
                              (v' :num->term)) (p :form)))))))))))
                   ((((SUBSET) :(form->bool)->(form->bool)->bool)
                     (s' :form->bool))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :(form->bool)->bool)
                       (\(p :form).
                        (((?) :((num->term)->bool)->bool)
                         (\(v' :num->term).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((/\) :bool->bool->bool)
                              ((P :(num->term)->bool) (v' :num->term)))
                             ((((IN) :form->(form->bool)->bool)
                               (p :form))
                              ((((INSERT) :form->(form->bool)->form->bool)
                                (q :form)) (t0 :form->bool)))))
                           (((formsubst :(num->term)->form->form)
                             (v' :num->term)) (p :form))))))))))))))))) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_INSERT]),7,9,14,13,16;
            ((((==>) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (s' :form->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v' :num->term).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (t0 :form->bool))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((P :(num->term)->bool) (v :num->term)))
                    ((((IN) :form->(form->bool)->bool) (q :form))
                     (s :form->bool))))
                  ((((=) :form->form->bool) (x :form))
                   (((formsubst :(num->term)->form->form)
                     (v :num->term)) (q :form)))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :form->(form->bool)->bool) (q :form))
                   (s :form->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (x :form))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :(form->bool)->bool)
                       (\(p :form).
                        (((?) :((num->term)->bool)->bool)
                         (\(v' :num->term).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((/\) :bool->bool->bool)
                              ((P :(num->term)->bool) (v' :num->term)))
                             ((((IN) :form->(form->bool)->bool)
                               (p :form))
                              ((((INSERT) :form->(form->bool)->form->bool)
                                (q :form)) (t0 :form->bool)))))
                           (((formsubst :(num->term)->form->form)
                             (v' :num->term)) (p :form)))))))))))
                  ((((SUBSET) :(form->bool)->(form->bool)->bool)
                    (s' :form->bool))
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       (((?) :((num->term)->bool)->bool)
                        (\(v' :num->term).
                         ((((SETSPEC :form->bool->form->bool)
                            (v :form))
                           ((((/\) :bool->bool->bool)
                             ((P :(num->term)->bool) (v' :num->term)))
                            ((((IN) :form->(form->bool)->bool)
                              (p :form))
                             ((((INSERT) :form->(form->bool)->form->bool)
                               (q :form)) (t0 :form->bool)))))
                          (((formsubst :(num->term)->form->form)
                            (v' :num->term)) (p :form)))))))))))))))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "x IN {formsubst v p | P v /\\ p IN s}")),7,10,9,14,13,17;
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((P :(num->term)->bool) (v :num->term)))
                   ((((IN) :form->(form->bool)->bool) (q :form))
                    (s :form->bool))))
                 ((((=) :form->form->bool) (x :form))
                  (((formsubst :(num->term)->form->form)
                    (v :num->term)) (q :form)))))
               ((((/\) :bool->bool->bool)
                 ((((IN) :form->(form->bool)->bool) (q :form))
                  (s :form->bool)))
                ((((/\) :bool->bool->bool)
                  ((((IN) :form->(form->bool)->bool) (x :form))
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       (((?) :((num->term)->bool)->bool)
                        (\(v' :num->term).
                         ((((SETSPEC :form->bool->form->bool)
                            (v :form))
                           ((((/\) :bool->bool->bool)
                             ((P :(num->term)->bool) (v' :num->term)))
                            ((((IN) :form->(form->bool)->bool)
                              (p :form))
                             ((((INSERT) :form->(form->bool)->form->bool)
                               (q :form)) (t0 :form->bool)))))
                          (((formsubst :(num->term)->form->form)
                            (v' :num->term)) (p :form)))))))))))
                 ((((SUBSET) :(form->bool)->(form->bool)->bool)
                   (s' :form->bool))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      (((?) :((num->term)->bool)->bool)
                       (\(v' :num->term).
                        ((((SETSPEC :form->bool->form->bool) (v :form))
                          ((((/\) :bool->bool->bool)
                            ((P :(num->term)->bool) (v' :num->term)))
                           ((((IN) :form->(form->bool)->bool)
                             (p :form))
                            ((((INSERT) :form->(form->bool)->form->bool)
                              (q :form)) (t0 :form->bool)))))
                         (((formsubst :(num->term)->form->form)
                           (v' :num->term)) (p :form))))))))))))))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "s' SUBSET {formsubst v p | P v /\\ p IN t0}")),7,10,9,14,13,12,18;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "@p. ?v. (P v /\\ p IN s) /\\ (x = formsubst v p)"),
    (parse_term "q:form"))),7,10,9,14,13,12,19;
          ((((==>) :bool->bool->bool)
            (((?) :((num->term)->bool)->bool)
             (\(v :num->term).
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((P :(num->term)->bool) (v :num->term)))
                 ((((IN) :form->(form->bool)->bool)
                   (((@) :(form->bool)->form)
                    (\(p :form).
                     (((?) :((num->term)->bool)->bool)
                      (\(v :num->term).
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((P :(num->term)->bool) (v :num->term)))
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (s :form->bool))))
                        ((((=) :form->form->bool) (x :form))
                         (((formsubst :(num->term)->form->form)
                           (v :num->term)) (p :form)))))))))
                  (s :form->bool))))
               ((((=) :form->form->bool) (x :form))
                (((formsubst :(num->term)->form->form) (v :num->term))
                 (((@) :(form->bool)->form)
                  (\(p :form).
                   (((?) :((num->term)->bool)->bool)
                    (\(v :num->term).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool))))
                      ((((=) :form->form->bool) (x :form))
                       (((formsubst :(num->term)->form->form)
                         (v :num->term)) (p :form))))))))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :form->(form->bool)->bool)
               (((@) :(form->bool)->form)
                (\(p :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v :num->term).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool))))
                    ((((=) :form->form->bool) (x :form))
                     (((formsubst :(num->term)->form->form)
                       (v :num->term)) (p :form)))))))))
              (s :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (x :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :((num->term)->bool)->bool)
                    (\(v' :num->term).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         ((((INSERT) :form->(form->bool)->form->bool)
                           (((@) :(form->bool)->form)
                            (\(p :form).
                             (((?) :((num->term)->bool)->bool)
                              (\(v :num->term).
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((P :(num->term)->bool)
                                    (v :num->term)))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (s :form->bool))))
                                ((((=) :form->form->bool) (x :form))
                                 (((formsubst :(num->term)->form->form)
                                   (v :num->term)) (p :form)))))))))
                          (t0 :form->bool)))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (s' :form->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :((num->term)->bool)->bool)
                   (\(v' :num->term).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        ((((INSERT) :form->(form->bool)->form->bool)
                          (((@) :(form->bool)->form)
                           (\(p :form).
                            (((?) :((num->term)->bool)->bool)
                             (\(v :num->term).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((P :(num->term)->bool)
                                   (v :num->term)))
                                 ((((IN) :form->(form->bool)->bool)
                                   (p :form)) (s :form->bool))))
                               ((((=) :form->form->bool) (x :form))
                                (((formsubst :(num->term)->form->form)
                                  (v :num->term)) (p :form)))))))))
                         (t0 :form->bool)))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form))))))))))))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "v:num->term") MP_TAC)),7,10,9,14,13,12,15;
          ((((==>) :bool->bool->bool)
            (((?) :(form->bool)->bool)
             (\(p :form).
              (((?) :((num->term)->bool)->bool)
               (\(v :num->term).
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((P :(num->term)->bool) (v :num->term)))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))))
                 ((((=) :form->form->bool) (x :form))
                  (((formsubst :(num->term)->form->form)
                    (v :num->term)) (p :form)))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :form->(form->bool)->bool)
               (((@) :(form->bool)->form)
                (\(p :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v :num->term).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool))))
                    ((((=) :form->form->bool) (x :form))
                     (((formsubst :(num->term)->form->form)
                       (v :num->term)) (p :form)))))))))
              (s :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (x :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   (((?) :((num->term)->bool)->bool)
                    (\(v' :num->term).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         ((((INSERT) :form->(form->bool)->form->bool)
                           (((@) :(form->bool)->form)
                            (\(p :form).
                             (((?) :((num->term)->bool)->bool)
                              (\(v :num->term).
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((P :(num->term)->bool)
                                    (v :num->term)))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (s :form->bool))))
                                ((((=) :form->form->bool) (x :form))
                                 (((formsubst :(num->term)->form->form)
                                   (v :num->term)) (p :form)))))))))
                          (t0 :form->bool)))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (s' :form->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :((num->term)->bool)->bool)
                   (\(v' :num->term).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        ((((INSERT) :form->(form->bool)->form->bool)
                          (((@) :(form->bool)->form)
                           (\(p :form).
                            (((?) :((num->term)->bool)->bool)
                             (\(v :num->term).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((P :(num->term)->bool)
                                   (v :num->term)))
                                 ((((IN) :form->(form->bool)->bool)
                                   (p :form)) (s :form->bool))))
                               ((((=) :form->form->bool) (x :form))
                                (((formsubst :(num->term)->form->form)
                                  (v :num->term)) (p :form)))))))))
                         (t0 :form->bool)))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form))))))))))))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC SELECT_RULE)),7,10,9,14,13,12,20;
          ((((==>) :bool->bool->bool)
            (((?) :((num->term)->bool)->bool)
             (\(v :num->term).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((P :(num->term)->bool) (v :num->term)))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))))
                 ((((=) :form->form->bool) (x :form))
                  (((formsubst :(num->term)->form->form)
                    (v :num->term)) (p :form)))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :form->(form->bool)->bool)
               (((@) :(form->bool)->form)
                (\(p :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v :num->term).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool))))
                    ((((=) :form->form->bool) (x :form))
                     (((formsubst :(num->term)->form->form)
                       (v :num->term)) (p :form)))))))))
              (s :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (x :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v' :num->term).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         ((((INSERT) :form->(form->bool)->form->bool)
                           (((@) :(form->bool)->form)
                            (\(p :form).
                             (((?) :((num->term)->bool)->bool)
                              (\(v :num->term).
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((P :(num->term)->bool)
                                    (v :num->term)))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (s :form->bool))))
                                ((((=) :form->form->bool) (x :form))
                                 (((formsubst :(num->term)->form->form)
                                   (v :num->term)) (p :form)))))))))
                          (t0 :form->bool)))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (s' :form->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :((num->term)->bool)->bool)
                 (\(v' :num->term).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        ((((INSERT) :form->(form->bool)->form->bool)
                          (((@) :(form->bool)->form)
                           (\(p :form).
                            (((?) :((num->term)->bool)->bool)
                             (\(v :num->term).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((P :(num->term)->bool)
                                   (v :num->term)))
                                 ((((IN) :form->(form->bool)->bool)
                                   (p :form)) (s :form->bool))))
                               ((((=) :form->form->bool) (x :form))
                                (((formsubst :(num->term)->form->form)
                                  (v :num->term)) (p :form)))))))))
                         (t0 :form->bool)))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form))))))))))))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),7,10,9,14,13,12,21;
          ((((==>) :bool->bool->bool)
            (((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v' :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool))))
                    (((formsubst :(num->term)->form->form)
                      (v' :num->term)) (p :form))))))))) (x :form)))
           ((((/\) :bool->bool->bool)
             ((((IN) :form->(form->bool)->bool)
               (((@) :(form->bool)->form)
                (\(p :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v :num->term).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool))))
                    ((((=) :form->form->bool) (x :form))
                     (((formsubst :(num->term)->form->form)
                       (v :num->term)) (p :form)))))))))
              (s :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (x :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v' :num->term).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         ((((INSERT) :form->(form->bool)->form->bool)
                           (((@) :(form->bool)->form)
                            (\(p :form).
                             (((?) :((num->term)->bool)->bool)
                              (\(v :num->term).
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((P :(num->term)->bool)
                                    (v :num->term)))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (s :form->bool))))
                                ((((=) :form->form->bool) (x :form))
                                 (((formsubst :(num->term)->form->form)
                                   (v :num->term)) (p :form)))))))))
                          (t0 :form->bool)))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (s' :form->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :((num->term)->bool)->bool)
                 (\(v' :num->term).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        ((((INSERT) :form->(form->bool)->form->bool)
                          (((@) :(form->bool)->form)
                           (\(p :form).
                            (((?) :((num->term)->bool)->bool)
                             (\(v :num->term).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((P :(num->term)->bool)
                                   (v :num->term)))
                                 ((((IN) :form->(form->bool)->bool)
                                   (p :form)) (s :form->bool))))
                               ((((=) :form->form->bool) (x :form))
                                (((formsubst :(num->term)->form->form)
                                  (v :num->term)) (p :form)))))))))
                         (t0 :form->bool)))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form))))))))))))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [IN_ELIM_THM]))),7,10,9,14,13,12,22;
          ((((/\) :bool->bool->bool)
            ((((IN) :form->(form->bool)->bool)
              (((@) :(form->bool)->form)
               (\(p :form).
                (((?) :((num->term)->bool)->bool)
                 (\(v :num->term).
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((P :(num->term)->bool) (v :num->term)))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (s :form->bool))))
                   ((((=) :form->form->bool) (x :form))
                    (((formsubst :(num->term)->form->form)
                      (v :num->term)) (p :form)))))))))
             (s :form->bool)))
           ((((/\) :bool->bool->bool)
             ((((IN) :form->(form->bool)->bool) (x :form))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :((num->term)->bool)->bool)
                 (\(v' :num->term).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        ((((INSERT) :form->(form->bool)->form->bool)
                          (((@) :(form->bool)->form)
                           (\(p :form).
                            (((?) :((num->term)->bool)->bool)
                             (\(v :num->term).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((P :(num->term)->bool)
                                   (v :num->term)))
                                 ((((IN) :form->(form->bool)->bool)
                                   (p :form)) (s :form->bool))))
                               ((((=) :form->form->bool) (x :form))
                                (((formsubst :(num->term)->form->form)
                                  (v :num->term)) (p :form)))))))))
                         (t0 :form->bool)))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form)))))))))))
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (s' :form->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v' :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       ((((INSERT) :form->(form->bool)->form->bool)
                         (((@) :(form->bool)->form)
                          (\(p :form).
                           (((?) :((num->term)->bool)->bool)
                            (\(v :num->term).
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((P :(num->term)->bool)
                                  (v :num->term)))
                                ((((IN) :form->(form->bool)->bool)
                                  (p :form)) (s :form->bool))))
                              ((((=) :form->form->bool) (x :form))
                               (((formsubst :(num->term)->form->form)
                                 (v :num->term)) (p :form)))))))))
                        (t0 :form->bool)))))
                    (((formsubst :(num->term)->form->form)
                      (v' :num->term)) (p :form)))))))))))) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN]))),7,10,9,14,13,12,23;
          ((((/\) :bool->bool->bool)
            ((FINITE :(form->bool)->bool)
             ((((INSERT) :form->(form->bool)->form->bool)
               (((@) :(form->bool)->form)
                (\(p :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v :num->term).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool))))
                    ((((=) :form->form->bool) (x :form))
                     (((formsubst :(num->term)->form->form)
                       (v :num->term)) (p :form)))))))))
              (t0 :form->bool))))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               ((((INSERT) :form->(form->bool)->form->bool)
                 (((@) :(form->bool)->form)
                  (\(p :form).
                   (((?) :((num->term)->bool)->bool)
                    (\(v :num->term).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool))))
                      ((((=) :form->form->bool) (x :form))
                       (((formsubst :(num->term)->form->form)
                         (v :num->term)) (p :form)))))))))
                (t0 :form->bool))) (s :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (x :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v' :num->term).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         ((((INSERT) :form->(form->bool)->form->bool)
                           (((@) :(form->bool)->form)
                            (\(p :form).
                             (((?) :((num->term)->bool)->bool)
                              (\(v :num->term).
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((P :(num->term)->bool)
                                    (v :num->term)))
                                  ((((IN) :form->(form->bool)->bool)
                                    (p :form)) (s :form->bool))))
                                ((((=) :form->form->bool) (x :form))
                                 (((formsubst :(num->term)->form->form)
                                   (v :num->term)) (p :form)))))))))
                          (t0 :form->bool)))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (s' :form->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :((num->term)->bool)->bool)
                 (\(v' :num->term).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        ((((INSERT) :form->(form->bool)->form->bool)
                          (((@) :(form->bool)->form)
                           (\(p :form).
                            (((?) :((num->term)->bool)->bool)
                             (\(v :num->term).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((P :(num->term)->bool)
                                   (v :num->term)))
                                 ((((IN) :form->(form->bool)->bool)
                                   (p :form)) (s :form->bool))))
                               ((((=) :form->form->bool) (x :form))
                                (((formsubst :(num->term)->form->form)
                                  (v :num->term)) (p :form)))))))))
                         (t0 :form->bool)))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form))))))))))))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(a INSERT s) SUBSET t <=> a IN t /\\\\ s SUBSET t\"),\n      (SET_TAC [])) in\nASM_REWRITE_TAC [FINITE_INSERT; lemma]"),7,10,9,14,13,12,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(@p. ?v. (P v /\\ p IN s) /\\ (x = formsubst v p)) INSERT t0")),7,10,9,14,13,12,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t0:form->bool") STRIP_ASSUME_TAC)),7,10,9,11;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((IN) :form->(form->bool)->bool) (x :form))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :((num->term)->bool)->bool)
              (\(v' :num->term).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((/\) :bool->bool->bool)
                     ((P :(num->term)->bool) (v' :num->term)))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool))))
                  (((formsubst :(num->term)->form->form)
                    (v' :num->term)) (p :form)))))))))))
         ((((SUBSET) :(form->bool)->(form->bool)->bool)
           (s' :form->bool))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :((num->term)->bool)->bool)
             (\(v' :num->term).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((P :(num->term)->bool) (v' :num->term)))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))))
                 (((formsubst :(num->term)->form->form)
                   (v' :num->term)) (p :form))))))))))))
       (((?) :((form->bool)->bool)->bool)
        (\(t :form->bool).
         ((((/\) :bool->bool->bool)
           ((FINITE :(form->bool)->bool) (t :form->bool)))
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (t :form->bool)) (s :form->bool)))
           ((((/\) :bool->bool->bool)
             ((((IN) :form->(form->bool)->bool) (x :form))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :((num->term)->bool)->bool)
                 (\(v' :num->term).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (t :form->bool))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form)))))))))))
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (s' :form->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((P :(num->term)->bool) (v' :num->term)))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (t :form->bool))))
                    (((formsubst :(num->term)->form->form)
                      (v' :num->term)) (p :form)))))))))))))))) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th ->
     then_ (STRIP_ASSUME_TAC th) (ANTE_RES_THEN MP_TAC (CONJUNCT2 th)))),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(a INSERT s) SUBSET t <=> a IN t /\\\\ s SUBSET t\"),\n      (SET_TAC [])) in\nREWRITE_TAC [lemma]"),7,26;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),6;
  ((((/\) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((SUBSET) :(form->bool)->(form->bool)->bool)
        (EMPTY :form->bool))
       ((GSPEC :(form->bool)->form->bool)
        (\(v :form).
         (((?) :((num->term)->bool)->bool)
          (\(v' :num->term).
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((/\) :bool->bool->bool)
                 ((P :(num->term)->bool) (v' :num->term)))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (s :form->bool))))
              (((formsubst :(num->term)->form->form) (v' :num->term))
               (p :form)))))))))))
     (((?) :((form->bool)->bool)->bool)
      (\(t :form->bool).
       ((((/\) :bool->bool->bool)
         ((FINITE :(form->bool)->bool) (t :form->bool)))
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            (t :form->bool)) (s :form->bool)))
         ((((SUBSET) :(form->bool)->(form->bool)->bool)
           (EMPTY :form->bool))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :((num->term)->bool)->bool)
             (\(v' :num->term).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((P :(num->term)->bool) (v' :num->term)))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (t :form->bool))))
                 (((formsubst :(num->term)->form->form)
                   (v' :num->term)) (p :form))))))))))))))))
   (((!) :(form->bool)->bool)
    (\(x :form).
     (((!) :((form->bool)->bool)->bool)
      (\(s' :form->bool).
       ((((==>) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           ((((SUBSET) :(form->bool)->(form->bool)->bool)
             (s' :form->bool))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :((num->term)->bool)->bool)
               (\(v' :num->term).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((/\) :bool->bool->bool)
                      ((P :(num->term)->bool) (v' :num->term)))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (s :form->bool))))
                   (((formsubst :(num->term)->form->form)
                     (v' :num->term)) (p :form)))))))))))
          (((?) :((form->bool)->bool)->bool)
           (\(t :form->bool).
            ((((/\) :bool->bool->bool)
              ((FINITE :(form->bool)->bool) (t :form->bool)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (t :form->bool)) (s :form->bool)))
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (s' :form->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :((num->term)->bool)->bool)
                  (\(v' :num->term).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((P :(num->term)->bool) (v' :num->term)))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (t :form->bool))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form))))))))))))))))
        ((((==>) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            ((((INSERT) :form->(form->bool)->form->bool) (x :form))
             (s' :form->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :((num->term)->bool)->bool)
              (\(v' :num->term).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((/\) :bool->bool->bool)
                     ((P :(num->term)->bool) (v' :num->term)))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool))))
                  (((formsubst :(num->term)->form->form)
                    (v' :num->term)) (p :form)))))))))))
         (((?) :((form->bool)->bool)->bool)
          (\(t :form->bool).
           ((((/\) :bool->bool->bool)
             ((FINITE :(form->bool)->bool) (t :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (t :form->bool)) (s :form->bool)))
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               ((((INSERT) :form->(form->bool)->form->bool) (x :form))
                (s' :form->bool)))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :((num->term)->bool)->bool)
                 (\(v' :num->term).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v' :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (t :form->bool))))
                     (((formsubst :(num->term)->form->form)
                       (v' :num->term)) (p :form))))))))))))))))))))) [27]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT),27;
|miz}));;

let FINITE_SUBSET_SKOLEM = Miz3_inline.prove
 (`!s u. FINITE(u)
        ==> u SUBSET { SKOLEM p | p IN s}
            ==> ?t. FINITE(t) /\ t SUBSET s /\
                    (u = {SKOLEM p | p IN t})`,
  ("@binding:Logic/canon.ml:61:4:FINITE_SUBSET_SKOLEM:0", {miz|!(s:form->bool) (u:form->bool).
    (FINITE:(form->bool)->bool) (u:form->bool)
    ==> (u:form->bool) SUBSET
        {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)}
    ==> (?(t:form->bool).
             (FINITE:(form->bool)->bool) (t:form->bool) /\
             (t:form->bool) SUBSET (s:form->bool) /\
             (u:form->bool) =
             {(SKOLEM:form->form) (p:form) | (p:form) IN (t:form->bool)}) [1]
proof
  let s be form->bool;
  {} = {(SKOLEM:form->form) (p:form) | (F:bool)} [2]
    by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY];
  (FINITE:(form->bool)->bool) {} /\
  {} SUBSET (s:form->bool) /\
  {} = {(SKOLEM:form->form) (p:form) | (p:form) IN {}} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_RULES; EMPTY_SUBSET; NOT_IN_EMPTY]),2;
  ?(t:form->bool).
      (FINITE:(form->bool)->bool) (t:form->bool) /\
      (t:form->bool) SUBSET (s:form->bool) /\
      {} = {(SKOLEM:form->form) (p:form) | (p:form) IN (t:form->bool)} [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "EMPTY:form->bool")),3;
  {} SUBSET {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)}
  ==> (?(t:form->bool).
           (FINITE:(form->bool)->bool) (t:form->bool) /\
           (t:form->bool) SUBSET (s:form->bool) /\
           {} =
           {(SKOLEM:form->form) (p:form) | (p:form) IN (t:form->bool)}) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EMPTY_SUBSET]),4;
  (((!) :(form->bool)->bool)
   (\(x :form).
    (((!) :((form->bool)->bool)->bool)
     (\(s' :form->bool).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            (s' :form->bool))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
         (((?) :((form->bool)->bool)->bool)
          (\(t :form->bool).
           ((((/\) :bool->bool->bool)
             ((FINITE :(form->bool)->bool) (t :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (t :form->bool)) (s :form->bool)))
             ((((=) :(form->bool)->(form->bool)->bool)
               (s' :form->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (t :form->bool)))
                   ((SKOLEM :form->form) (p :form))))))))))))))
       ((((==>) :bool->bool->bool)
         ((((SUBSET) :(form->bool)->(form->bool)->bool)
           ((((INSERT) :form->(form->bool)->form->bool) (x :form))
            (s' :form->bool)))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
        (((?) :((form->bool)->bool)->bool)
         (\(t :form->bool).
          ((((/\) :bool->bool->bool)
            ((FINITE :(form->bool)->bool) (t :form->bool)))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(form->bool)->(form->bool)->bool)
               (t :form->bool)) (s :form->bool)))
            ((((=) :(form->bool)->(form->bool)->bool)
              ((((INSERT) :form->(form->bool)->form->bool) (x :form))
               (s' :form->bool)))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (t :form->bool))) ((SKOLEM :form->form) (p :form)))))))))))))))))) [6]
  proof
    let x be form;
    let s' be form->bool;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(form->bool)->(form->bool)->bool)
          (s' :form->bool))
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((IN) :form->(form->bool)->bool) (p :form))
                (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
       (((?) :((form->bool)->bool)->bool)
        (\(t :form->bool).
         ((((/\) :bool->bool->bool)
           ((FINITE :(form->bool)->bool) (t :form->bool)))
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (t :form->bool)) (s :form->bool)))
           ((((=) :(form->bool)->(form->bool)->bool) (s' :form->bool))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (t :form->bool))) ((SKOLEM :form->form) (p :form))))))))))))))
     ((((==>) :bool->bool->bool)
       ((((SUBSET) :(form->bool)->(form->bool)->bool)
         ((((INSERT) :form->(form->bool)->form->bool) (x :form))
          (s' :form->bool)))
        ((GSPEC :(form->bool)->form->bool)
         (\(v :form).
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((SETSPEC :form->bool->form->bool) (v :form))
              ((((IN) :form->(form->bool)->bool) (p :form))
               (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
      (((?) :((form->bool)->bool)->bool)
       (\(t :form->bool).
        ((((/\) :bool->bool->bool)
          ((FINITE :(form->bool)->bool) (t :form->bool)))
         ((((/\) :bool->bool->bool)
           ((((SUBSET) :(form->bool)->(form->bool)->bool)
             (t :form->bool)) (s :form->bool)))
          ((((=) :(form->bool)->(form->bool)->bool)
            ((((INSERT) :form->(form->bool)->form->bool) (x :form))
             (s' :form->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (t :form->bool))) ((SKOLEM :form->form) (p :form)))))))))))))) [7]
    proof
      assume (s':form->bool) SUBSET
             {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)}
             ==> (?(t:form->bool).
                      (FINITE:(form->bool)->bool) (t:form->bool) /\
                      (t:form->bool) SUBSET (s:form->bool) /\
                      (s':form->bool) =
                      {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                      (t:form->bool)}) [8];
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(form->bool)->(form->bool)->bool)
          (s' :form->bool))
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((IN) :form->(form->bool)->bool) (p :form))
                (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
       ((((==>) :bool->bool->bool)
         ((((IN) :form->(form->bool)->bool) (x :form))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
        ((((==>) :bool->bool->bool)
          (((?) :((form->bool)->bool)->bool)
           (\(t :form->bool).
            ((((/\) :bool->bool->bool)
              ((FINITE :(form->bool)->bool) (t :form->bool)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (t :form->bool)) (s :form->bool)))
              ((((=) :(form->bool)->(form->bool)->bool)
                (s' :form->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (t :form->bool)))
                    ((SKOLEM :form->form) (p :form)))))))))))))
         (((?) :((form->bool)->bool)->bool)
          (\(t :form->bool).
           ((((/\) :bool->bool->bool)
             ((FINITE :(form->bool)->bool) (t :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (t :form->bool)) (s :form->bool)))
             ((((=) :(form->bool)->(form->bool)->bool)
               ((((INSERT) :form->(form->bool)->form->bool) (x :form))
                (s' :form->bool)))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (t :form->bool)))
                   ((SKOLEM :form->form) (p :form))))))))))))))) [9]
      proof
        assume (s':form->bool) SUBSET
               {(SKOLEM:form->form) (p:form) | (p:form) IN
                                               (s:form->bool)} [10];
        assume (x:form) IN
               {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)} [11];
        !(t0:form->bool).
            (s':form->bool) =
            {(SKOLEM:form->form) (p:form) | (p:form) IN (t0:form->bool)}
            ==> (t0:form->bool) SUBSET (s:form->bool)
            ==> (FINITE:(form->bool)->bool) (t0:form->bool)
            ==> (?(t:form->bool).
                     (FINITE:(form->bool)->bool) (t:form->bool) /\
                     (t:form->bool) SUBSET (s:form->bool) /\
                     (x:form) INSERT (s':form->bool) =
                     {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                     (t:form->bool)}) [12]
        proof
          let t0 be form->bool;
          assume (s':form->bool) =
                 {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                 (t0:form->bool)} [13];
          assume (t0:form->bool) SUBSET (s:form->bool) [14];
          assume (FINITE:(form->bool)->bool) (t0:form->bool) [15];
          (x:form) =
          (SKOLEM:form->form)
          (@(p:form).
               (p:form) IN (s:form->bool) /\
               (x:form) = (SKOLEM:form->form) (p:form))
          ==> (@(p:form).
                   (p:form) IN (s:form->bool) /\
                   (x:form) = (SKOLEM:form->form) (p:form)) IN
              (s:form->bool)
          ==> (@(p:form).
                   (p:form) IN (s:form->bool) /\
                   (x:form) = (SKOLEM:form->form) (p:form)) IN
              (s:form->bool) /\
              (x:form) INSERT
              {(SKOLEM:form->form) (p:form) | (p:form) IN
                                              (t0:form->bool)} =
              {(SKOLEM:form->form) (p:form) | (p:form) IN
                                              (@(p:form).
                                                   (p:form) IN
                                                   (s:form->bool) /\
                                                   (x:form) =
                                                   (SKOLEM:form->form)
                                                   (p:form)) INSERT
                                              (t0:form->bool)} [16]
          proof
            assume (x:form) =
                   (SKOLEM:form->form)
                   (@(p:form).
                        (p:form) IN (s:form->bool) /\
                        (x:form) = (SKOLEM:form->form) (p:form)) [17];
            assume (@(p:form).
                      (p:form) IN (s:form->bool) /\
                      (x:form) = (SKOLEM:form->form) (p:form)) IN
                   (s:form->bool) [18];
            (x:form) INSERT (s':form->bool) =
            (x:form) INSERT (s':form->bool) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REFL_TAC),8,11,10,15,14,18;
            ((((=) :(form->bool)->(form->bool)->bool)
              ((((INSERT) :form->(form->bool)->form->bool) (x :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (t0 :form->bool)))
                    ((SKOLEM :form->form) (p :form)))))))))
             ((((INSERT) :form->(form->bool)->form->bool)
               ((SKOLEM :form->form)
                (((@) :(form->bool)->form)
                 (\(p :form).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((((=) :form->form->bool) (x :form))
                    ((SKOLEM :form->form) (p :form))))))))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (t0 :form->bool)))
                   ((SKOLEM :form->form) (p :form))))))))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM))),8,11,10,15,14,13,18,17,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"{SKOLEM p | p IN x INSERT s} =\\n     (SKOLEM x) INSERT {SKOLEM p | p IN s}\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT]) (SET_TAC []))) in\nASM_REWRITE_TAC [lemma2]"),8,11,10,15,14,13,18,17,20;
          (@(p:form).
               (p:form) IN (s:form->bool) /\
               (x:form) = (SKOLEM:form->form) (p:form)) IN
          (s:form->bool) /\
          (x:form) =
          (SKOLEM:form->form)
          (@(p:form).
               (p:form) IN (s:form->bool) /\
               (x:form) = (SKOLEM:form->form) (p:form))
          ==> (@(p:form).
                   (p:form) IN (s:form->bool) /\
                   (x:form) = (SKOLEM:form->form) (p:form)) IN
              (s:form->bool) /\
              (x:form) INSERT
              {(SKOLEM:form->form) (p:form) | (p:form) IN
                                              (t0:form->bool)} =
              {(SKOLEM:form->form) (p:form) | (p:form) IN
                                              (@(p:form).
                                                   (p:form) IN
                                                   (s:form->bool) /\
                                                   (x:form) =
                                                   (SKOLEM:form->form)
                                                   (p:form)) INSERT
                                              (t0:form->bool)} [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,11,10,15,14,13,16;
          (?(p:form).
               (p:form) IN (s:form->bool) /\
               (x:form) = (SKOLEM:form->form) (p:form))
          ==> (@(p:form).
                   (p:form) IN (s:form->bool) /\
                   (x:form) = (SKOLEM:form->form) (p:form)) IN
              (s:form->bool) /\
              (x:form) INSERT
              {(SKOLEM:form->form) (p:form) | (p:form) IN
                                              (t0:form->bool)} =
              {(SKOLEM:form->form) (p:form) | (p:form) IN
                                              (@(p:form).
                                                   (p:form) IN
                                                   (s:form->bool) /\
                                                   (x:form) =
                                                   (SKOLEM:form->form)
                                                   (p:form)) INSERT
                                              (t0:form->bool)} [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC SELECT_RULE)),8,11,10,15,14,13,21;
          {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)}
          (x:form)
          ==> (@(p:form).
                   (p:form) IN (s:form->bool) /\
                   (x:form) = (SKOLEM:form->form) (p:form)) IN
              (s:form->bool) /\
              (x:form) INSERT
              {(SKOLEM:form->form) (p:form) | (p:form) IN
                                              (t0:form->bool)} =
              {(SKOLEM:form->form) (p:form) | (p:form) IN
                                              (@(p:form).
                                                   (p:form) IN
                                                   (s:form->bool) /\
                                                   (x:form) =
                                                   (SKOLEM:form->form)
                                                   (p:form)) INSERT
                                              (t0:form->bool)} [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (REWRITE_RULE [IN_ELIM_THM]))),8,11,10,15,14,13,22;
          (@(p:form).
               (p:form) IN (s:form->bool) /\
               (x:form) = (SKOLEM:form->form) (p:form)) IN
          (s:form->bool) /\
          (x:form) INSERT
          {(SKOLEM:form->form) (p:form) | (p:form) IN (t0:form->bool)} =
          {(SKOLEM:form->form) (p:form) | (p:form) IN
                                          (@(p:form).
                                               (p:form) IN
                                               (s:form->bool) /\
                                               (x:form) =
                                               (SKOLEM:form->form)
                                               (p:form)) INSERT
                                          (t0:form->bool)} [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN]))),8,11,10,15,14,13,23;
          (FINITE:(form->bool)->bool)
          ((@(p:form).
                (p:form) IN (s:form->bool) /\
                (x:form) = (SKOLEM:form->form) (p:form)) INSERT
           (t0:form->bool)) /\
          (@(p:form).
               (p:form) IN (s:form->bool) /\
               (x:form) = (SKOLEM:form->form) (p:form)) INSERT
          (t0:form->bool) SUBSET
          (s:form->bool) /\
          (x:form) INSERT (s':form->bool) =
          {(SKOLEM:form->form) (p:form) | (p:form) IN
                                          (@(p:form).
                                               (p:form) IN
                                               (s:form->bool) /\
                                               (x:form) =
                                               (SKOLEM:form->form)
                                               (p:form)) INSERT
                                          (t0:form->bool)} [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(a INSERT s) SUBSET t <=> a IN t /\\\\ s SUBSET t\"),\n      (SET_TAC [])) in\nASM_REWRITE_TAC [FINITE_INSERT; lemma]"),8,11,10,15,14,13,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(@p. p IN s /\\ (x = SKOLEM p)) INSERT t0")),8,11,10,15,14,13,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t0:form->bool") STRIP_ASSUME_TAC)),8,11,10,12;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((IN) :form->(form->bool)->bool) (x :form))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
         ((((SUBSET) :(form->bool)->(form->bool)->bool)
           (s' :form->bool))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (s :form->bool))) ((SKOLEM :form->form) (p :form))))))))))
       (((?) :((form->bool)->bool)->bool)
        (\(t :form->bool).
         ((((/\) :bool->bool->bool)
           ((FINITE :(form->bool)->bool) (t :form->bool)))
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(form->bool)->(form->bool)->bool)
              (t :form->bool)) (s :form->bool)))
           ((((=) :(form->bool)->(form->bool)->bool)
             ((((INSERT) :form->(form->bool)->form->bool) (x :form))
              (s' :form->bool)))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (t :form->bool))) ((SKOLEM :form->form) (p :form))))))))))))) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th ->
     then_ (STRIP_ASSUME_TAC th) (ANTE_RES_THEN MP_TAC (CONJUNCT2 th)))),8,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(a INSERT s) SUBSET t <=> a IN t /\\\\ s SUBSET t\"),\n      (SET_TAC [])) in\nREWRITE_TAC [lemma]"),8,26;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),7;
  ((((/\) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((SUBSET) :(form->bool)->(form->bool)->bool)
        (EMPTY :form->bool))
       ((GSPEC :(form->bool)->form->bool)
        (\(v :form).
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((SETSPEC :form->bool->form->bool) (v :form))
             ((((IN) :form->(form->bool)->bool) (p :form))
              (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
     (((?) :((form->bool)->bool)->bool)
      (\(t :form->bool).
       ((((/\) :bool->bool->bool)
         ((FINITE :(form->bool)->bool) (t :form->bool)))
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            (t :form->bool)) (s :form->bool)))
         ((((=) :(form->bool)->(form->bool)->bool) (EMPTY :form->bool))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (t :form->bool))) ((SKOLEM :form->form) (p :form))))))))))))))
   (((!) :(form->bool)->bool)
    (\(x :form).
     (((!) :((form->bool)->bool)->bool)
      (\(s' :form->bool).
       ((((==>) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           ((((SUBSET) :(form->bool)->(form->bool)->bool)
             (s' :form->bool))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
          (((?) :((form->bool)->bool)->bool)
           (\(t :form->bool).
            ((((/\) :bool->bool->bool)
              ((FINITE :(form->bool)->bool) (t :form->bool)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(form->bool)->(form->bool)->bool)
                 (t :form->bool)) (s :form->bool)))
              ((((=) :(form->bool)->(form->bool)->bool)
                (s' :form->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (t :form->bool)))
                    ((SKOLEM :form->form) (p :form))))))))))))))
        ((((==>) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            ((((INSERT) :form->(form->bool)->form->bool) (x :form))
             (s' :form->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
         (((?) :((form->bool)->bool)->bool)
          (\(t :form->bool).
           ((((/\) :bool->bool->bool)
             ((FINITE :(form->bool)->bool) (t :form->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (t :form->bool)) (s :form->bool)))
             ((((=) :(form->bool)->(form->bool)->bool)
               ((((INSERT) :form->(form->bool)->form->bool) (x :form))
                (s' :form->bool)))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (t :form->bool)))
                   ((SKOLEM :form->form) (p :form))))))))))))))))))) [27]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT),27;
|miz}));;

let VALUATION_EXISTS = Miz3_inline.prove
 (`!M. ~(Dom(M) = EMPTY) ==> ?v:num->A. valuation(M) v`,
  ("@binding:Logic/canon.ml:89:4:VALUATION_EXISTS:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
      {})
    ==> (?(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)) [1]
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  !(a:A).
      (a:A) IN
      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ==> (?(v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)) [2]
  proof
    let a be A;
    assume (a:A) IN
           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [3];
    (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (\(x:num). (a:A)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [valuation]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\x:num. a:A")),3,4;
  (?(x:A).
       (x:A) IN
       (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
  ==> (?(v:num->A).
           (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:A"))),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY]),5;
|miz}));;

let HOLDS_ITLIST_EXISTS = Miz3_inline.prove
 (`!M xs v. holds M v (ITLIST ?? xs p) <=>
            ?as. (LENGTH as = LENGTH xs) /\
                 ALL (Dom M) as /\
                 holds M
                   (ITLIST valmod (REVERSE (MAP2 (\x a:A. (x,a)) xs as)) v)
                   p`,
  ("@binding:Logic/canon.ml:96:4:HOLDS_ITLIST_EXISTS:0", {miz|parameter p be form;
!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) (xs:(num)list) 
    (v:num->A).
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((ITLIST:(num->form->form)->(num)list->form->form)
     (?? :num->form->form)
     (xs:(num)list)
    (p:form)) =
    (?(as:(A)list).
         (LENGTH:(A)list->num) (as:(A)list) =
         (LENGTH:(num)list->num) (xs:(num)list) /\
         (ALL:(A->bool)->(A)list->bool)
         ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
         (as:(A)list) /\
         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
          (valmod:num#A->(num->A)->num->A)
          ((REVERSE:(num#A)list->(num#A)list)
          ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
           (\(x:num) (a:A). (x:num),(a:A))
           (xs:(num)list)
          (as:(A)list)))
         (v:num->A))
         (p:form)) [1]
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  !(v:num->A).
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      (p:form) =
      (?(as:(A)list).
           (LENGTH:(A)list->num) (as:(A)list) = 0 /\
           (ALL:(A->bool)->(A)list->bool)
           ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
           (as:(A)list) /\
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p:form)) [2] by MESON_TAC [ALL; LENGTH];
  !(v:num->A).
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (?? :num->form->form)
       []
      (p:form)) =
      (?(as:(A)list).
           (LENGTH:(A)list->num) (as:(A)list) =
           (LENGTH:(num)list->num) [] /\
           (ALL:(A->bool)->(A)list->bool)
           ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
           (as:(A)list) /\
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
            (valmod:num#A->(num->A)->num->A)
            ((REVERSE:(num#A)list->(num#A)list)
            ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
             (\(x:num) (a:A). (x:num),(a:A))
             []
            (as:(A)list)))
           (v:num->A))
           (p:form)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [HOLDS; LENGTH; ITLIST; MAP2_DEF; HD; TL; REVERSE; APPEND]),2;
  !(h:num) (t:(num)list).
      (!(v:num->A).
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (?? :num->form->form)
            (t:(num)list)
           (p:form)) =
           (?(as:(A)list).
                (LENGTH:(A)list->num) (as:(A)list) =
                (LENGTH:(num)list->num) (t:(num)list) /\
                (ALL:(A->bool)->(A)list->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                (as:(A)list) /\
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                 (valmod:num#A->(num->A)->num->A)
                 ((REVERSE:(num#A)list->(num#A)list)
                 ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                  (\(x:num) (a:A). (x:num),(a:A))
                  (t:(num)list)
                 (as:(A)list)))
                (v:num->A))
                (p:form)))
      ==> (!(v:num->A).
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((ITLIST:(num->form->form)->(num)list->form->form)
                (?? :num->form->form)
                ((CONS:num->(num)list->(num)list) (h:num)
                (t:(num)list))
               (p:form)) =
               (?(as:(A)list).
                    (LENGTH:(A)list->num) (as:(A)list) =
                    (LENGTH:(num)list->num)
                    ((CONS:num->(num)list->(num)list) (h:num)
                    (t:(num)list)) /\
                    (ALL:(A->bool)->(A)list->bool)
                    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                    (as:(A)list) /\
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                     (valmod:num#A->(num->A)->num->A)
                     ((REVERSE:(num#A)list->(num#A)list)
                     ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                      (\(x:num) (a:A). (x:num),(a:A))
                      ((CONS:num->(num)list->(num)list) (h:num)
                      (t:(num)list))
                     (as:(A)list)))
                    (v:num->A))
                    (p:form))) [4]
  proof
    let h be num;
    let t be (num)list;
    assume !(v:num->A).
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((ITLIST:(num->form->form)->(num)list->form->form)
                (?? :num->form->form)
                (t:(num)list)
               (p:form)) =
               (?(as:(A)list).
                    (LENGTH:(A)list->num) (as:(A)list) =
                    (LENGTH:(num)list->num) (t:(num)list) /\
                    (ALL:(A->bool)->(A)list->bool)
                    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                    (as:(A)list) /\
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                     (valmod:num#A->(num->A)->num->A)
                     ((REVERSE:(num#A)list->(num#A)list)
                     ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                      (\(x:num) (a:A). (x:num),(a:A))
                      (t:(num)list)
                     (as:(A)list)))
                    (v:num->A))
                    (p:form)) [5];
    !(v:num->A).
        (?(a:A).
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (a:A) /\
             (?(as:(A)list).
                  (LENGTH:(A)list->num) (as:(A)list) =
                  (LENGTH:(num)list->num) (t:(num)list) /\
                  (ALL:(A->bool)->(A)list->bool)
                  ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                  (as:(A)list) /\
                  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                   (valmod:num#A->(num->A)->num->A)
                   ((REVERSE:(num#A)list->(num#A)list)
                   ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                    (\(x:num) (a:A). (x:num),(a:A))
                    (t:(num)list)
                   (as:(A)list)))
                  ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                  (v:num->A)))
                  (p:form))) =
        (?(as:(A)list).
             (LENGTH:(A)list->num) (as:(A)list) =
             (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
             (ALL:(A->bool)->(A)list->bool)
             ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             (as:(A)list) /\
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
              (valmod:num#A->(num->A)->num->A)
              ((REVERSE:(num#A)list->(num#A)list)
              ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
               (\(x:num) (a:A). (x:num),(a:A))
               (t:(num)list)
              ((TL:(A)list->(A)list) (as:(A)list))))
             ((valmod:num#A->(num->A)->num->A)
              ((h:num),(HD:(A)list->A) (as:(A)list))
             (v:num->A)))
             (p:form)) [6]
    proof
      let v be num->A;
      !(a:A).
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (a:A)
          ==> (?(as:(A)list).
                   (LENGTH:(A)list->num) (as:(A)list) =
                   (LENGTH:(num)list->num) (t:(num)list) /\
                   (ALL:(A->bool)->(A)list->bool)
                   ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                   (as:(A)list) /\
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                    (valmod:num#A->(num->A)->num->A)
                    ((REVERSE:(num#A)list->(num#A)list)
                    ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                     (\(x:num) (a:A). (x:num),(a:A))
                     (t:(num)list)
                    (as:(A)list)))
                   ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                   (v:num->A)))
                   (p:form))
          ==> (?(as:(A)list).
                   (LENGTH:(A)list->num) (as:(A)list) =
                   (SUC:num->num)
                   ((LENGTH:(num)list->num) (t:(num)list)) /\
                   (ALL:(A->bool)->(A)list->bool)
                   ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                   (as:(A)list) /\
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                    (valmod:num#A->(num->A)->num->A)
                    ((REVERSE:(num#A)list->(num#A)list)
                    ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                     (\(x:num) (a:A). (x:num),(a:A))
                     (t:(num)list)
                    ((TL:(A)list->(A)list) (as:(A)list))))
                   ((valmod:num#A->(num->A)->num->A)
                    ((h:num),(HD:(A)list->A) (as:(A)list))
                   (v:num->A)))
                   (p:form)) [7]
      proof
        let a be A;
        assume (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (a:A) [8];
        !(as:(A)list).
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
             (valmod:num#A->(num->A)->num->A)
             ((REVERSE:(num#A)list->(num#A)list)
             ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
              (\(x:num) (a:A). (x:num),(a:A))
              (t:(num)list)
             (as:(A)list)))
            ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
            (v:num->A)))
            (p:form)
            ==> (ALL:(A->bool)->(A)list->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                (as:(A)list)
            ==> (LENGTH:(A)list->num) (as:(A)list) =
                (LENGTH:(num)list->num) (t:(num)list)
            ==> (?(as:(A)list).
                     (LENGTH:(A)list->num) (as:(A)list) =
                     (SUC:num->num)
                     ((LENGTH:(num)list->num) (t:(num)list)) /\
                     (ALL:(A->bool)->(A)list->bool)
                     ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                     (as:(A)list) /\
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                      (valmod:num#A->(num->A)->num->A)
                      ((REVERSE:(num#A)list->(num#A)list)
                      ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                       (\(x:num) (a:A). (x:num),(a:A))
                       (t:(num)list)
                      ((TL:(A)list->(A)list) (as:(A)list))))
                     ((valmod:num#A->(num->A)->num->A)
                      ((h:num),(HD:(A)list->A) (as:(A)list))
                     (v:num->A)))
                     (p:form)) [9]
        proof
          let as be (A)list;
          assume (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                  (valmod:num#A->(num->A)->num->A)
                  ((REVERSE:(num#A)list->(num#A)list)
                  ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                   (\(x:num) (a:A). (x:num),(a:A))
                   (t:(num)list)
                  (as:(A)list)))
                 ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                 (v:num->A)))
                 (p:form) [10];
          assume (ALL:(A->bool)->(A)list->bool)
                 ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (as:(A)list) [11];
          assume (LENGTH:(A)list->num) (as:(A)list) =
                 (LENGTH:(num)list->num) (t:(num)list) [12];
          (LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (a:A) (as:(A)list)) =
          (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
          (ALL:(A->bool)->(A)list->bool)
          ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
          ((CONS:A->(A)list->(A)list) (a:A) (as:(A)list)) /\
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
           (valmod:num#A->(num->A)->num->A)
           ((REVERSE:(num#A)list->(num#A)list)
           ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
            (\(x:num) (a:A). (x:num),(a:A))
            (t:(num)list)
           ((TL:(A)list->(A)list)
           ((CONS:A->(A)list->(A)list) (a:A) (as:(A)list)))))
          ((valmod:num#A->(num->A)->num->A)
           ((h:num),
            (HD:(A)list->A)
            ((CONS:A->(A)list->(A)list) (a:A) (as:(A)list)))
          (v:num->A)))
          (p:form) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL; TL; HD; LENGTH]),5,8,12,11,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CONS (a:A) as")),5,8,12,11,10,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "as:A list") STRIP_ASSUME_TAC)),5,8,9;
      (?(a:A).
           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (a:A) /\
           (?(as:(A)list).
                (LENGTH:(A)list->num) (as:(A)list) =
                (LENGTH:(num)list->num) (t:(num)list) /\
                (ALL:(A->bool)->(A)list->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                (as:(A)list) /\
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                 (valmod:num#A->(num->A)->num->A)
                 ((REVERSE:(num#A)list->(num#A)list)
                 ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                  (\(x:num) (a:A). (x:num),(a:A))
                  (t:(num)list)
                 (as:(A)list)))
                ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                (v:num->A)))
                (p:form)))
      ==> (?(as:(A)list).
               (LENGTH:(A)list->num) (as:(A)list) =
               (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
               (ALL:(A->bool)->(A)list->bool)
               ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               (as:(A)list) /\
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                (valmod:num#A->(num->A)->num->A)
                ((REVERSE:(num#A)list->(num#A)list)
                ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                 (\(x:num) (a:A). (x:num),(a:A))
                 (t:(num)list)
                ((TL:(A)list->(A)list) (as:(A)list))))
               ((valmod:num#A->(num->A)->num->A)
                ((h:num),(HD:(A)list->A) (as:(A)list))
               (v:num->A)))
               (p:form)) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "a:A") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,7;
      (LENGTH:(A)list->num) [] =
      (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
      (ALL:(A->bool)->(A)list->bool)
      ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
      [] /\
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
       (valmod:num#A->(num->A)->num->A)
       ((REVERSE:(num#A)list->(num#A)list)
       ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
        (\(x:num) (a:A). (x:num),(a:A))
        (t:(num)list)
       ((TL:(A)list->(A)list) [])))
      ((valmod:num#A->(num->A)->num->A) ((h:num),(HD:(A)list->A) [])
      (v:num->A)))
      (p:form)
      ==> (?(a:A).
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (a:A) /\
               (?(as:(A)list).
                    (LENGTH:(A)list->num) (as:(A)list) =
                    (LENGTH:(num)list->num) (t:(num)list) /\
                    (ALL:(A->bool)->(A)list->bool)
                    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                    (as:(A)list) /\
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                     (valmod:num#A->(num->A)->num->A)
                     ((REVERSE:(num#A)list->(num#A)list)
                     ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                      (\(x:num) (a:A). (x:num),(a:A))
                      (t:(num)list)
                     (as:(A)list)))
                    ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                    (v:num->A)))
                    (p:form))) [15]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LENGTH; NOT_SUC]),5;
      !(h':A) (t':(A)list).
          ((LENGTH:(A)list->num) (t':(A)list) =
           (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
           (ALL:(A->bool)->(A)list->bool)
           ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
           (t':(A)list) /\
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
            (valmod:num#A->(num->A)->num->A)
            ((REVERSE:(num#A)list->(num#A)list)
            ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
             (\(x:num) (a:A). (x:num),(a:A))
             (t:(num)list)
            ((TL:(A)list->(A)list) (t':(A)list))))
           ((valmod:num#A->(num->A)->num->A)
            ((h:num),(HD:(A)list->A) (t':(A)list))
           (v:num->A)))
           (p:form)
           ==> (?(a:A).
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (a:A) /\
                    (?(as:(A)list).
                         (LENGTH:(A)list->num) (as:(A)list) =
                         (LENGTH:(num)list->num) (t:(num)list) /\
                         (ALL:(A->bool)->(A)list->bool)
                         ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                         (as:(A)list) /\
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                          (valmod:num#A->(num->A)->num->A)
                          ((REVERSE:(num#A)list->(num#A)list)
                          ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                           (\(x:num) (a:A). (x:num),(a:A))
                           (t:(num)list)
                          (as:(A)list)))
                         ((valmod:num#A->(num->A)->num->A)
                          ((h:num),(a:A))
                         (v:num->A)))
                         (p:form))))
          ==> (LENGTH:(A)list->num)
              ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) =
              (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
              (ALL:(A->bool)->(A)list->bool)
              ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
              ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) /\
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
               (valmod:num#A->(num->A)->num->A)
               ((REVERSE:(num#A)list->(num#A)list)
               ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                (\(x:num) (a:A). (x:num),(a:A))
                (t:(num)list)
               ((TL:(A)list->(A)list)
               ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)))))
              ((valmod:num#A->(num->A)->num->A)
               ((h:num),
                (HD:(A)list->A)
                ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)))
              (v:num->A)))
              (p:form)
          ==> (?(a:A).
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (a:A) /\
                   (?(as:(A)list).
                        (LENGTH:(A)list->num) (as:(A)list) =
                        (LENGTH:(num)list->num) (t:(num)list) /\
                        (ALL:(A->bool)->(A)list->bool)
                        ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                        (as:(A)list) /\
                        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                         (valmod:num#A->(num->A)->num->A)
                         ((REVERSE:(num#A)list->(num#A)list)
                         ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                          (\(x:num) (a:A). (x:num),(a:A))
                          (t:(num)list)
                         (as:(A)list)))
                        ((valmod:num#A->(num->A)->num->A)
                         ((h:num),(a:A))
                        (v:num->A)))
                        (p:form))) [16]
      proof
        let h' be A;
        let t' be (A)list;
        assume (LENGTH:(A)list->num) (t':(A)list) =
               (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
               (ALL:(A->bool)->(A)list->bool)
               ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               (t':(A)list) /\
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                (valmod:num#A->(num->A)->num->A)
                ((REVERSE:(num#A)list->(num#A)list)
                ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                 (\(x:num) (a:A). (x:num),(a:A))
                 (t:(num)list)
                ((TL:(A)list->(A)list) (t':(A)list))))
               ((valmod:num#A->(num->A)->num->A)
                ((h:num),(HD:(A)list->A) (t':(A)list))
               (v:num->A)))
               (p:form)
               ==> (?(a:A).
                        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (a:A) /\
                        (?(as:(A)list).
                             (LENGTH:(A)list->num) (as:(A)list) =
                             (LENGTH:(num)list->num) (t:(num)list) /\
                             (ALL:(A->bool)->(A)list->bool)
                             ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                             (as:(A)list) /\
                             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                              (valmod:num#A->(num->A)->num->A)
                              ((REVERSE:(num#A)list->(num#A)list)
                              ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                               (\(x:num) (a:A). (x:num),(a:A))
                               (t:(num)list)
                              (as:(A)list)))
                             ((valmod:num#A->(num->A)->num->A)
                              ((h:num),(a:A))
                             (v:num->A)))
                             (p:form))) [17];
        (LENGTH:(A)list->num) (t':(A)list) =
        (LENGTH:(num)list->num) (t:(num)list) /\
        ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (h':A) /\
         (ALL:(A->bool)->(A)list->bool)
         ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
         (t':(A)list)) /\
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
         (valmod:num#A->(num->A)->num->A)
         ((REVERSE:(num#A)list->(num#A)list)
         ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
          (\(x:num) (a:A). (x:num),(a:A))
          (t:(num)list)
         (t':(A)list)))
        ((valmod:num#A->(num->A)->num->A) ((h:num),(h':A)) (v:num->A)))
        (p:form)
        ==> (?(a:A).
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (a:A) /\
                 (?(as:(A)list).
                      (LENGTH:(A)list->num) (as:(A)list) =
                      (LENGTH:(num)list->num) (t:(num)list) /\
                      (ALL:(A->bool)->(A)list->bool)
                      ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                      (as:(A)list) /\
                      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                       (valmod:num#A->(num->A)->num->A)
                       ((REVERSE:(num#A)list->(num#A)list)
                       ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                        (\(x:num) (a:A). (x:num),(a:A))
                        (t:(num)list)
                       (as:(A)list)))
                      ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                      (v:num->A)))
                      (p:form))) [18]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),5,17;
        (SUC:num->num) ((LENGTH:(A)list->num) (t':(A)list)) =
        (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
        (ALL:(A->bool)->(A)list->bool)
        ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) /\
        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
         (valmod:num#A->(num->A)->num->A)
         ((REVERSE:(num#A)list->(num#A)list)
         ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
          (\(x:num) (a:A). (x:num),(a:A))
          (t:(num)list)
         ((TL:(A)list->(A)list)
         ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)))))
        ((valmod:num#A->(num->A)->num->A)
         ((h:num),
          (HD:(A)list->A)
          ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)))
        (v:num->A)))
        (p:form)
        ==> (?(a:A).
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (a:A) /\
                 (?(as:(A)list).
                      (LENGTH:(A)list->num) (as:(A)list) =
                      (LENGTH:(num)list->num) (t:(num)list) /\
                      (ALL:(A->bool)->(A)list->bool)
                      ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                      (as:(A)list) /\
                      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                       (valmod:num#A->(num->A)->num->A)
                       ((REVERSE:(num#A)list->(num#A)list)
                       ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                        (\(x:num) (a:A). (x:num),(a:A))
                        (t:(num)list)
                       (as:(A)list)))
                      ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                      (v:num->A)))
                      (p:form))) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; SUC_INJ; HD; TL]),5,17,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH; NOT_SUC]),5,17,19;
      !(as:(A)list).
          (LENGTH:(A)list->num) (as:(A)list) =
          (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
          (ALL:(A->bool)->(A)list->bool)
          ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
          (as:(A)list) /\
          (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
           (valmod:num#A->(num->A)->num->A)
           ((REVERSE:(num#A)list->(num#A)list)
           ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
            (\(x:num) (a:A). (x:num),(a:A))
            (t:(num)list)
           ((TL:(A)list->(A)list) (as:(A)list))))
          ((valmod:num#A->(num->A)->num->A)
           ((h:num),(HD:(A)list->A) (as:(A)list))
          (v:num->A)))
          (p:form)
          ==> (?(a:A).
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (a:A) /\
                   (?(as:(A)list).
                        (LENGTH:(A)list->num) (as:(A)list) =
                        (LENGTH:(num)list->num) (t:(num)list) /\
                        (ALL:(A->bool)->(A)list->bool)
                        ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                        (as:(A)list) /\
                        (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                         (valmod:num#A->(num->A)->num->A)
                         ((REVERSE:(num#A)list->(num#A)list)
                         ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                          (\(x:num) (a:A). (x:num),(a:A))
                          (t:(num)list)
                         (as:(A)list)))
                        ((valmod:num#A->(num->A)->num->A)
                         ((h:num),(a:A))
                        (v:num->A)))
                        (p:form))) [20]
        by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),5,15,16;
      (?(as:(A)list).
           (LENGTH:(A)list->num) (as:(A)list) =
           (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
           (ALL:(A->bool)->(A)list->bool)
           ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
           (as:(A)list) /\
           (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
            (valmod:num#A->(num->A)->num->A)
            ((REVERSE:(num#A)list->(num#A)list)
            ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
             (\(x:num) (a:A). (x:num),(a:A))
             (t:(num)list)
            ((TL:(A)list->(A)list) (as:(A)list))))
           ((valmod:num#A->(num->A)->num->A)
            ((h:num),(HD:(A)list->A) (as:(A)list))
           (v:num->A)))
           (p:form))
      ==> (?(a:A).
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (a:A) /\
               (?(as:(A)list).
                    (LENGTH:(A)list->num) (as:(A)list) =
                    (LENGTH:(num)list->num) (t:(num)list) /\
                    (ALL:(A->bool)->(A)list->bool)
                    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                    (as:(A)list) /\
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                     (valmod:num#A->(num->A)->num->A)
                     ((REVERSE:(num#A)list->(num#A)list)
                     ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                      (\(x:num) (a:A). (x:num),(a:A))
                      (t:(num)list)
                     (as:(A)list)))
                    ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                    (v:num->A)))
                    (p:form))) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,20;
    qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),5,14,21;
    !(v:num->A).
        (?(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (?(as:(A)list).
                  (LENGTH:(A)list->num) (as:(A)list) =
                  (LENGTH:(num)list->num) (t:(num)list) /\
                  (ALL:(A->bool)->(A)list->bool)
                  ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                  (as:(A)list) /\
                  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
                   (valmod:num#A->(num->A)->num->A)
                   ((REVERSE:(num#A)list->(num#A)list)
                   ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                    (\(x:num) (a:A). (x:num),(a:A))
                    (t:(num)list)
                   (as:(A)list)))
                  ((valmod:num#A->(num->A)->num->A) ((h:num),(a:A))
                  (v:num->A)))
                  (p:form))) =
        (?(as:(A)list).
             (LENGTH:(A)list->num) (as:(A)list) =
             (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) /\
             (ALL:(A->bool)->(A)list->bool)
             ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             (as:(A)list) /\
             (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             ((ITLIST:(num#A->(num->A)->num->A)->(num#A)list->(num->A)->num->A)
              (valmod:num#A->(num->A)->num->A)
              ((APPEND:(num#A)list->(num#A)list->(num#A)list)
               ((REVERSE:(num#A)list->(num#A)list)
               ((MAP2:(num->A->num#A)->(num)list->(A)list->(num#A)list)
                (\(x:num) (a:A). (x:num),(a:A))
                (t:(num)list)
               ((TL:(A)list->(A)list) (as:(A)list))))
              [(h:num),(HD:(A)list->A) (as:(A)list)])
             (v:num->A))
             (p:form)) [22]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST_EXTRA; IN]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [HOLDS; LENGTH; ITLIST; MAP2_DEF; HD; TL; REVERSE; APPEND]),5,22;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Canonical model based on the language of a set of formulas.               *)
(* ------------------------------------------------------------------------- *)

let canonical = new_definition
  `canonical (L:(num#num->bool)#(num#num->bool)) M <=>
       (Dom M = terms (FST L)) /\
       (!f. Fun(M) f = Fn f)`;;

(* ------------------------------------------------------------------------- *)
(* Mappings between models and propositional valuations.                     *)
(* ------------------------------------------------------------------------- *)

let prop_of_model = new_definition
  `prop_of_model M v (Atom p l) <=> holds M v (Atom p l)`;;

let canon_of_prop = new_definition
  `canon_of_prop (L:((num#num)->bool)#((num#num)->bool)) (d:form->bool) =
   terms(FST L),Fn,\p l. d(Atom p l)`;;

let PHOLDS_PROP_OF_MODEL = Miz3_inline.prove
 (`!p. qfree(p) ==> (pholds (prop_of_model M v) p <=> holds M v p)`,
  ("@binding:Logic/canon.ml:135:4:PHOLDS_PROP_OF_MODEL:0", {miz|parameter M be (?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool);
parameter v be num->?199856;
!(p:form).
    (qfree:form->bool) (p:form)
    ==> (pholds:(form->bool)->form->bool)
        ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
         (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
        (v:num->?199856))
        (p:form) =
        (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
        (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
        (v:num->?199856)
        (p:form) [1]
proof
  !(a0:num) (a1:(term)list).
      (prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
      (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
      (v:num->?199856)
      ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
      (Pred:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->num->(?199856)list->bool)
      (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
      (a0:num)
      ((MAP:(term->?199856)->(term)list->(?199856)list)
       ((termval:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->term->?199856)
        (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
       (v:num->?199856))
      (a1:(term)list)) [2] by REWRITE_TAC [prop_of_model; holds];
  !(a0:form) (a1:form).
      ((qfree:form->bool) (a0:form)
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856))
           (a0:form) =
           (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
           (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856)
           (a0:form)) /\
      ((qfree:form->bool) (a1:form)
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856))
           (a1:form) =
           (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
           (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856)
           (a1:form))
      ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
      ==> ((pholds:(form->bool)->form->bool)
           ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856))
           (a0:form)
           ==> (pholds:(form->bool)->form->bool)
               ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
                (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
               (v:num->?199856))
               (a1:form)) =
          ((holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
           (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856)
           (a0:form)
           ==> (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
               (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
               (v:num->?199856)
               (a1:form)) [3]
  proof
    let a0 a1 be form;
    ((qfree:form->bool) (a1:form)
     ==> (pholds:(form->bool)->form->bool)
         ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
          (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
         (v:num->?199856))
         (a1:form) =
         (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
         (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
         (v:num->?199856)
         (a1:form))
    ==> ((qfree:form->bool) (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
              (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
             (v:num->?199856))
             (a0:form) =
             (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
             (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
             (v:num->?199856)
             (a0:form))
    ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
    ==> ((pholds:(form->bool)->form->bool)
         ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
          (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
         (v:num->?199856))
         (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
              (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
             (v:num->?199856))
             (a1:form)) =
        ((holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
         (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
         (v:num->?199856)
         (a0:form)
         ==> (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
             (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
             (v:num->?199856)
             (a1:form)) [4]
    proof
      assume (qfree:form->bool) (a1:form)
             ==> (pholds:(form->bool)->form->bool)
                 ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
                  (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
                 (v:num->?199856))
                 (a1:form) =
                 (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
                 (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
                 (v:num->?199856)
                 (a1:form) [5];
      assume (qfree:form->bool) (a0:form)
             ==> (pholds:(form->bool)->form->bool)
                 ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
                  (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
                 (v:num->?199856))
                 (a0:form) =
                 (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
                 (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
                 (v:num->?199856)
                 (a0:form) [6];
      ((holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
       (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
       (v:num->?199856)
       (a0:form)
       ==> (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
           (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856)
           (a1:form)) =
      ((holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
       (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
       (v:num->?199856)
       (a0:form)
       ==> (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
           (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856)
           (a1:form)) [7] by MIZ3_HOL_CONTEXT [""; ""] (REFL_TAC),6,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN SUBST1_TAC))),6,5,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
  (!(a0:num) (a1:(term)list).
       (prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
       (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
       (v:num->?199856)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
       (Pred:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->num->(?199856)list->bool)
       (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
       (a0:num)
       ((MAP:(term->?199856)->(term)list->(?199856)list)
        ((termval:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->term->?199856)
         (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
        (v:num->?199856))
       (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       ((qfree:form->bool) (a0:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
             (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856))
            (a0:form) =
            (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856)
            (a0:form)) /\
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
             (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856))
            (a1:form) =
            (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856)
            (a1:form))
       ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
       ==> ((pholds:(form->bool)->form->bool)
            ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
             (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856))
            (a0:form)
            ==> (pholds:(form->bool)->form->bool)
                ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
                 (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
                (v:num->?199856))
                (a1:form)) =
           ((holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856)
            (a0:form)
            ==> (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
                (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
                (v:num->?199856)
                (a1:form))) [8] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
  ((qfree:form->bool) (False:form)
   ==> (pholds:(form->bool)->form->bool)
       ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
        (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
       (v:num->?199856))
       (False:form) =
       (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
       (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
       (v:num->?199856)
       (False:form)) /\
  (!(a0:num) (a1:(term)list).
       (qfree:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856))
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
           (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
           (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856)
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       ((qfree:form->bool) (a0:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
             (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856))
            (a0:form) =
            (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856)
            (a0:form)) /\
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
             (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856))
            (a1:form) =
            (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856)
            (a1:form))
       ==> (qfree:form->bool) ((a0:form) --> (a1:form))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856))
           ((a0:form) --> (a1:form)) =
           (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
           (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856)
           ((a0:form) --> (a1:form))) /\
  (!(a0:num) (a1:form).
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
             (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856))
            (a1:form) =
            (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
            (v:num->?199856)
            (a1:form))
       ==> (qfree:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
            (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856))
           ((!! :num->form->form) (a0:num) (a1:form)) =
           (holds:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool)->(num->?199856)->form->bool)
           (M:(?199856->bool)#(num->(?199856)list->?199856)#(num->(?199856)list->bool))
           (v:num->?199856)
           ((!! :num->form->form) (a0:num) (a1:form))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [qfree; holds; pholds]),8;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),9;
|miz}));;

let PROP_OF_CANON_OF_PROP = Miz3_inline.prove
 (`!p l. prop_of_model (canon_of_prop L d) V (Atom p l) = d (Atom p l)`,
  ("@binding:Logic/canon.ml:143:4:PROP_OF_CANON_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
!(p:num) (l:(term)list).
    (prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     (L:(num#num->bool)#(num#num->bool))
    (d:form->bool))
    (V:num->term)
    ((Atom:num->(term)list->form) (p:num) (l:(term)list)) =
    (d:form->bool)
    ((Atom:num->(term)list->form) (p:num) (l:(term)list)) [1]
proof
  !(p:num) (l:(term)list).
      (d:form->bool)
      ((Atom:num->(term)list->form) (p:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
        ((terms:(num#num->bool)->term->bool)
         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
         (L:(num#num->bool)#(num#num->bool))),
         (Fn:num->(term)list->term),
         (\(p:num) (l:(term)list).
              (d:form->bool)
              ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
       (V:num->term))
      (l:(term)list))) =
      (d:form->bool)
      ((Atom:num->(term)list->form) (p:num) (l:(term)list)) [2]
  proof
    let p be num;
    let l be (term)list;
    (ALL:(term->bool)->(term)list->bool)
    (\(x:term).
         (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
         ((terms:(num#num->bool)->term->bool)
          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
          (L:(num#num->bool)#(num#num->bool))),
          (Fn:num->(term)list->term),
          (\(p:num) (l:(term)list).
               (d:form->bool)
               ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
         (V:num->term)
         (x:term) =
         (x:term))
    [] [3] by ASM_REWRITE_TAC [ALL];
    !(h:term) (t:(term)list).
        (ALL:(term->bool)->(term)list->bool)
        (\(x:term).
             (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
             ((terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              (L:(num#num->bool)#(num#num->bool))),
              (Fn:num->(term)list->term),
              (\(p:num) (l:(term)list).
                   (d:form->bool)
                   ((Atom:num->(term)list->form) (p:num)
                   (l:(term)list))))
             (V:num->term)
             (x:term) =
             (x:term))
        (t:(term)list)
        ==> (ALL:(term->bool)->(term)list->bool)
            (\(x:term).
                 (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((terms:(num#num->bool)->term->bool)
                  ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                  (L:(num#num->bool)#(num#num->bool))),
                  (Fn:num->(term)list->term),
                  (\(p:num) (l:(term)list).
                       (d:form->bool)
                       ((Atom:num->(term)list->form) (p:num)
                       (l:(term)list))))
                 (V:num->term)
                 (x:term) =
                 (x:term))
            ((CONS:term->(term)list->(term)list) (h:term)
            (t:(term)list)) [4]
    proof
      let h be term;
      let t be (term)list;
      assume (ALL:(term->bool)->(term)list->bool)
             (\(x:term).
                  (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((terms:(num#num->bool)->term->bool)
                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                   (L:(num#num->bool)#(num#num->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (l:(term)list).
                        (d:form->bool)
                        ((Atom:num->(term)list->form) (p:num)
                        (l:(term)list))))
                  (V:num->term)
                  (x:term) =
                  (x:term))
             (t:(term)list) [5];
      !(s:num) (l:(term)list).
          (ALL:(term->bool)->(term)list->bool)
          (\(t:term).
               (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               ((terms:(num#num->bool)->term->bool)
                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                (L:(num#num->bool)#(num#num->bool))),
                (Fn:num->(term)list->term),
                (\(p:num) (l:(term)list).
                     (d:form->bool)
                     ((Atom:num->(term)list->form) (p:num)
                     (l:(term)list))))
               (V:num->term)
               (t:term) =
               (t:term))
          (l:(term)list)
          ==> (Fn:num->(term)list->term) (s:num)
              ((MAP:(term->term)->(term)list->(term)list)
               ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((terms:(num#num->bool)->term->bool)
                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                 (L:(num#num->bool)#(num#num->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (l:(term)list).
                      (d:form->bool)
                      ((Atom:num->(term)list->form) (p:num)
                      (l:(term)list))))
               (V:num->term))
              (l:(term)list)) =
              (Fn:num->(term)list->term) (s:num) (l:(term)list) [6]
      proof
        let s be num;
        let l be (term)list;
        assume (ALL:(term->bool)->(term)list->bool)
               (\(t:term).
                    (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((terms:(num#num->bool)->term->bool)
                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                     (L:(num#num->bool)#(num#num->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (l:(term)list).
                          (d:form->bool)
                          ((Atom:num->(term)list->form) (p:num)
                          (l:(term)list))))
                    (V:num->term)
                    (t:term) =
                    (t:term))
               (l:(term)list) [7];
        (ALL:(term->bool)->(term)list->bool)
        (\(x:term).
             (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
             ((terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              (L:(num#num->bool)#(num#num->bool))),
              (Fn:num->(term)list->term),
              (\(p:num) (l:(term)list).
                   (d:form->bool)
                   ((Atom:num->(term)list->form) (p:num)
                   (l:(term)list))))
             (V:num->term)
             (x:term) =
             (x:term))
        (l:(term)list) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,7;
        (MAP:(term->term)->(term)list->(term)list)
        ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
         ((terms:(num#num->bool)->term->bool)
          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
          (L:(num#num->bool)#(num#num->bool))),
          (Fn:num->(term)list->term),
          (\(p:num) (l:(term)list).
               (d:form->bool)
               ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
        (V:num->term))
        (l:(term)list) =
        (l:(term)list) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MAP_EQ_DEGEN),5,7,8;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),5,7,9;
      (!(v:num).
           (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((terms:(num#num->bool)->term->bool)
            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
            (L:(num#num->bool)#(num#num->bool))),
            (Fn:num->(term)list->term),
            (\(p:num) (l:(term)list).
                 (d:form->bool)
                 ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
           (V:num->term)
           ((V:num->term) (v:num)) =
           (V:num->term) (v:num)) /\
      (!(s:num) (l:(term)list).
           (ALL:(term->bool)->(term)list->bool)
           (\(t:term).
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((terms:(num#num->bool)->term->bool)
                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                 (L:(num#num->bool)#(num#num->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (l:(term)list).
                      (d:form->bool)
                      ((Atom:num->(term)list->form) (p:num)
                      (l:(term)list))))
                (V:num->term)
                (t:term) =
                (t:term))
           (l:(term)list)
           ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               ((terms:(num#num->bool)->term->bool)
                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                (L:(num#num->bool)#(num#num->bool))),
                (Fn:num->(term)list->term),
                (\(p:num) (l:(term)list).
                     (d:form->bool)
                     ((Atom:num->(term)list->form) (p:num)
                     (l:(term)list))))
               (V:num->term)
               ((Fn:num->(term)list->term) (s:num) (l:(term)list)) =
               (Fn:num->(term)list->term) (s:num) (l:(term)list)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [termval; Fun_DEF]),5,6;
      !(t:term).
          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          ((terms:(num#num->bool)->term->bool)
           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
           (L:(num#num->bool)#(num#num->bool))),
           (Fn:num->(term)list->term),
           (\(p:num) (l:(term)list).
                (d:form->bool)
                ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
          (V:num->term)
          (t:term) =
          (t:term) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),5,10;
      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
      ((terms:(num#num->bool)->term->bool)
       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
       (L:(num#num->bool)#(num#num->bool))),
       (Fn:num->(term)list->term),
       (\(p:num) (l:(term)list).
            (d:form->bool)
            ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
      (V:num->term)
      (h:term) =
      (h:term) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:term"), (parse_term "t:term"))),5,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL]),5,12;
    !(l:(term)list).
        (ALL:(term->bool)->(term)list->bool)
        (\(x:term).
             (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
             ((terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              (L:(num#num->bool)#(num#num->bool))),
              (Fn:num->(term)list->term),
              (\(p:num) (l:(term)list).
                   (d:form->bool)
                   ((Atom:num->(term)list->form) (p:num)
                   (l:(term)list))))
             (V:num->term)
             (x:term) =
             (x:term))
        (l:(term)list) [13]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
    (ALL:(term->bool)->(term)list->bool)
    (\(x:term).
         (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
         ((terms:(num#num->bool)->term->bool)
          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
          (L:(num#num->bool)#(num#num->bool))),
          (Fn:num->(term)list->term),
          (\(p:num) (l:(term)list).
               (d:form->bool)
               ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
         (V:num->term)
         (x:term) =
         (x:term))
    (l:(term)list) [14]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:term list"), (parse_term "l:term list"))),13;
    (MAP:(term->term)->(term)list->(term)list)
    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
     ((terms:(num#num->bool)->term->bool)
      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
      (L:(num#num->bool)#(num#num->bool))),
      (Fn:num->(term)list->term),
      (\(p:num) (l:(term)list).
           (d:form->bool)
           ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
    (V:num->term))
    (l:(term)list) =
    (l:(term)list) [15]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MAP_EQ_DEGEN),14;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT AP_TERM_TAC),15;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prop_of_model; canon_of_prop; holds; Pred_DEF]),2;
|miz}));;

let HOLDS_CANON_OF_PROP = Miz3_inline.prove
 (`!p. qfree p ==> (holds (canon_of_prop L d) V p <=> pholds d p)`,
  ("@binding:Logic/canon.ml:156:4:HOLDS_CANON_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
!(p:form).
    (qfree:form->bool) (p:form)
    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (L:(num#num->bool)#(num#num->bool))
        (d:form->bool))
        (V:num->term)
        (p:form) =
        (pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [1]
proof
  let p be form;
  !(a0:form) (a1:form).
      ((qfree:form->bool) (a0:form)
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           (a0:form) =
           (pholds:(form->bool)->form->bool) (d:form->bool) (a0:form)) /\
      ((qfree:form->bool) (a1:form)
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           (a1:form) =
           (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form))
      ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
      ==> ((pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           (a0:form)
           ==> (pholds:(form->bool)->form->bool)
               ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (L:(num#num->bool)#(num#num->bool))
                (d:form->bool))
               (V:num->term))
               (a1:form)) =
          ((pholds:(form->bool)->form->bool) (d:form->bool) (a0:form)
           ==> (pholds:(form->bool)->form->bool) (d:form->bool)
               (a1:form)) [2]
  proof
    let a0 a1 be form;
    ((qfree:form->bool) (a1:form)
     ==> (pholds:(form->bool)->form->bool)
         ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
         (V:num->term))
         (a1:form) =
         (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form))
    ==> ((qfree:form->bool) (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
             (V:num->term))
             (a0:form) =
             (pholds:(form->bool)->form->bool) (d:form->bool) (a0:form))
    ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
    ==> ((pholds:(form->bool)->form->bool)
         ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
         (V:num->term))
         (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
             (V:num->term))
             (a1:form)) =
        ((pholds:(form->bool)->form->bool) (d:form->bool) (a0:form)
         ==> (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form)) [3]
    proof
      assume (qfree:form->bool) (a1:form)
             ==> (pholds:(form->bool)->form->bool)
                 ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (L:(num#num->bool)#(num#num->bool))
                  (d:form->bool))
                 (V:num->term))
                 (a1:form) =
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 (a1:form) [4];
      assume (qfree:form->bool) (a0:form)
             ==> (pholds:(form->bool)->form->bool)
                 ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (L:(num#num->bool)#(num#num->bool))
                  (d:form->bool))
                 (V:num->term))
                 (a0:form) =
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 (a0:form) [5];
      ((pholds:(form->bool)->form->bool) (d:form->bool) (a0:form)
       ==> (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form)) =
      ((pholds:(form->bool)->form->bool) (d:form->bool) (a0:form)
       ==> (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REFL_TAC),5,4;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN SUBST1_TAC))),5,4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  ((qfree:form->bool) (False:form)
   ==> (pholds:(form->bool)->form->bool)
       ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (L:(num#num->bool)#(num#num->bool))
        (d:form->bool))
       (V:num->term))
       (False:form) =
       (pholds:(form->bool)->form->bool) (d:form->bool) (False:form)) /\
  (!(a0:num) (a1:(term)list).
       (qfree:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       ((qfree:form->bool) (a0:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (V:num->term))
            (a0:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool) (a0:form)) /\
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (V:num->term))
            (a1:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form))
       ==> (qfree:form->bool) ((a0:form) --> (a1:form))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           ((a0:form) --> (a1:form)) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((a0:form) --> (a1:form))) /\
  (!(a0:num) (a1:form).
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (V:num->term))
            (a1:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form))
       ==> (qfree:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           ((!! :num->form->form) (a0:num) (a1:form)) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pholds; qfree; PROP_OF_CANON_OF_PROP]),2;
  !(p:form).
      (qfree:form->bool) (p:form)
      ==> (pholds:(form->bool)->form->bool)
          ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
          (V:num->term))
          (p:form) =
          (pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [8]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),7;
  (qfree:form->bool) (p:form)
  ==> (pholds:(form->bool)->form->bool)
      ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        (L:(num#num->bool)#(num#num->bool))
       (d:form->bool))
      (V:num->term))
      (p:form) =
      (pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [9]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:form"), (parse_term "p:form"))),8;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (REWRITE_TAC [GSYM (MATCH_MP PHOLDS_PROP_OF_MODEL th)]))),9;
|miz}));;

let HOLDS_CANON_OF_PROP_GENERAL = Miz3_inline.prove
 (`qfree p ==> (holds (canon_of_prop L d) v p <=> pholds d (formsubst v p))`,
  ("@binding:Logic/canon.ml:166:4:HOLDS_CANON_OF_PROP_GENERAL:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
parameter v be num->term;
parameter p be form;
(qfree:form->bool) (p:form)
==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     (L:(num#num->bool)#(num#num->bool))
    (d:form->bool))
    (v:num->term)
    (p:form) =
    (pholds:(form->bool)->form->bool) (d:form->bool)
    ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) [1]
proof
  !(a0:num) (a1:(term)list).
      (prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       (L:(num#num->bool)#(num#num->bool))
      (d:form->bool))
      (v:num->term)
      ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
      (d:form->bool)
      ((Atom:num->(term)list->form) (a0:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (v:num->term))
      (a1:(term)list))) [2]
  proof
    let a0 be num;
    let a1 be (term)list;
    !(x:term).
        (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
        ((terms:(num#num->bool)->term->bool)
         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
         (L:(num#num->bool)#(num#num->bool))),
         (Fn:num->(term)list->term),
         (\(p:num) (l:(term)list).
              (d:form->bool)
              ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
        (v:num->term)
        (x:term) =
        (termsubst:(num->term)->term->term) (v:num->term) (x:term) [3]
      by SIMP_TAC [GSYM TERMSUBST_TERMVAL; Fun_DEF];
    (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
    ((terms:(num#num->bool)->term->bool)
     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
     (L:(num#num->bool)#(num#num->bool))),
     (Fn:num->(term)list->term),
     (\(p:num) (l:(term)list).
          (d:form->bool)
          ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
    (v:num->term) =
    (termsubst:(num->term)->term->term) (v:num->term) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),3;
    (MAP:(term->term)->(term)list->(term)list)
    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
     ((terms:(num#num->bool)->term->bool)
      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
      (L:(num#num->bool)#(num#num->bool))),
      (Fn:num->(term)list->term),
      (\(p:num) (l:(term)list).
           (d:form->bool)
           ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
    (v:num->term)) =
    (MAP:(term->term)->(term)list->(term)list)
    ((termsubst:(num->term)->term->term) (v:num->term)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),4;
    (MAP:(term->term)->(term)list->(term)list)
    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
     ((terms:(num#num->bool)->term->bool)
      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
      (L:(num#num->bool)#(num#num->bool))),
      (Fn:num->(term)list->term),
      (\(p:num) (l:(term)list).
           (d:form->bool)
           ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
    (v:num->term))
    (a1:(term)list) =
    (MAP:(term->term)->(term)list->(term)list)
    ((termsubst:(num->term)->term->term) (v:num->term))
    (a1:(term)list) [6] by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),5;
    (Atom:num->(term)list->form) (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
      ((terms:(num#num->bool)->term->bool)
       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
       (L:(num#num->bool)#(num#num->bool))),
       (Fn:num->(term)list->term),
       (\(p:num) (l:(term)list).
            (d:form->bool)
            ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
     (v:num->term))
    (a1:(term)list)) =
    (Atom:num->(term)list->form) (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termsubst:(num->term)->term->term) (v:num->term))
    (a1:(term)list)) [7] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),6;
    (d:form->bool)
    ((Atom:num->(term)list->form) (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
      ((terms:(num#num->bool)->term->bool)
       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
       (L:(num#num->bool)#(num#num->bool))),
       (Fn:num->(term)list->term),
       (\(p:num) (l:(term)list).
            (d:form->bool)
            ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
     (v:num->term))
    (a1:(term)list))) =
    (d:form->bool)
    ((Atom:num->(term)list->form) (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termsubst:(num->term)->term->term) (v:num->term))
    (a1:(term)list))) [8] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),7;
    (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
    ((terms:(num#num->bool)->term->bool)
     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
     (L:(num#num->bool)#(num#num->bool))),
     (Fn:num->(term)list->term),
     (\(p:num) (l:(term)list).
          (d:form->bool)
          ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
    (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
      ((terms:(num#num->bool)->term->bool)
       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
       (L:(num#num->bool)#(num#num->bool))),
       (Fn:num->(term)list->term),
       (\(p:num) (l:(term)list).
            (d:form->bool)
            ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
     (v:num->term))
    (a1:(term)list)) =
    (d:form->bool)
    ((Atom:num->(term)list->form) (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termsubst:(num->term)->term->term) (v:num->term))
    (a1:(term)list))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Pred_DEF]),8;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prop_of_model; canon_of_prop; holds]),9;
  !(a0:form) (a1:form).
      ((qfree:form->bool) (a0:form)
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (v:num->term))
           (a0:form) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a0:form))) /\
      ((qfree:form->bool) (a1:form)
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (v:num->term))
           (a1:form) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a1:form)))
      ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
      ==> ((pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (v:num->term))
           (a0:form)
           ==> (pholds:(form->bool)->form->bool)
               ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (L:(num#num->bool)#(num#num->bool))
                (d:form->bool))
               (v:num->term))
               (a1:form)) =
          ((pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a0:form))
           ==> (pholds:(form->bool)->form->bool) (d:form->bool)
               ((formsubst:(num->term)->form->form) (v:num->term)
               (a1:form))) [10]
  proof
    let a0 a1 be form;
    ((qfree:form->bool) (a1:form)
     ==> (pholds:(form->bool)->form->bool)
         ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
         (v:num->term))
         (a1:form) =
         (pholds:(form->bool)->form->bool) (d:form->bool)
         ((formsubst:(num->term)->form->form) (v:num->term) (a1:form)))
    ==> ((qfree:form->bool) (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
             (v:num->term))
             (a0:form) =
             (pholds:(form->bool)->form->bool) (d:form->bool)
             ((formsubst:(num->term)->form->form) (v:num->term)
             (a0:form)))
    ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
    ==> ((pholds:(form->bool)->form->bool)
         ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
         (v:num->term))
         (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
             (v:num->term))
             (a1:form)) =
        ((pholds:(form->bool)->form->bool) (d:form->bool)
         ((formsubst:(num->term)->form->form) (v:num->term) (a0:form))
         ==> (pholds:(form->bool)->form->bool) (d:form->bool)
             ((formsubst:(num->term)->form->form) (v:num->term)
             (a1:form))) [11]
    proof
      assume (qfree:form->bool) (a1:form)
             ==> (pholds:(form->bool)->form->bool)
                 ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (L:(num#num->bool)#(num#num->bool))
                  (d:form->bool))
                 (v:num->term))
                 (a1:form) =
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 ((formsubst:(num->term)->form->form) (v:num->term)
                 (a1:form)) [12];
      assume (qfree:form->bool) (a0:form)
             ==> (pholds:(form->bool)->form->bool)
                 ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (L:(num#num->bool)#(num#num->bool))
                  (d:form->bool))
                 (v:num->term))
                 (a0:form) =
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 ((formsubst:(num->term)->form->form) (v:num->term)
                 (a0:form)) [13];
      ((pholds:(form->bool)->form->bool) (d:form->bool)
       ((formsubst:(num->term)->form->form) (v:num->term) (a0:form))
       ==> (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a1:form))) =
      ((pholds:(form->bool)->form->bool) (d:form->bool)
       ((formsubst:(num->term)->form->form) (v:num->term) (a0:form))
       ==> (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           (a1:form))) [14]
        by MIZ3_HOL_CONTEXT [""; ""] (REFL_TAC),13,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN SUBST1_TAC))),13,12,14;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),11;
  (!(a0:num) (a1:(term)list).
       (prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        (L:(num#num->bool)#(num#num->bool))
       (d:form->bool))
       (v:num->term)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
       (d:form->bool)
       ((Atom:num->(term)list->form) (a0:num)
       ((MAP:(term->term)->(term)list->(term)list)
        ((termsubst:(num->term)->term->term) (v:num->term))
       (a1:(term)list)))) /\
  (!(a0:form) (a1:form).
       ((qfree:form->bool) (a0:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (v:num->term))
            (a0:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a0:form))) /\
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (v:num->term))
            (a1:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a1:form)))
       ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
       ==> ((pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (v:num->term))
            (a0:form)
            ==> (pholds:(form->bool)->form->bool)
                ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  (L:(num#num->bool)#(num#num->bool))
                 (d:form->bool))
                (v:num->term))
                (a1:form)) =
           ((pholds:(form->bool)->form->bool) (d:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a0:form))
            ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                ((formsubst:(num->term)->form->form) (v:num->term)
                (a1:form)))) [15]
    by MIZ3_HOL_BRANCHES [] 2 (STRIP_TAC),2,10;
  ((qfree:form->bool) (False:form)
   ==> (pholds:(form->bool)->form->bool)
       ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (L:(num#num->bool)#(num#num->bool))
        (d:form->bool))
       (v:num->term))
       (False:form) =
       (pholds:(form->bool)->form->bool) (d:form->bool)
       ((formsubst:(num->term)->form->form) (v:num->term) (False:form))) /\
  (!(a0:num) (a1:(term)list).
       (qfree:form->bool)
       ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (v:num->term))
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)))) /\
  (!(a0:form) (a1:form).
       ((qfree:form->bool) (a0:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (v:num->term))
            (a0:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a0:form))) /\
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (v:num->term))
            (a1:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a1:form)))
       ==> (qfree:form->bool) ((a0:form) --> (a1:form))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (v:num->term))
           ((a0:form) --> (a1:form)) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (v:num->term))
            (a1:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (a1:form)))
       ==> (qfree:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (v:num->term))
           ((!! :num->form->form) (a0:num) (a1:form)) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           ((!! :num->form->form) (a0:num) (a1:form)))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; pholds; qfree; PROP_OF_CANON_OF_PROP]),15;
  !(p:form).
      (qfree:form->bool) (p:form)
      ==> (pholds:(form->bool)->form->bool)
          ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
          (v:num->term))
          (p:form) =
          (pholds:(form->bool)->form->bool) (d:form->bool)
          ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) [17]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),16;
  (qfree:form->bool) (p:form)
  ==> (pholds:(form->bool)->form->bool)
      ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        (L:(num#num->bool)#(num#num->bool))
       (d:form->bool))
      (v:num->term))
      (p:form) =
      (pholds:(form->bool)->form->bool) (d:form->bool)
      ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) [18]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:form"), (parse_term "p:form"))),17;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (REWRITE_TAC [GSYM (MATCH_MP PHOLDS_PROP_OF_MODEL th)]))),18;
|miz}));;

let CANONICAL_CANON_OF_PROP = Miz3_inline.prove
 (`!d. canonical L (canon_of_prop L d)`,
  ("@binding:Logic/canon.ml:183:4:CANONICAL_CANON_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
!(d:form->bool).
    (canonical:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     (L:(num#num->bool)#(num#num->bool))
    (d:form->bool)) [1] by REWRITE_TAC [canonical; canon_of_prop; Dom_DEF; Fun_DEF; FUN_EQ_THM];
|miz}));;

let INTERPRETATION_CANON_OF_PROP = Miz3_inline.prove
 (`!L d. interpretation L (canon_of_prop L d)`,
  ("@binding:Logic/canon.ml:187:4:INTERPRETATION_CANON_OF_PROP:0", {miz|!(L:(num#num->bool)#(num#num->bool)) (d:form->bool).
    (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     (L:(num#num->bool)#(num#num->bool))
    (d:form->bool)) [1]
proof
  !(p1:num#num->bool) (f:num) (l:(term)list).
      (p1:num#num->bool)
      ((f:num),(LENGTH:(term)list->num) (l:(term)list)) /\
      (ALL:(term->bool)->(term)list->bool)
      ((terms:(num#num->bool)->term->bool) (p1:num#num->bool))
      (l:(term)list)
      ==> (terms:(num#num->bool)->term->bool) (p1:num#num->bool)
          ((Fn:num->(term)list->term) (f:num) (l:(term)list)) [2]
    by MESON_TAC [terms_RULES; IN];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FORALL_PAIR_THM;
  IN;
  ETA_AX;
  interpretation;
  canon_of_prop;
  Fun_DEF;
  Dom_DEF]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Equivalence theorems for tautologies.                                     *)
(* ------------------------------------------------------------------------- *)

let PROP_VALID_IMP_FOL_VALID = Miz3_inline.prove
 (`!p. qfree(p) /\ (!d. pholds d p) ==> !M v. holds M v p`,
  ("@binding:Logic/canon.ml:197:4:PROP_VALID_IMP_FOL_VALID:0", {miz|!(p:form).
    (qfree:form->bool) (p:form) /\
    (!(d:form->bool).
         (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
    ==> (!(M:(?199976->bool)#(num->(?199976)list->?199976)#(num->(?199976)list->bool)) 
             (v:num->?199976).
             (holds:(?199976->bool)#(num->(?199976)list->?199976)#(num->(?199976)list->bool)->(num->?199976)->form->bool)
             (M:(?199976->bool)#(num->(?199976)list->?199976)#(num->(?199976)list->bool))
             (v:num->?199976)
             (p:form)) [1] by MESON_TAC [PHOLDS_PROP_OF_MODEL];
|miz}));;

let FOL_VALID_IMP_PROP_VALID = Miz3_inline.prove
 (`!p. qfree(p) /\
       (!C (v:num->term). canonical(language {p}) C ==> holds C v p)
       ==> !d. pholds d p`,
  ("@binding:Logic/canon.ml:201:4:FOL_VALID_IMP_PROP_VALID:0", {miz|!(p:form).
    (qfree:form->bool) (p:form) /\
    (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
         (v:num->term).
         (canonical:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         {(p:form)})
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             (p:form))
    ==> (!(d:form->bool).
             (pholds:(form->bool)->form->bool) (d:form->bool) (p:form)) [1] by MESON_TAC [CANONICAL_CANON_OF_PROP; HOLDS_CANON_OF_PROP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Same thing for satisfiability.                                            *)
(* ------------------------------------------------------------------------- *)

let SATISFIES_PSATISFIES = Miz3_inline.prove
 (`(!p. p IN s ==> qfree p) /\ M satisfies s /\ valuation(M) v
   ==> (prop_of_model M v) psatisfies s`,
  ("@binding:Logic/canon.ml:211:4:SATISFIES_PSATISFIES:0", {miz|parameter M be (?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool);
parameter v be num->?200033;
parameter s be form->bool;
(!(p:form). (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
(M:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool)) satisfies
(s:form->bool) /\
(valuation:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool)->(num->?200033)->bool)
(M:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool))
(v:num->?200033)
==> (prop_of_model:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool)->(num->?200033)->form->bool)
    (M:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool))
    (v:num->?200033) psatisfies
    (s:form->bool) [1]
proof
  (!(p:form).
       (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
  (!(v:num->?200033) (p:form).
       (valuation:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool)->(num->?200033)->bool)
       (M:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool))
       (v:num->?200033) /\
       (p:form) IN (s:form->bool)
       ==> (holds:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool)->(num->?200033)->form->bool)
           (M:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool))
           (v:num->?200033)
           (p:form)) /\
  (valuation:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool)->(num->?200033)->bool)
  (M:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool))
  (v:num->?200033)
  ==> (!(p:form).
           (p:form) IN (s:form->bool)
           ==> (pholds:(form->bool)->form->bool)
               ((prop_of_model:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool)->(num->?200033)->form->bool)
                (M:(?200033->bool)#(num->(?200033)list->?200033)#(num->(?200033)list->bool))
               (v:num->?200033))
               (p:form)) [2] by MESON_TAC [PHOLDS_PROP_OF_MODEL];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; psatisfies]),2;
|miz}));;

let PSATISFIES_INSTANCES = Miz3_inline.prove
 (`(!p. p IN s ==> qfree p) /\
   d psatisfies {formsubst v p | (!x. v x IN terms(FST L)) /\ p IN s}
   ==> (canon_of_prop L d) satisfies s`,
  ("@binding:Logic/canon.ml:216:4:PSATISFIES_INSTANCES:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d s be form->bool;
(!(p:form). (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
(d:form->bool) psatisfies
{(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
(!(x:num).
     (v':num->term) (x:num) IN
     (terms:(num#num->bool)->term->bool)
     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
     (L:(num#num->bool)#(num#num->bool)))) /\
(p:form) IN (s:form->bool)}
==> (canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    (L:(num#num->bool)#(num#num->bool))
    (d:form->bool) satisfies
    (s:form->bool) [1]
proof
  (!(p:form) (v:num->term) (p':form).
       ((!(x:num).
             (v:num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             (L:(num#num->bool)#(num#num->bool)))) /\
        (p':form) IN (s:form->bool)) /\
       (p:form) =
       (formsubst:(num->term)->form->form) (v:num->term) (p':form)
       ==> (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
  ==> (!(p:form).
           (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form))
  ==> (!(v:num->term) (p:form).
           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (v:num->term) /\
           (p:form) IN (s:form->bool)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (L:(num#num->bool)#(num#num->bool))
               (d:form->bool))
               (v:num->term)
               (p:form)) [2]
  proof
    assume !(p:form) (v:num->term) (p':form).
               ((!(x:num).
                     (v:num->term) (x:num) IN
                     (terms:(num#num->bool)->term->bool)
                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                     (L:(num#num->bool)#(num#num->bool)))) /\
                (p':form) IN (s:form->bool)) /\
               (p:form) =
               (formsubst:(num->term)->form->form) (v:num->term)
               (p':form)
               ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p:form) [3];
    assume !(p:form).
               (p:form) IN (s:form->bool)
               ==> (qfree:form->bool) (p:form) [4];
    !(v:num->term) (p:form).
        (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (L:(num#num->bool)#(num#num->bool))
        (d:form->bool))
        (v:num->term) /\
        (p:form) IN (s:form->bool)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
            (v:num->term)
            (p:form) [5]
    proof
      let v be num->term;
      let p be form;
      (p:form) IN (s:form->bool)
      ==> (!(x:num).
               (v:num->term) (x:num) IN
               (terms:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               (L:(num#num->bool)#(num#num->bool))))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (v:num->term)
          (p:form) [6]
      proof
        assume (p:form) IN (s:form->bool) [7];
        assume !(x:num).
                   (v:num->term) (x:num) IN
                   (terms:(num#num->bool)->term->bool)
                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                   (L:(num#num->bool)#(num#num->bool))) [8];
        (pholds:(form->bool)->form->bool) (d:form->bool)
        ((formsubst:(num->term)->form->form) (v:num->term) (p:form))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
            (v:num->term)
            (p:form) [9]
        proof
          assume (pholds:(form->bool)->form->bool) (d:form->bool)
                 ((formsubst:(num->term)->form->form) (v:num->term)
                 (p:form)) [10];
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (V:num->term)
          ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [HOLDS_CANON_OF_PROP; QFREE_FORMSUBST]),4,8,7,10;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (V:num->term)
          ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) =
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (V:num->term) o
           (v:num->term))
          (p:form) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [HOLDS_FORMSUBST]),4,8,7,10;
          !(x:num).
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
              (V:num->term)
              ((v:num->term) (x:num)) =
              (v:num->term) (x:num) [13]
          proof
            let x be num;
            (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool)) =
            (Fn:num->(term)list->term) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [canon_of_prop; Fun_DEF]),4,8,7,10;
            !(t:term).
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (L:(num#num->bool)#(num#num->bool))
                (d:form->bool))
                (V:num->term)
                (t:term) =
                (t:term) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_TRIV),4,8,7,10,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "(v:num->term) x"), (parse_term "t:term"))),4,8,7,10,15;
          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (V:num->term) o
          (v:num->term) =
          (v:num->term) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),4,8,7,10,13;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (V:num->term) o
           (v:num->term)) =
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (v:num->term) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,8,7,10,16;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (V:num->term) o
           (v:num->term))
          (p:form) =
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (v:num->term)
          (p:form) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),4,8,7,10,17;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (V:num->term) o
           (v:num->term))
          (p:form)
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
              (v:num->term)
              (p:form) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,8,7,10,18;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (V:num->term)
          ((formsubst:(num->term)->form->form) (v:num->term) (p:form))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
              (v:num->term)
              (p:form) [20] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "holds (canon_of_prop L d) V (formsubst v p) <=>\n                holds (canon_of_prop L d) (termval (canon_of_prop L d) V o v)\n                      p")
  SUBST1_TAC),4,8,7,10,12,19;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "holds (canon_of_prop L d) V (formsubst v p)")
  MP_TAC),4,8,7,10,11,20;
        (((!(x:num).
               (v:num->term) (x:num) IN
               (terms:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               (L:(num#num->bool)#(num#num->bool)))) /\
          (p:form) IN (s:form->bool)) /\
         (formsubst:(num->term)->form->form) (v:num->term) (p:form) =
         (formsubst:(num->term)->form->form) (v:num->term) (p:form)
         ==> (pholds:(form->bool)->form->bool) (d:form->bool)
             ((formsubst:(num->term)->form->form) (v:num->term)
             (p:form)))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
            (v:num->term)
            (p:form) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,7,9;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "formsubst v p";
        parse_term "v:num->term";
        parse_term "p:form"]))),4,3,8,7,21;
      (!(x:num).
           (v:num->term) (x:num) IN
           (terms:(num#num->bool)->term->bool)
           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
           (L:(num#num->bool)#(num#num->bool)))) /\
      (p:form) IN (s:form->bool)
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (v:num->term)
          (p:form) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
  [canon_of_prop; Dom_DEF; valuation]),4,3,22;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),4,3,5;
  (!(p:form).
       (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
  (!(p:form) (v:num->term) (p':form).
       ((!(x:num).
             (v:num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             (L:(num#num->bool)#(num#num->bool)))) /\
        (p':form) IN (s:form->bool)) /\
       (p:form) =
       (formsubst:(num->term)->form->form) (v:num->term) (p':form)
       ==> (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
  ==> (!(v:num->term) (p:form).
           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (v:num->term) /\
           (p:form) IN (s:form->bool)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (L:(num#num->bool)#(num#num->bool))
               (d:form->bool))
               (v:num->term)
               (p:form)) [23] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; psatisfies; IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),23;
|miz}));;

let SATISFIES_INSTANCES = Miz3_inline.prove
 (`!M:(A->bool)#(num->A list->A)#(num->A list->bool) s t.
        interpretation(language t) M
        ==> (M satisfies
             {formsubst i p | p IN s /\
                              (!x. i x IN terms(FST(language t)))} <=>
             M satisfies s)`,
  ("@binding:Logic/canon.ml:240:4:SATISFIES_INSTANCES:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
    (s:form->bool) (t:form->bool).
    (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (t:form->bool))
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    ==> ((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
         {(formsubst:(num->term)->form->form) (i:num->term) (p:form) | 
         (p:form) IN (s:form->bool) /\
         (!(x:num).
              (i:num->term) (x:num) IN
              (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (t:form->bool))))}) =
        ((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
         (s:form->bool)) [1]
proof
  !(t:form->bool) (s:form->bool) (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
      (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (t:form->bool))
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ==> ((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           {(formsubst:(num->term)->form->form) (i:num->term) (p:form) | 
           (p:form) IN (s:form->bool) /\
           (!(x:num).
                (i:num->term) (x:num) IN
                (terms:(num#num->bool)->term->bool)
                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (t:form->bool))))}) =
          ((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (s:form->bool)) [2]
  proof
    let t s be form->bool;
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (t:form->bool))
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [3];
    !(v:num->A) (p:form).
        (p:form) IN (s:form->bool)
        ==> (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
        ==> (!(v:num->A) (p:form).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (?(i:num->term) (p':form).
                      ((p':form) IN (s:form->bool) /\
                       (!(x:num).
                            (i:num->term) (x:num) IN
                            (terms:(num#num->bool)->term->bool)
                            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            (t:form->bool))))) /\
                      (p:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p':form))
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form))
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form) [4]
    proof
      let v be num->A;
      let p be form;
      assume (p:form) IN (s:form->bool) [5];
      assume (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A) [6];
      assume !(v:num->A) (p:form).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (?(i:num->term) (p':form).
                      ((p':form) IN (s:form->bool) /\
                       (!(x:num).
                            (i:num->term) (x:num) IN
                            (terms:(num#num->bool)->term->bool)
                            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            (t:form->bool))))) /\
                      (p:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p':form))
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [FORMSUBST_TRIV; terms_RULES; IN]),3,7,6,5;
    (!(v:num->A) (p:form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (?(i:num->term) (p':form).
              ((p':form) IN (s:form->bool) /\
               (!(x:num).
                    (i:num->term) (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (t:form->bool))))) /\
              (p:form) =
              (formsubst:(num->term)->form->form) (i:num->term)
              (p':form))
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> (!(v:num->A) (p:form).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A) /\
             (p:form) IN (s:form->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (p:form)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
    !(i:num->term) (p':form) (p:form) (v:num->A).
        (p:form) =
        (formsubst:(num->term)->form->form) (i:num->term) (p':form)
        ==> (!(x:num).
                 (i:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (t:form->bool))))
        ==> (p':form) IN (s:form->bool)
        ==> (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
        ==> (!(v:num->A) (p:form).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (p:form) IN (s:form->bool)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form))
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form) [9]
    proof
      let i be num->term;
      let p' p be form;
      let v be num->A;
      assume (p:form) =
             (formsubst:(num->term)->form->form) (i:num->term)
             (p':form) [10];
      assume !(x:num).
                 (i:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (t:form->bool))) [11];
      assume (p':form) IN (s:form->bool) [12];
      assume (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A) [13];
      assume !(v:num->A) (p:form).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (p:form) IN (s:form->bool)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form) [14];
      !(x:num).
          (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (v:num->A)
          ((i:num->term) (x:num)) IN
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [15]
      proof
        let x be num;
        (functions:(form->bool)->num#num->bool) (t:form->bool) =
        (FST:(num#num->bool)#(num#num->bool)->num#num->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (t:form->bool)) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [language]),14,13,12,11,10;
        (i:num->term) (x:num) IN
        (terms:(num#num->bool)->term->bool)
        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (t:form->bool))) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),14,13,12,11,10;
        (functions_term:term->num#num->bool) ((i:num->term) (x:num)) SUBSET
        (FST:(num#num->bool)#(num#num->bool)->num#num->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (t:form->bool)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC STUPID_CANONDOM_LEMMA),14,13,12,11,10,17;
        (functions_term:term->num#num->bool) ((i:num->term) (x:num)) SUBSET
        (functions:(form->bool)->num#num->bool) (t:form->bool) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "functions t = FST(language t)") SUBST1_TAC),14,13,12,11,10,16,18;
        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
        ((functions:(form->bool)->num#num->bool) (t:form->bool),
         (predicates:(form->bool)->num#num->bool) (t:form->bool))
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
            ((functions_term:term->num#num->bool)
             ((i:num->term) (x:num)),
             (predicates:(form->bool)->num#num->bool) (t:form->bool))
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),14,13,12,11,10,19;
        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (t:form->bool))
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
            ((functions_term:term->num#num->bool)
             ((i:num->term) (x:num)),
             (predicates:(form->bool)->num#num->bool) (t:form->bool))
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),14,13,12,11,10,20;
        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
        ((functions_term:term->num#num->bool) ((i:num->term) (x:num)),
         (predicates:(form->bool)->num#num->bool) (t:form->bool))
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language t)\n                (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),3,14,13,12,11,10,21;
        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
        ((functions_term:term->num#num->bool) ((i:num->term) (x:num)),
         (predicates:(form->bool)->num#num->bool) (t:form->bool))
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,14,13,12,11,10,22;
        ?(any:num#num->bool).
            (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
            ((functions_term:term->num#num->bool)
             ((i:num->term) (x:num)),
             (any:num#num->bool))
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
            (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "predicates t")),3,14,13,12,11,10,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),3,14,13,12,11,10,24;
      (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A) o
       (i:num->term)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; o_THM]),3,14,13,12,11,10,15;
      (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A) o
       (i:num->term)) /\
      (p':form) IN (s:form->bool) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,14,13,12,11,10,25;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A) o
       (i:num->term))
      (p':form) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,14,13,12,11,10,26;
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      (p:form) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HOLDS_FORMSUBST]),3,14,13,12,11,10,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,14,13,12,11,10,28;
    (!(v:num->A) (p:form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p:form) IN (s:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> (!(v:num->A) (p:form).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A) /\
             (?(i:num->term) (p':form).
                  ((p':form) IN (s:form->bool) /\
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        (t:form->bool))))) /\
                  (p:form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (p':form))
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (p:form)) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,9;
    (!(v:num->A) (p:form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (?(i:num->term) (p':form).
              ((p':form) IN (s:form->bool) /\
               (!(x:num).
                    (i:num->term) (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (t:form->bool))))) /\
              (p:form) =
              (formsubst:(num->term)->form->form) (i:num->term)
              (p':form))
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form)) =
    (!(v:num->A) (p:form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p:form) IN (s:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form)) [30] by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,8,29;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [satisfies; IN_ELIM_THM]),3,30;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* So we have compactness in a strong form.                                  *)
(* ------------------------------------------------------------------------- *)

let COMPACT_CANON_QFREE = Miz3_inline.prove
 (`(!p. p IN s ==> qfree p) /\
   (!t. FINITE t /\ t SUBSET s ==> ?M. interpretation(language ss) M /\
                                       ~(Dom(M):A->bool = EMPTY) /\
                                       M satisfies t)
   ==> ?C. interpretation (language ss) C /\
           canonical (language ss) C /\
           C satisfies s`,
  ("@binding:Logic/canon.ml:267:4:COMPACT_CANON_QFREE:0", {miz|parameter ss s be form->bool;
(!(p:form). (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
(!(t:form->bool).
     (FINITE:(form->bool)->bool) (t:form->bool) /\
     (t:form->bool) SUBSET (s:form->bool)
     ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
              (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (ss:form->bool))
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
              ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                {}) /\
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
              (t:form->bool)))
==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
         (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (ss:form->bool))
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
         (canonical:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (ss:form->bool))
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
         (s:form->bool)) [1]
proof
  (!(t:form->bool).
       (FINITE:(form->bool)->bool) (t:form->bool) /\
       (t:form->bool) SUBSET (s:form->bool)
       ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (ss:form->bool))
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {}) /\
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                (t:form->bool)))
  ==> (!(p:form).
           (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form))
  ==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (ss:form->bool))
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
           (canonical:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (ss:form->bool))
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool)) [2]
  proof
    assume !(t:form->bool).
               (FINITE:(form->bool)->bool) (t:form->bool) /\
               (t:form->bool) SUBSET (s:form->bool)
               ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        (ss:form->bool))
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                          {}) /\
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                        (t:form->bool)) [3];
    assume !(p:form).
               (p:form) IN (s:form->bool)
               ==> (qfree:form->bool) (p:form) [4];
    !(u:form->bool).
        (FINITE:(form->bool)->bool) (u:form->bool) /\
        (u:form->bool) SUBSET
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool)))) /\
        (p:form) IN (s:form->bool)}
        ==> (psatisfiable:(form->bool)->bool) (u:form->bool) [5]
    proof
      let u be form->bool;
      (u:form->bool) SUBSET
      {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
      (!(x:num).
           (v':num->term) (x:num) IN
           (terms:(num#num->bool)->term->bool)
           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (ss:form->bool)))) /\
      (p:form) IN (s:form->bool)}
      ==> (FINITE:(form->bool)->bool) (u:form->bool)
      ==> (psatisfiable:(form->bool)->bool) (u:form->bool) [6]
      proof
        assume (u:form->bool) SUBSET
               {(formsubst:(num->term)->form->form) (v':num->term)
                (p:form) | (!(x:num).
                                (v':num->term) (x:num) IN
                                (terms:(num#num->bool)->term->bool)
                                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                (ss:form->bool)))) /\
                           (p:form) IN (s:form->bool)} [7];
        assume (FINITE:(form->bool)->bool) (u:form->bool) [8];
        (FINITE:(form->bool)->bool) (u:form->bool) /\
        (u:form->bool) SUBSET
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool)))) /\
        (p:form) IN (s:form->bool)} [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,8,7;
        ?(t:form->bool).
            (FINITE:(form->bool)->bool) (t:form->bool) /\
            (t:form->bool) SUBSET (s:form->bool) /\
            (u:form->bool) SUBSET
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p:form) | (!(x:num).
                             (v':num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             (ss:form->bool)))) /\
                        (p:form) IN (t:form->bool)} [10] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REWRITE_RULE [TAUT (parse_term "(a ==> b ==> c) <=> a /\\ b ==> c")]
     (GEN_ALL FINITE_SUBSET_INSTANCE))),4,3,8,7,9;
        !(t:form->bool).
            (u:form->bool) SUBSET
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p:form) | (!(x:num).
                             (v':num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             (ss:form->bool)))) /\
                        (p:form) IN (t:form->bool)}
            ==> (t:form->bool) SUBSET (s:form->bool)
            ==> (FINITE:(form->bool)->bool) (t:form->bool)
            ==> (psatisfiable:(form->bool)->bool) (u:form->bool) [11]
        proof
          let t be form->bool;
          assume (u:form->bool) SUBSET
                 {(formsubst:(num->term)->form->form) (v':num->term)
                  (p:form) | (!(x:num).
                                  (v':num->term) (x:num) IN
                                  (terms:(num#num->bool)->term->bool)
                                  ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  (ss:form->bool)))) /\
                             (p:form) IN (t:form->bool)} [12];
          assume (t:form->bool) SUBSET (s:form->bool) [13];
          assume (FINITE:(form->bool)->bool) (t:form->bool) [14];
          !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
              (t:form->bool)
              ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                    {})
              ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (ss:form->bool))
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ==> (psatisfiable:(form->bool)->bool)
                  {(formsubst:(num->term)->form->form) (v':num->term)
                   (p:form) | (!(x:num).
                                   (v':num->term) (x:num) IN
                                   (terms:(num#num->bool)->term->bool)
                                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   (ss:form->bool)))) /\
                              (p:form) IN (t:form->bool)} [15]
          proof
            let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
            assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool) [16];
            assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) [17];
            assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (ss:form->bool))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [18];
            !(v:num->A).
                (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ==> (psatisfiable:(form->bool)->bool)
                    {(formsubst:(num->term)->form->form) (v':num->term)
                     (p:form) | (!(x:num).
                                     (v':num->term) (x:num) IN
                                     (terms:(num#num->bool)->term->bool)
                                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     (ss:form->bool)))) /\
                                (p:form) IN (t:form->bool)} [19]
            proof
              let v be num->A;
              assume (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A) [20];
              !(p:form).
                  (p:form) IN (t:form->bool)
                  ==> (qfree:form->bool) (p:form) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),4,8,7,14,13,12,18,17,16,20;
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
              {(formsubst:(num->term)->form->form) (i:num->term)
               (p:form) | (p:form) IN (t:form->bool) /\
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               (ss:form->bool))))}
              ==> (psatisfiable:(form->bool)->bool)
                  {(formsubst:(num->term)->form->form) (v':num->term)
                   (p:form) | (!(x:num).
                                   (v':num->term) (x:num) IN
                                   (terms:(num#num->bool)->term->bool)
                                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   (ss:form->bool)))) /\
                              (p:form) IN (t:form->bool)} [22]
              proof
                assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                       {(formsubst:(num->term)->form->form) (i:num->term)
                       (p:form) | (p:form) IN (t:form->bool) /\
                                 (!(x:num).
                                      (i:num->term) (x:num) IN
                                      (terms:(num#num->bool)->term->bool)
                                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                      (ss:form->bool))))} [23];
                !(p':form) (p:form) (v':num->term).
                    (p:form) =
                    (formsubst:(num->term)->form->form) (v':num->term)
                    (p':form)
                    ==> (p':form) IN (t:form->bool)
                    ==> (!(x:num).
                             (v':num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             (ss:form->bool))))
                    ==> (qfree:form->bool) (p:form) [24]
                proof
                  let p' p be form;
                  let v' be num->term;
                  assume (p:form) =
                         (formsubst:(num->term)->form->form)
                         (v':num->term)
                         (p':form) [25];
                  assume (p':form) IN (t:form->bool) [26];
                  assume !(x:num).
                             (v':num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             (ss:form->bool))) [27];
                  (qfree:form->bool) (p':form) [28]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),4,8,7,14,13,12,18,17,16,20,23,27,26,25;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [QFREE_FORMSUBST]),4,8,7,14,13,12,18,17,16,20,23,27,26,25,28;
                !(p:form).
                    (?(v:num->term) (p':form).
                         ((!(x:num).
                               (v:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               (ss:form->bool)))) /\
                          (p':form) IN (t:form->bool)) /\
                         (p:form) =
                         (formsubst:(num->term)->form->form)
                         (v:num->term)
                         (p':form))
                    ==> (qfree:form->bool) (p:form) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,8,7,14,13,12,18,17,16,20,23,24;
                !(p:form).
                    (p:form) IN
                    {(formsubst:(num->term)->form->form) (v':num->term)
                     (p:form) | (!(x:num).
                                     (v':num->term) (x:num) IN
                                     (terms:(num#num->bool)->term->bool)
                                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     (ss:form->bool)))) /\
                                (p:form) IN (t:form->bool)}
                    ==> (qfree:form->bool) (p:form) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,8,7,14,13,12,18,17,16,20,23,29;
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                {(formsubst:(num->term)->form->form) (i:num->term)
                 (p:form) | (!(x:num).
                                 (i:num->term) (x:num) IN
                                 (terms:(num#num->bool)->term->bool)
                                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 (ss:form->bool)))) /\
                            (p:form) IN (t:form->bool)}
                ==> (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                    {(formsubst:(num->term)->form->form) (v':num->term)
                     (p:form) | (!(x:num).
                                     (v':num->term) (x:num) IN
                                     (terms:(num#num->bool)->term->bool)
                                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     (ss:form->bool)))) /\
                                (p:form) IN (t:form->bool)} [31]
                proof
                  assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                         {(formsubst:(num->term)->form->form)
                          (i:num->term)
                          (p:form) | (!(x:num).
                                          (i:num->term) (x:num) IN
                                          (terms:(num#num->bool)->term->bool)
                                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                          (ss:form->bool)))) /\
                                     (p:form) IN (t:form->bool)} [32];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONJ_ACI]),4,8,7,14,13,12,18,17,16,20,32;
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                {(formsubst:(num->term)->form->form) (v':num->term)
                 (p:form) | (!(x:num).
                                 (v':num->term) (x:num) IN
                                 (terms:(num#num->bool)->term->bool)
                                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 (ss:form->bool)))) /\
                            (p:form) IN (t:form->bool)} [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [CONJ_ACI])),4,8,7,14,13,12,18,17,16,20,23,31;
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(p :form).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       ((GSPEC :(form->bool)->form->bool)
                        (\(v :form).
                         (((?) :((num->term)->bool)->bool)
                          (\(v' :num->term).
                           (((?) :(form->bool)->bool)
                            (\(p :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((/\) :bool->bool->bool)
                                 (((!) :(num->bool)->bool)
                                  (\(x :num).
                                   ((((IN) :term->(term->bool)->bool)
                                     ((v' :num->term) (x :num)))
                                    ((terms :(num#num->bool)->term->bool)
                                     ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
                                      ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                                       (ss :form->bool))))))))
                                ((((IN) :form->(form->bool)->bool)
                                  (p :form)) (t :form->bool))))
                              (((formsubst :(num->term)->form->form)
                                (v' :num->term)) (p :form)))))))))))
                     ((qfree :form->bool) (p :form))))))
                 ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :((num->term)->bool)->bool)
                     (\(v' :num->term).
                      (((?) :(form->bool)->bool)
                       (\(p :form).
                        ((((SETSPEC :form->bool->form->bool) (v :form))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(x :num).
                              ((((IN) :term->(term->bool)->bool)
                                ((v' :num->term) (x :num)))
                               ((terms :(num#num->bool)->term->bool)
                                ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                                  (ss :form->bool))))))))
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (t :form->bool))))
                         (((formsubst :(num->term)->form->form)
                           (v' :num->term)) (p :form))))))))))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,8,7,14,13,12,18,17,16,20,23,30,33;
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(p :form).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       ((GSPEC :(form->bool)->form->bool)
                        (\(v :form).
                         (((?) :((num->term)->bool)->bool)
                          (\(v' :num->term).
                           (((?) :(form->bool)->bool)
                            (\(p :form).
                             ((((SETSPEC :form->bool->form->bool)
                                (v :form))
                               ((((/\) :bool->bool->bool)
                                 (((!) :(num->bool)->bool)
                                  (\(x :num).
                                   ((((IN) :term->(term->bool)->bool)
                                     ((v' :num->term) (x :num)))
                                    ((terms :(num#num->bool)->term->bool)
                                     ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
                                      ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                                       (ss :form->bool))))))))
                                ((((IN) :form->(form->bool)->bool)
                                  (p :form)) (t :form->bool))))
                              (((formsubst :(num->term)->form->form)
                                (v' :num->term)) (p :form)))))))))))
                     ((qfree :form->bool) (p :form))))))
                 ((((/\) :bool->bool->bool)
                   ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :((num->term)->bool)->bool)
                       (\(v' :num->term).
                        (((?) :(form->bool)->bool)
                         (\(p :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(x :num).
                                ((((IN) :term->(term->bool)->bool)
                                  ((v' :num->term) (x :num)))
                                 ((terms :(num#num->bool)->term->bool)
                                  ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
                                   ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                                    (ss :form->bool))))))))
                             ((((IN) :form->(form->bool)->bool)
                               (p :form)) (t :form->bool))))
                           (((formsubst :(num->term)->form->form)
                             (v' :num->term)) (p :form)))))))))))
                  (((valuation :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                   (v :num->A)))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,7,14,13,12,18,17,16,20,23,34;
                (prop_of_model:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A) psatisfies
                {(formsubst:(num->term)->form->form) (v':num->term)
                 (p:form) | (!(x:num).
                                 (v':num->term) (x:num) IN
                                 (terms:(num#num->bool)->term->bool)
                                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 (ss:form->bool)))) /\
                            (p:form) IN (t:form->bool)} [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SATISFIES_PSATISFIES),4,8,7,14,13,12,18,17,16,20,23,35;
                !(p:form).
                    (p:form) IN
                    {(formsubst:(num->term)->form->form) (v':num->term)
                     (p:form) | (!(x:num).
                                     (v':num->term) (x:num) IN
                                     (terms:(num#num->bool)->term->bool)
                                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     (ss:form->bool)))) /\
                                (p:form) IN (t:form->bool)}
                    ==> (pholds:(form->bool)->form->bool)
                        ((prop_of_model:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A))
                        (p:form) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM psatisfies]),4,8,7,14,13,12,18,17,16,20,23,36;
                ?(v:form->bool).
                    !(p:form).
                        (p:form) IN
                        {(formsubst:(num->term)->form->form)
                         (v':num->term)
                         (p:form) | (!(x:num).
                                         (v':num->term) (x:num) IN
                                         (terms:(num#num->bool)->term->bool)
                                         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                         (ss:form->bool)))) /\
                                    (p:form) IN (t:form->bool)}
                        ==> (pholds:(form->bool)->form->bool)
                            (v:form->bool)
                            (p:form) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "prop_of_model M (v:num->A)")),4,8,7,14,13,12,18,17,16,20,23,37;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [psatisfiable]),4,8,7,14,13,12,18,17,16,20,23,38;
              ((interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (ss:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               ==> ((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                    {(formsubst:(num->term)->form->form) (i:num->term)
                     (p:form) | (p:form) IN (t:form->bool) /\
                                (!(x:num).
                                     (i:num->term) (x:num) IN
                                     (terms:(num#num->bool)->term->bool)
                                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     (ss:form->bool))))}) =
                   ((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                    (t:form->bool)))
              ==> (psatisfiable:(form->bool)->bool)
                  {(formsubst:(num->term)->form->form) (v':num->term)
                   (p:form) | (!(x:num).
                                   (v':num->term) (x:num) IN
                                   (terms:(num#num->bool)->term->bool)
                                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   (ss:form->bool)))) /\
                              (p:form) IN (t:form->bool)} [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,7,14,13,12,18,17,16,20,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPEC (parse_term "ss:form->bool")
     (SPEC (parse_term "t:form->bool") (snd (SPEC_VAR SATISFIES_INSTANCES))))),4,8,7,14,13,12,18,17,16,20,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) CHOOSE_TAC (MATCH_MP VALUATION_EXISTS))),4,8,7,14,13,12,18,17,16,19;
          (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (ss:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (t:form->bool))
          ==> (psatisfiable:(form->bool)->bool)
              {(formsubst:(num->term)->form->form) (v':num->term)
               (p:form) | (!(x:num).
                               (v':num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               (ss:form->bool)))) /\
                          (p:form) IN (t:form->bool)} [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,8,7,14,13,12,15;
          ((FINITE:(form->bool)->bool) (t:form->bool) /\
           (t:form->bool) SUBSET (s:form->bool)
           ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                    (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (ss:form->bool))
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {}) /\
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                    (t:form->bool)))
          ==> (psatisfiable:(form->bool)->bool)
              {(formsubst:(num->term)->form->form) (v':num->term)
               (p:form) | (!(x:num).
                               (v':num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               (ss:form->bool)))) /\
                          (p:form) IN (t:form->bool)} [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,7,14,13,12,40;
          (psatisfiable:(form->bool)->bool)
          {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
          (!(x:num).
               (v':num->term) (x:num) IN
               (terms:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (ss:form->bool)))) /\
          (p:form) IN (t:form->bool)} [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "t:form->bool")))),4,3,8,7,14,13,12,41;
          ((((/\) :bool->bool->bool)
            ((psatisfiable :(form->bool)->bool)
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :((num->term)->bool)->bool)
                (\(v' :num->term).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((IN) :term->(term->bool)->bool)
                           ((v' :num->term) (x :num)))
                          ((terms :(num#num->bool)->term->bool)
                           ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                             (ss :form->bool))))))))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (t :form->bool))))
                    (((formsubst :(num->term)->form->form)
                      (v' :num->term)) (p :form)))))))))))
           ((((SUBSET) :(form->bool)->(form->bool)->bool)
             (u :form->bool))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :((num->term)->bool)->bool)
               (\(v' :num->term).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((IN) :term->(term->bool)->bool)
                          ((v' :num->term) (x :num)))
                         ((terms :(num#num->bool)->term->bool)
                          ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                            (ss :form->bool))))))))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (t :form->bool))))
                   (((formsubst :(num->term)->form->form)
                     (v' :num->term)) (p :form))))))))))) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,7,14,13,12,42;
          ?(A:form->bool).
              (psatisfiable:(form->bool)->bool) (A:form->bool) /\
              (u:form->bool) SUBSET (A:form->bool) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "{formsubst v p |\n                          (!x. v x IN terms (FST (language ss))) /\\\n                          p IN t}")),4,3,8,7,14,13,12,43;
          (psatisfiable:(form->bool)->bool) (u:form->bool) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SATISFIABLE_MONO),4,3,8,7,14,13,12,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,8,7,14,13,12,45;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?t. FINITE(t) /\\ t SUBSET s /\\\n          u SUBSET {formsubst v p |\n                              (!x. v x IN terms (FST (language ss))) /\\\n                                    p IN t}")
  STRIP_ASSUME_TAC),4,3,8,7,10,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    !(B:form->bool).
        (FINITE:(form->bool)->bool) (B:form->bool) /\
        (B:form->bool) SUBSET
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool)))) /\
        (p:form) IN (s:form->bool)}
        ==> (psatisfiable:(form->bool)->bool) (B:form->bool) [46]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "u:form->bool")),4,3,5;
    !(B:form->bool).
        (FINITE:(form->bool)->bool) (B:form->bool) /\
        (B:form->bool) SUBSET
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool)))) /\
        (p:form) IN (s:form->bool)}
        ==> (?(v:form->bool).
                 !(p:form).
                     (p:form) IN (B:form->bool)
                     ==> (pholds:(form->bool)->form->bool)
                         (v:form->bool)
                         (p:form)) [47]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM psatisfiable]),4,3,46;
    ?(v:form->bool).
        !(p:form).
            (p:form) IN
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p:form) | (!(x:num).
                             (v':num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             (ss:form->bool)))) /\
                        (p:form) IN (s:form->bool)}
            ==> (pholds:(form->bool)->form->bool) (v:form->bool)
                (p:form) [48]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC COMPACT_PROP),4,3,47;
    (psatisfiable:(form->bool)->bool)
    {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
    (!(x:num).
         (v':num->term) (x:num) IN
         (terms:(num#num->bool)->term->bool)
         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (ss:form->bool)))) /\
    (p:form) IN (s:form->bool)} [49]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [psatisfiable]),4,3,48;
    !(d:form->bool).
        (d:form->bool) psatisfies
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool)))) /\
        (p:form) IN (s:form->bool)}
        ==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                 (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (ss:form->bool))
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                 (canonical:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (ss:form->bool))
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                 (s:form->bool)) [50]
    proof
      let d be form->bool;
      assume (d:form->bool) psatisfies
             {(formsubst:(num->term)->form->form) (v':num->term)
              (p:form) | (!(x:num).
                              (v':num->term) (x:num) IN
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              (ss:form->bool)))) /\
                         (p:form) IN (s:form->bool)} [51];
      (!(p:form).
           (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
      (d:form->bool) psatisfies
      {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
      (!(x:num).
           (v':num->term) (x:num) IN
           (terms:(num#num->bool)->term->bool)
           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (ss:form->bool)))) /\
      (p:form) IN (s:form->bool)} [52]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,51;
      (canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (ss:form->bool))
      (d:form->bool) satisfies
      (s:form->bool) [53]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PSATISFIES_INSTANCES),4,3,51,52;
      (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (ss:form->bool))
      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (ss:form->bool))
      (d:form->bool)) /\
      (canonical:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (ss:form->bool))
      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (ss:form->bool))
      (d:form->bool)) /\
      (canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (ss:form->bool))
      (d:form->bool) satisfies
      (s:form->bool) [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [CANONICAL_CANON_OF_PROP; INTERPRETATION_CANON_OF_PROP]),4,3,51,53;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "canon_of_prop (language ss) d")),4,3,51,54;
    (?(v:form->bool).
         (v:form->bool) psatisfies
         {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
         (!(x:num).
              (v':num->term) (x:num) IN
              (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (ss:form->bool)))) /\
         (p:form) IN (s:form->bool)})
    ==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
             (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             (canonical:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
             (s:form->bool)) [55]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:form->bool") ASSUME_TAC)),4,3,50;
    (psatisfiable:(form->bool)->bool)
    {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
    (!(x:num).
         (v':num->term) (x:num) IN
         (terms:(num#num->bool)->term->bool)
         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (ss:form->bool)))) /\
    (p:form) IN (s:form->bool)}
    ==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
             (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             (canonical:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (ss:form->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
             (s:form->bool)) [56]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [psatisfiable; GSYM psatisfies]),4,3,55;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "psatisfiable {formsubst v p | (!x. v x IN terms(FST(language ss))) /\\\n                                  p IN s}")
  MP_TAC),4,3,49,56;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tedious lemma about sublanguage.                                          *)
(* ------------------------------------------------------------------------- *)

let INTERPRETATION_RESTRICTLANGUAGE = Miz3_inline.prove
 (`!M s t. t SUBSET s /\ interpretation(language s) M
         ==> interpretation(language t) M`,
  ("@binding:Logic/canon.ml:324:4:INTERPRETATION_RESTRICTLANGUAGE:0", {miz|!(M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)) 
    (s:form->bool) (t:form->bool).
    (t:form->bool) SUBSET (s:form->bool) /\
    (interpretation:(num#num->bool)#(num#num->bool)->(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool))
    (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool))
    ==> (interpretation:(num#num->bool)#(num#num->bool)->(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (t:form->bool))
        (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)) [1]
proof
  !(s:form->bool) (t:form->bool) (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)).
      (t:form->bool) SUBSET (s:form->bool) /\
      (interpretation:(num#num->bool)#(num#num->bool)->(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (s:form->bool))
      (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool))
      ==> (interpretation:(num#num->bool)#(num#num->bool)->(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (t:form->bool))
          (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)) [2]
  proof
    let s t be form->bool;
    let M be (?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool);
    (t:form->bool) SUBSET (s:form->bool)
    ==> (interpretation:(num#num->bool)#(num#num->bool)->(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (s:form->bool))
        (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool))
    ==> (interpretation:(num#num->bool)#(num#num->bool)->(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (t:form->bool))
        (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)) [3]
    proof
      assume (t:form->bool) SUBSET (s:form->bool) [4];
      (!(x:form).
           (x:form) IN (t:form->bool) ==> (x:form) IN (s:form->bool))
      ==> (!(x:num#num).
               (?(t':num#num->bool).
                    (?(f:form).
                         (f:form) IN (t:form->bool) /\
                         (t':num#num->bool) =
                         (functions_form:form->num#num->bool) (f:form)) /\
                    (x:num#num) IN (t':num#num->bool))
               ==> (?(t:num#num->bool).
                        (?(f:form).
                             (f:form) IN (s:form->bool) /\
                             (t:num#num->bool) =
                             (functions_form:form->num#num->bool)
                             (f:form)) /\
                        (x:num#num) IN (t:num#num->bool))) [5]
        from MESON_TAC [];
      (t:form->bool) SUBSET (s:form->bool)
      ==> (UNIONS:((num#num->bool)->bool)->num#num->bool)
          {(functions_form:form->num#num->bool) (f:form) | 
          (f:form) IN
          (t:form->bool)} SUBSET
          (UNIONS:((num#num->bool)->bool)->num#num->bool)
          {(functions_form:form->num#num->bool) (f:form) | 
          (f:form) IN
          (s:form->bool)} [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_UNIONS]),5;
      (UNIONS:((num#num->bool)->bool)->num#num->bool)
      {(functions_form:form->num#num->bool) (f:form) | (f:form) IN
                                                       (t:form->bool)} SUBSET
      (UNIONS:((num#num->bool)->bool)->num#num->bool)
      {(functions_form:form->num#num->bool) (f:form) | (f:form) IN
                                                       (s:form->bool)} [7]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,6;
      (functions:(form->bool)->num#num->bool) (t:form->bool) SUBSET
      (functions:(form->bool)->num#num->bool) (s:form->bool) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [functions]),4,7;
      (interpretation:(num#num->bool)#(num#num->bool)->(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)->bool)
      ((functions:(form->bool)->num#num->bool) (s:form->bool),
       (predicates:(form->bool)->num#num->bool) (s:form->bool))
      (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool))
      ==> (interpretation:(num#num->bool)#(num#num->bool)->(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)->bool)
          ((functions:(form->bool)->num#num->bool) (t:form->bool),
           (predicates:(form->bool)->num#num->bool) (t:form->bool))
          (M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),4,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [language]),4,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INTERPRETATION_EXTENDLANGUAGE = Miz3_inline.prove
 (`!M s t.
        interpretation (language t) M /\
        ~(Dom M :A->bool = EMPTY) /\
        M satisfies t
        ==> ?M'. (Dom M' = Dom M) /\
                 (Pred M' = Pred M) /\
                 interpretation(language s) M' /\
                 M' satisfies t`,
  ("@binding:Logic/canon.ml:335:4:INTERPRETATION_EXTENDLANGUAGE:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
    (s:form->bool) (t:form->bool).
    (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (t:form->bool))
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
      {}) /\
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
    (t:form->bool)
    ==> (?(M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
             (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))
             (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
             (t:form->bool)) [1]
proof
  !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
      (s:form->bool) (t:form->bool).
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
      (t:form->bool)
      ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {})
      ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (t:form->bool))
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ==> (?(M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
               (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (t:form->bool)) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    let s t be form->bool;
    assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (t:form->bool) [3];
    assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) [4];
    assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (t:form->bool))
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [5];
    !(f:num) (l:(A)list).
        (ALL:(A->bool)->(A)list->bool)
        (\(x:A).
             (x:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        (l:(A)list)
        ==> (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s:form->bool)
        ==> (if (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                (functions:(form->bool)->num#num->bool) (t:form->bool)
             then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (l:(A)list)
             else @(a:A).
                      (a:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [6]
    proof
      let f be num;
      let l be (A)list;
      assume (ALL:(A->bool)->(A)list->bool)
             (\(x:A).
                  (x:A) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             (l:(A)list) [7];
      assume (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
             (functions:(form->bool)->num#num->bool) (s:form->bool) [8];
      (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
      (functions:(form->bool)->num#num->bool) (t:form->bool)
      ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (f:num)
          (l:(A)list) IN
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [9]
      proof
        assume (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
               (functions:(form->bool)->num#num->bool) (t:form->bool) [10];
        (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
        (functions:(form->bool)->num#num->bool) (t:form->bool) /\
        (ALL:(A->bool)->(A)list->bool)
        (\(x:A).
             (x:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        (l:(A)list) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,10;
        (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (f:num)
        (l:(A)list) IN
        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [language; interpretation]))),5,4,3,8,7,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,7,10,12;
      ~((f:num),(LENGTH:(A)list->num) (l:(A)list) IN
        (functions:(form->bool)->num#num->bool) (t:form->bool))
      ==> (@(a:A).
               (a:A) IN
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [13]
      proof
        assume ~((f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool) (t:form->bool)) [14];
        ?(a:A).
            (a:A) IN
            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),5,4,3,8,7,14;
        (@(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,8,7,14,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,7,14,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,8,7,9,13;
    !(f:num) (l:(A)list).
        (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
        (functions:(form->bool)->num#num->bool) (s:form->bool) /\
        (ALL:(A->bool)->(A)list->bool)
        (\(x:A).
             (x:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        (l:(A)list)
        ==> (if (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                (functions:(form->bool)->num#num->bool) (t:form->bool)
             then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (l:(A)list)
             else @(a:A).
                      (a:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,6;
    !(v:num->A).
        (!(p:form).
             (!(x:num).
                  (v:num->A) (x:num) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
             (p:form) IN (t:form->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (p:form)) =
        (!(p:form).
             (!(x:num).
                  (v:num->A) (x:num) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
             (p:form) IN (t:form->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                  (\(g:num) (zs:(A)list).
                       if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                          (functions:(form->bool)->num#num->bool)
                          (t:form->bool)
                       then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (g:num)
                            (zs:(A)list)
                       else @(a:A).
                                (a:A) IN
                                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
                  (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (v:num->A)
                 (p:form)) [18]
    proof
      let v be num->A;
      !(p:form).
          ((!(x:num).
                (v:num->A) (x:num) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
           (p:form) IN (t:form->bool)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form)) =
          ((!(x:num).
                (v:num->A) (x:num) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
           (p:form) IN (t:form->bool)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                (\(g:num) (zs:(A)list).
                     if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                        (functions:(form->bool)->num#num->bool)
                        (t:form->bool)
                     then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (g:num)
                          (zs:(A)list)
                     else @(a:A).
                              (a:A) IN
                              (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
                (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               (v:num->A)
               (p:form)) [19]
      proof
        let p be form;
        (p:form) IN (t:form->bool)
        ==> (!(x:num).
                 (v:num->A) (x:num) IN
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form) =
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (\(g:num) (zs:(A)list).
                  if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                     (functions:(form->bool)->num#num->bool)
                     (t:form->bool)
                  then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (g:num)
                       (zs:(A)list)
                  else @(a:A).
                           (a:A) IN
                           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
             (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
            (v:num->A)
            (p:form) [20]
        proof
          assume (p:form) IN (t:form->bool) [21];
          assume !(x:num).
                     (v:num->A) (x:num) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [22];
          !(f:num) (zs:(A)list).
              (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
              (functions_form:form->num#num->bool) (p:form)
              ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (zs:(A)list) =
                  (if (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                      (functions:(form->bool)->num#num->bool)
                      (t:form->bool)
                   then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (f:num)
                        (zs:(A)list)
                   else @(a:A).
                            (a:A) IN
                            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) [23]
          proof
            let f be num;
            let zs be (A)list;
            assume (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                   (functions_form:form->num#num->bool) (p:form) [24];
            (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
            (functions:(form->bool)->num#num->bool) (t:form->bool)
            ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (zs:(A)list) =
                (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (zs:(A)list) [25]
            proof
              assume (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                     (functions:(form->bool)->num#num->bool)
                     (t:form->bool) [26];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,22,21,24,26;
            ~((f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
              (functions:(form->bool)->num#num->bool) (t:form->bool))
            ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (zs:(A)list) =
                (@(a:A).
                     (a:A) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) [27]
            proof
              assume ~((f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                       (functions:(form->bool)->num#num->bool)
                       (t:form->bool)) [28];
              ~(?(t':num#num->bool).
                    (?(f:form).
                         (f:form) IN (t:form->bool) /\
                         (t':num#num->bool) =
                         (functions_form:form->num#num->bool) (f:form)) /\
                    (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                    (t':num#num->bool))
              ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (zs:(A)list) =
                  (@(a:A).
                       (a:A) IN
                       (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) [29]
              proof
                assume ~(?(t':num#num->bool).
                           (?(f:form).
                                (f:form) IN (t:form->bool) /\
                                (t':num#num->bool) =
                                (functions_form:form->num#num->bool)
                                (f:form)) /\
                           (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                           (t':num#num->bool)) [30];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,22,21,24,30;
              (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (f:num)
              (zs:(A)list) =
              (@(a:A).
                   (a:A) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [functions; IN_UNIONS; IN_ELIM_THM])),5,4,3,22,21,24,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,22,21,24,28,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,22,21,24,25,27;
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
           (\(g:num) (zs:(A)list).
                if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                   (functions:(form->bool)->num#num->bool)
                   (t:form->bool)
                then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (g:num)
                     (zs:(A)list)
                else @(a:A).
                         (a:A) IN
                         (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
           (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
          (!(P:num) (zs:(A)list).
               (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (P:num)
               (zs:(A)list) =
               (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
               ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                (\(g:num) (zs:(A)list).
                     if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                        (functions:(form->bool)->num#num->bool)
                        (t:form->bool)
                     then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (g:num)
                          (zs:(A)list)
                     else @(a:A).
                              (a:A) IN
                              (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
                (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               (P:num)
               (zs:(A)list)) /\
          (!(f:num) (zs:(A)list).
               (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
               (functions_form:form->num#num->bool) (p:form)
               ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (f:num)
                   (zs:(A)list) =
                   (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                   ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                    (\(g:num) (zs:(A)list).
                         if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                            (functions:(form->bool)->num#num->bool)
                            (t:form->bool)
                         then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (g:num)
                              (zs:(A)list)
                         else @(a:A).
                                  (a:A) IN
                                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
                    (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                   (f:num)
                   (zs:(A)list)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF]),5,4,3,22,21,23;
          !(v:num->A).
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A)
              (p:form) =
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
               (\(g:num) (zs:(A)list).
                    if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                       (functions:(form->bool)->num#num->bool)
                       (t:form->bool)
                    then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (g:num)
                         (zs:(A)list)
                    else @(a:A).
                             (a:A) IN
                             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
               (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
              (v:num->A)
              (p:form) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_FUNCTIONS),5,4,3,22,21,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),5,4,3,22,21,33;
        (!(x:num).
             (v:num->A) (x:num) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
        (p:form) IN (t:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form) =
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (\(g:num) (zs:(A)list).
                  if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                     (functions:(form->bool)->num#num->bool)
                     (t:form->bool)
                  then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (g:num)
                       (zs:(A)list)
                  else @(a:A).
                           (a:A) IN
                           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
             (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
            (v:num->A)
            (p:form) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),5,4,3,34;
      (\(p:form).
           (!(x:num).
                (v:num->A) (x:num) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
           (p:form) IN (t:form->bool)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form)) =
      (\(p:form).
           (!(x:num).
                (v:num->A) (x:num) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
           (p:form) IN (t:form->bool)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                (\(g:num) (zs:(A)list).
                     if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                        (functions:(form->bool)->num#num->bool)
                        (t:form->bool)
                     then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (g:num)
                          (zs:(A)list)
                     else @(a:A).
                              (a:A) IN
                              (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
                (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               (v:num->A)
               (p:form)) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABS_TAC),5,4,3,19;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,4,3,35;
    (\(v:num->A).
         !(p:form).
             (!(x:num).
                  (v:num->A) (x:num) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
             (p:form) IN (t:form->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (p:form)) =
    (\(v:num->A).
         !(p:form).
             (!(x:num).
                  (v:num->A) (x:num) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
             (p:form) IN (t:form->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                  (\(g:num) (zs:(A)list).
                       if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                          (functions:(form->bool)->num#num->bool)
                          (t:form->bool)
                       then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (g:num)
                            (zs:(A)list)
                       else @(a:A).
                                (a:A) IN
                                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
                  (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (v:num->A)
                 (p:form)) [36]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABS_TAC),5,4,3,18;
    (!(v:num->A) (p:form).
         (!(x:num).
              (v:num->A) (x:num) IN
              (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
         (p:form) IN (t:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form)) =
    (!(v:num->A) (p:form).
         (!(x:num).
              (v:num->A) (x:num) IN
              (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
         (p:form) IN (t:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
              (\(g:num) (zs:(A)list).
                   if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                      (functions:(form->bool)->num#num->bool)
                      (t:form->bool)
                   then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (g:num)
                        (zs:(A)list)
                   else @(a:A).
                            (a:A) IN
                            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
              (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             (v:num->A)
             (p:form)) [37]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,4,3,36;
    (!(v:num->A) (p:form).
         (!(x:num).
              (v:num->A) (x:num) IN
              (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
         (p:form) IN (t:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> (!(v:num->A) (p:form).
             (!(x:num).
                  (v:num->A) (x:num) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
             (p:form) IN (t:form->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                  (\(g:num) (zs:(A)list).
                       if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                          (functions:(form->bool)->num#num->bool)
                          (t:form->bool)
                       then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (g:num)
                            (zs:(A)list)
                       else @(a:A).
                                (a:A) IN
                                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
                  (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (v:num->A)
                 (p:form)) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),5,4,3,37;
    (!(v:num->A) (p:form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p:form) IN (t:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> (!(v:num->A) (p:form).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
              (\(g:num) (zs:(A)list).
                   if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                      (functions:(form->bool)->num#num->bool)
                      (t:form->bool)
                   then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (g:num)
                        (zs:(A)list)
                   else @(a:A).
                            (a:A) IN
                            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
              (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             (v:num->A) /\
             (p:form) IN (t:form->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                  (\(g:num) (zs:(A)list).
                       if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                          (functions:(form->bool)->num#num->bool)
                          (t:form->bool)
                       then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (g:num)
                            (zs:(A)list)
                       else @(a:A).
                                (a:A) IN
                                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
                  (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (v:num->A)
                 (p:form)) [39]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF]),5,4,3,38;
    (!(v:num->A) (p:form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p:form) IN (t:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
        (\(g:num) (zs:(A)list).
             if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                (functions:(form->bool)->num#num->bool) (t:form->bool)
             then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (g:num)
                  (zs:(A)list)
             else @(a:A).
                      (a:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
        (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
        (t:form->bool) [40]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [satisfies]),5,4,3,39;
    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
    (\(g:num) (zs:(A)list).
         if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
            (functions:(form->bool)->num#num->bool) (t:form->bool)
         then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (g:num)
              (zs:(A)list)
         else @(a:A).
                  (a:A) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
    (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
    (t:form->bool) [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [satisfies]))),5,4,3,40;
    (!(f:num) (l:(A)list).
         (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
         (functions:(form->bool)->num#num->bool) (s:form->bool) /\
         (ALL:(A->bool)->(A)list->bool)
         (\(x:A).
              (x:A) IN
              (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
         (l:(A)list)
         ==> (if (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool) (t:form->bool)
              then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (f:num)
                   (l:(A)list)
              else @(a:A).
                       (a:A) IN
                       (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
    (\(g:num) (zs:(A)list).
         if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
            (functions:(form->bool)->num#num->bool) (t:form->bool)
         then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (g:num)
              (zs:(A)list)
         else @(a:A).
                  (a:A) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
    (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
    (t:form->bool) [42]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,17,41;
    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
     (\(g:num) (zs:(A)list).
          if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
             (functions:(form->bool)->num#num->bool) (t:form->bool)
          then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (g:num)
               (zs:(A)list)
          else @(a:A).
                   (a:A) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
     (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) =
    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
     (\(g:num) (zs:(A)list).
          if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
             (functions:(form->bool)->num#num->bool) (t:form->bool)
          then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (g:num)
               (zs:(A)list)
          else @(a:A).
                   (a:A) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
     (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) =
    (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool))
    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
     (\(g:num) (zs:(A)list).
          if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
             (functions:(form->bool)->num#num->bool) (t:form->bool)
          then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (g:num)
               (zs:(A)list)
          else @(a:A).
                   (a:A) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
     (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
    (\(g:num) (zs:(A)list).
         if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
            (functions:(form->bool)->num#num->bool) (t:form->bool)
         then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (g:num)
              (zs:(A)list)
         else @(a:A).
                  (a:A) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))),
    (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
    (t:form->bool) [43]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF; interpretation; language]),5,4,3,42;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "Dom(M):A->bool,\n              (\\g zs. if (g,LENGTH zs) IN functions t then Fun(M) g zs\n                      else @a. a IN Dom(M)),\n              Pred(M)")),5,4,3,43;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Generalize to any formulas, via Skolemization.                            *)
(* ------------------------------------------------------------------------- *)

let COMPACT_LS = Miz3_inline.prove
 (`(!t. FINITE t /\ t SUBSET s ==> ?M. interpretation(language s) M /\
                                       ~(Dom(M):A->bool = EMPTY) /\
                                       M satisfies t)
   ==> ?C. interpretation (language s) C /\
           ~(Dom(C):term->bool = EMPTY) /\
           C satisfies s`,
  ("@binding:Logic/canon.ml:372:4:COMPACT_LS:0", {miz|parameter s be form->bool;
(!(t:form->bool).
     (FINITE:(form->bool)->bool) (t:form->bool) /\
     (t:form->bool) SUBSET (s:form->bool)
     ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
              (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s:form->bool))
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
              ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                {}) /\
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
              (t:form->bool)))
==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
         (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s:form->bool))
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
         ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           {}) /\
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
         (s:form->bool)) [1]
proof
  assume !(t:form->bool).
             (FINITE:(form->bool)->bool) (t:form->bool) /\
             (t:form->bool) SUBSET (s:form->bool)
             ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                      (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      (s:form->bool))
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                        {}) /\
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                      (t:form->bool)) [2];
  (((!) :((form->bool)->bool)->bool)
   (\(u :form->bool).
    ((((==>) :bool->bool->bool)
      ((((SUBSET) :(form->bool)->(form->bool)->bool) (u :form->bool))
       ((GSPEC :(form->bool)->form->bool)
        (\(v :form).
         (((?) :(form->bool)->bool)
          (\(p :form).
           ((((SETSPEC :form->bool->form->bool) (v :form))
             ((((IN) :form->(form->bool)->bool) (p :form))
              (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
     ((((==>) :bool->bool->bool)
       ((FINITE :(form->bool)->bool) (u :form->bool)))
      (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
       (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        ((((/\) :bool->bool->bool)
          (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :(A->bool)->(A->bool)->bool)
              ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
             (EMPTY :A->bool))))
          ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
           (u :form->bool)))))))))) [3]
  proof
    let u be form->bool;
    assume (u:form->bool) SUBSET
           {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)} [4];
    assume (FINITE:(form->bool)->bool) (u:form->bool) [5];
    ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool) ((FINITE :(form->bool)->bool) (u :form->bool)))
    ((((==>) :bool->bool->bool)
    ((((SUBSET) :(form->bool)->(form->bool)->bool) (u :form->bool))
    ((GSPEC :(form->bool)->form->bool)
    (\(v :form).
    (((?) :(form->bool)->bool)
    (\(p :form).
    ((((SETSPEC :form->bool->form->bool) (v :form))
      ((((IN) :form->(form->bool)->bool) (p :form)) (s :form->bool)))
     ((SKOLEM :form->form) (p :form)))))))))
    (((?) :((form->bool)->bool)->bool)
    (\(t :form->bool).
    ((((/\) :bool->bool->bool)
    ((FINITE :(form->bool)->bool) (t :form->bool)))
    ((((/\) :bool->bool->bool)
    ((((SUBSET) :(form->bool)->(form->bool)->bool) (t :form->bool))
    (s :form->bool)))
    ((((=) :(form->bool)->(form->bool)->bool) (u :form->bool))
    ((GSPEC :(form->bool)->form->bool)
    (\(v :form).
     (((?) :(form->bool)->bool)
      (\(p :form).
       ((((SETSPEC :form->bool->form->bool) (v :form))
         ((((IN) :form->(form->bool)->bool) (p :form)) (t :form->bool)))
        ((SKOLEM :form->form) (p :form)))))))))))))))
    (((?) :((form->bool)->bool)->bool)
    (\(t :form->bool).
    ((((/\) :bool->bool->bool)
    ((((=) :(form->bool)->(form->bool)->bool) (u :form->bool))
    ((GSPEC :(form->bool)->form->bool)
    (\(v :form).
    (((?) :(form->bool)->bool)
    (\(p :form).
    ((((SETSPEC :form->bool->form->bool) (v :form))
      ((((IN) :form->(form->bool)->bool) (p :form)) (t :form->bool)))
     ((SKOLEM :form->form) (p :form)))))))))
    ((((/\) :bool->bool->bool)
    ((FINITE :(form->bool)->bool) (t :form->bool)))
    ((((SUBSET) :(form->bool)->(form->bool)->bool) (t :form->bool))
    (s :form->bool))))))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [CONJ_ACI]),2,5,4;
    ?(t:form->bool).
        (u:form->bool) =
        {(SKOLEM:form->form) (p:form) | (p:form) IN (t:form->bool)} /\
        (FINITE:(form->bool)->bool) (t:form->bool) /\
        (t:form->bool) SUBSET (s:form->bool) [7] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "s:form->bool"; parse_term "u:form->bool"]
     FINITE_SUBSET_SKOLEM)),2,5,4,6;
    (((!) :((form->bool)->bool)->bool)
     (\(t :form->bool).
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(form->bool)->(form->bool)->bool) (t :form->bool))
         (s :form->bool)))
       ((((==>) :bool->bool->bool)
         ((FINITE :(form->bool)->bool) (t :form->bool)))
        ((((==>) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (t :form->bool))) ((SKOLEM :form->form) (p :form))))))))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
         ((((==>) :bool->bool->bool)
           ((FINITE :(form->bool)->bool)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (t :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
          (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
           (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            ((((/\) :bool->bool->bool)
              (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (s :form->bool)))
                      ((SKOLEM :form->form) (p :form)))))))))
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :(A->bool)->(A->bool)->bool)
                  ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                 (EMPTY :A->bool))))
              ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (t :form->bool)))
                    ((SKOLEM :form->form) (p :form)))))))))))))))))) [8]
    proof
      let t be form->bool;
      assume (t:form->bool) SUBSET (s:form->bool) [9];
      assume (FINITE:(form->bool)->bool) (t:form->bool) [10];
      assume {(SKOLEM:form->form) (p:form) | (p:form) IN (t:form->bool)} SUBSET
             {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)} [11];
      assume (FINITE:(form->bool)->bool)
             {(SKOLEM:form->form) (p:form) | (p:form) IN (t:form->bool)} [12];
      !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
          (t:form->bool)
          ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                {})
          ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s:form->bool))
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                   (s:form->bool)})
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                   (t:form->bool)}) [13]
      proof
        let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
        assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (t:form->bool) [14];
        assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) [15];
        assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [16];
        (t:form->bool) SUBSET (s:form->bool) /\
        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (s:form->bool))
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,16,15,14;
        ?(s:form->bool).
            (t:form->bool) SUBSET (s:form->bool) /\
            (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s:form->bool))
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:form->bool")),12,11,10,9,16,15,14,17;
        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (t:form->bool))
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_RESTRICTLANGUAGE),12,11,10,9,16,15,14,18;
        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {}) /\
        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (t:form->bool))
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
        (t:form->bool) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,16,15,14,19;
        ?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (t:form->bool))
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
            (t:form->bool) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M:(A->bool)#(num->A list->A)#(num->A list->bool)")),12,11,10,9,16,15,14,20;
        (((!) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
         (\(M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
          ((((==>) :bool->bool->bool)
            ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
              (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (t :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           ((((==>) :bool->bool->bool)
             (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (t :form->bool)))
                     ((SKOLEM :form->form) (p :form)))))))))
              (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :(A->bool)->(A->bool)->bool)
                 ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                (EMPTY :A->bool))))
             (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
              (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               ((((/\) :bool->bool->bool)
                 (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                    ((GSPEC :(form->bool)->form->bool)
                     (\(v :form).
                      (((?) :(form->bool)->bool)
                       (\(p :form).
                        ((((SETSPEC :form->bool->form->bool) (v :form))
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (s :form->bool)))
                         ((SKOLEM :form->form) (p :form)))))))))
                  (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :(A->bool)->(A->bool)->bool)
                     ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                    (EMPTY :A->bool))))
                 ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (t :form->bool)))
                       ((SKOLEM :form->form) (p :form))))))))))))))))) [22]
        proof
          let M0 be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
          assume (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                 {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                 (t:form->bool)} [23];
          assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                 (t:form->bool)})
                 (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [24];
          assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {}) [25];
          (((!) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
           (\(M1 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            ((((==>) :bool->bool->bool)
              ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                (M1 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (t :form->bool)))
                    ((SKOLEM :form->form) (p :form)))))))))
             ((((==>) :bool->bool->bool)
               (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool)))
                       ((SKOLEM :form->form) (p :form)))))))))
                (M1 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
              ((((==>) :bool->bool->bool)
                ((((=) :(num->(A)list->bool)->(num->(A)list->bool)->bool)
                  ((Pred :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                   (M1 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                 ((Pred :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                  (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))))
               ((((==>) :bool->bool->bool)
                 ((((=) :(A->bool)->(A->bool)->bool)
                   ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M1 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                  ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))))
                (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
                 (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                  ((((/\) :bool->bool->bool)
                    (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                      ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                       ((GSPEC :(form->bool)->form->bool)
                        (\(v :form).
                         (((?) :(form->bool)->bool)
                          (\(p :form).
                           ((((SETSPEC :form->bool->form->bool)
                              (v :form))
                             ((((IN) :form->(form->bool)->bool)
                               (p :form)) (s :form->bool)))
                            ((SKOLEM :form->form) (p :form)))))))))
                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                   ((((/\) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :(A->bool)->(A->bool)->bool)
                        ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                       (EMPTY :A->bool))))
                    ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                     ((GSPEC :(form->bool)->form->bool)
                      (\(v :form).
                       (((?) :(form->bool)->bool)
                        (\(p :form).
                         ((((SETSPEC :form->bool->form->bool)
                            (v :form))
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (t :form->bool)))
                          ((SKOLEM :form->form) (p :form)))))))))))))))))) [26]
          proof
            let M1 be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
            assume (M1:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                   (t:form->bool)} [27];
            assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                   (s:form->bool)})
                   (M1:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [28];
            assume (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                   (M1:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                   (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [29];
            assume (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M1:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [30];
            (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)})
            (M1:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M1:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (M1:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
            {(SKOLEM:form->form) (p:form) | (p:form) IN (t:form->bool)} [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,16,15,14,25,24,23,30,29,28,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M1:(A->bool)#(num->A list->A)#(num->A list->bool)")),12,11,10,9,16,15,14,25,24,23,30,29,28,27,31;
          ((((==>) :bool->bool->bool)
            (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
             (\(M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
              ((((/\) :bool->bool->bool)
                ((((=) :(A->bool)->(A->bool)->bool)
                  ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                 ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))))
               ((((/\) :bool->bool->bool)
                 ((((=) :(num->(A)list->bool)->(num->(A)list->bool)->bool)
                   ((Pred :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                    (M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                  ((Pred :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                   (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))))
                ((((/\) :bool->bool->bool)
                  (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                    ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                     ((GSPEC :(form->bool)->form->bool)
                      (\(v :form).
                       (((?) :(form->bool)->bool)
                        (\(p :form).
                         ((((SETSPEC :form->bool->form->bool)
                            (v :form))
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (s :form->bool)))
                          ((SKOLEM :form->form) (p :form)))))))))
                   (M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                 ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                   (M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (t :form->bool)))
                       ((SKOLEM :form->form) (p :form))))))))))))))
           (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
            (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             ((((/\) :bool->bool->bool)
               (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool)))
                       ((SKOLEM :form->form) (p :form)))))))))
                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :(A->bool)->(A->bool)->bool)
                   ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                  (EMPTY :A->bool))))
               ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (t :form->bool)))
                     ((SKOLEM :form->form) (p :form))))))))))))) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN
     (parse_term "M1:(A->bool)#(num->A list->A)#(num->A list->bool)")
     STRIP_ASSUME_TAC)),12,11,10,9,16,15,14,25,24,23,26;
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                  ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (t :form->bool)))
                        ((SKOLEM :form->form) (p :form)))))))))
                 (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :(A->bool)->(A->bool)->bool)
                    ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                   (EMPTY :A->bool))))
                ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                  (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (t :form->bool)))
                      ((SKOLEM :form->form) (p :form)))))))))))
             (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
              (\(M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               ((((/\) :bool->bool->bool)
                 ((((=) :(A->bool)->(A->bool)->bool)
                   ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                  ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))))
                ((((/\) :bool->bool->bool)
                  ((((=) :(num->(A)list->bool)->(num->(A)list->bool)->bool)
                    ((Pred :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                     (M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                   ((Pred :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                    (M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))))
                 ((((/\) :bool->bool->bool)
                   (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                     ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                      ((GSPEC :(form->bool)->form->bool)
                       (\(v :form).
                        (((?) :(form->bool)->bool)
                         (\(p :form).
                          ((((SETSPEC :form->bool->form->bool)
                             (v :form))
                            ((((IN) :form->(form->bool)->bool)
                              (p :form)) (s :form->bool)))
                           ((SKOLEM :form->form) (p :form)))))))))
                    (M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                  ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                    (M' :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (t :form->bool)))
                        ((SKOLEM :form->form) (p :form)))))))))))))))
           (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
            (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             ((((/\) :bool->bool->bool)
               (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool)))
                       ((SKOLEM :form->form) (p :form)))))))))
                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
              ((((/\) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :(A->bool)->(A->bool)->bool)
                   ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                  (EMPTY :A->bool))))
               ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (t :form->bool)))
                     ((SKOLEM :form->form) (p :form))))))))))))) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,16,15,14,25,24,23,32;
          (!(s:form->bool) (t:form->bool).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (t:form->bool))
               (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (t:form->bool)
               ==> (?(M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                        (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                        (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                        (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                        (M0:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        (s:form->bool))
                        (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                        (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                        (t:form->bool)))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                   (s:form->bool)})
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   {(SKOLEM:form->form) (p:form) | (p:form) IN
                                                   (t:form->bool)}) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "{SKOLEM p | p IN s}"; parse_term "{SKOLEM p | p IN t}"]))),12,11,10,9,16,15,14,25,24,23,33;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPEC (parse_term "M0:(A->bool)#(num->A list->A)#(num->A list->bool)")
     INTERPRETATION_EXTENDLANGUAGE)),12,11,10,9,16,15,14,25,24,23,34;
        ((((==>) :bool->bool->bool)
          (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
           (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :(A->bool)->(A->bool)->bool)
                 ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                (EMPTY :A->bool))))
             ((((/\) :bool->bool->bool)
               (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (t :form->bool)))
                       ((SKOLEM :form->form) (p :form)))))))))
                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
              ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (t :form->bool)))
                    ((SKOLEM :form->form) (p :form)))))))))))))
         (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
          (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           ((((/\) :bool->bool->bool)
             (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool)))
                     ((SKOLEM :form->form) (p :form)))))))))
              (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :(A->bool)->(A->bool)->bool)
                 ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                (EMPTY :A->bool))))
             ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (t :form->bool)))
                   ((SKOLEM :form->form) (p :form))))))))))))) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN
     (parse_term "M0:(A->bool)#(num->A list->A)#(num->A list->bool)")
     STRIP_ASSUME_TAC)),12,11,10,9,16,15,14,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(?M. ~(Dom M:A->bool = EMPTY) /\\\n           interpretation(language t) M /\\\n           M satisfies t)")
  ((o) MP_TAC (GEN_REWRITE_RULE I [SKOLEM_SATISFIABLE]))),12,11,10,9,16,15,14,21,35;
      (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (t:form->bool))
      ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(SKOLEM:form->form) (p:form) | (p:form) IN
                                               (s:form->bool)})
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               {(SKOLEM:form->form) (p:form) | (p:form) IN
                                               (t:form->bool)}) [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN
     (parse_term "M:(A->bool)#(num->A list->A)#(num->A list->bool)")
     STRIP_ASSUME_TAC)),12,11,10,9,13;
      ((FINITE:(form->bool)->bool) (t:form->bool) /\
       (t:form->bool) SUBSET (s:form->bool)
       ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s:form->bool))
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {}) /\
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                (t:form->bool)))
      ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(SKOLEM:form->form) (p:form) | (p:form) IN
                                               (s:form->bool)})
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               {(SKOLEM:form->form) (p:form) | (p:form) IN
                                               (t:form->bool)}) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,36;
      ?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
          (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)})
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
          ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {}) /\
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
          {(SKOLEM:form->form) (p:form) | (p:form) IN (t:form->bool)} [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "t:form->bool")))),2,12,11,10,9,37;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),2,12,11,10,9,38;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?t. (u = {SKOLEM p | p IN t}) /\\\n                      FINITE t /\\ t SUBSET s")
  (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))),2,5,4,7,8;
  (((!) :((form->bool)->bool)->bool)
   (\(u :form->bool).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((FINITE :(form->bool)->bool) (u :form->bool)))
       ((((SUBSET) :(form->bool)->(form->bool)->bool) (u :form->bool))
        ((GSPEC :(form->bool)->form->bool)
         (\(v :form).
          (((?) :(form->bool)->bool)
           (\(p :form).
            ((((SETSPEC :form->bool->form->bool) (v :form))
              ((((IN) :form->(form->bool)->bool) (p :form))
               (s :form->bool))) ((SKOLEM :form->form) (p :form))))))))))
     (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
      (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       ((((/\) :bool->bool->bool)
         (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
           ((language :(form->bool)->(num#num->bool)#(num#num->bool))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :(A->bool)->(A->bool)->bool)
             ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
            (EMPTY :A->bool))))
         ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
          (u :form->bool))))))))) [39]
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),2,3;
  ((((==>) :bool->bool->bool)
    (((!) :((form->bool)->bool)->bool)
     (\(u :form->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((FINITE :(form->bool)->bool) (u :form->bool)))
         ((((SUBSET) :(form->bool)->(form->bool)->bool)
           (u :form->bool))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (s :form->bool))) ((SKOLEM :form->form) (p :form))))))))))
       (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
        (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ((((/\) :bool->bool->bool)
           (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
             ((language :(form->bool)->(num#num->bool)#(num#num->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((SKOLEM :form->form) (p :form)))))))))
            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :(A->bool)->(A->bool)->bool)
               ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
              (EMPTY :A->bool))))
           ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
             (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
            (u :form->bool))))))))))
   (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
    (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
     ((((/\) :bool->bool->bool)
       (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
         ((language :(form->bool)->(num#num->bool)#(num#num->bool))
          (s :form->bool)))
        (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :(term->bool)->(term->bool)->bool)
           ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          (EMPTY :term->bool))))
       ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
         (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
        (s :form->bool))))))) [40]
  proof
    assume (((!) :((form->bool)->bool)->bool)
            (\(u :form->bool).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((FINITE :(form->bool)->bool) (u :form->bool)))
                ((((SUBSET) :(form->bool)->(form->bool)->bool)
                  (u :form->bool))
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (s :form->bool)))
                      ((SKOLEM :form->form) (p :form))))))))))
              (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
               (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                ((((/\) :bool->bool->bool)
                  (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                    ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                     ((GSPEC :(form->bool)->form->bool)
                      (\(v :form).
                       (((?) :(form->bool)->bool)
                        (\(p :form).
                         ((((SETSPEC :form->bool->form->bool)
                            (v :form))
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (s :form->bool)))
                          ((SKOLEM :form->form) (p :form)))))))))
                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                 ((((/\) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :(A->bool)->(A->bool)->bool)
                      ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                     (EMPTY :A->bool))))
                  ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                   (u :form->bool))))))))) [41];
    !(p':form) (p:form).
        (p:form) = (SKOLEM:form->form) (p':form)
        ==> (p':form) IN (s:form->bool)
        ==> (qfree:form->bool) (p:form) [42]
    proof
      let p' p be form;
      assume (p:form) = (SKOLEM:form->form) (p':form) [43];
      assume (p':form) IN (s:form->bool) [44];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SKOLEM_QFREE]),2,41,44,43;
    !(p:form).
        (?(p':form).
             (p':form) IN (s:form->bool) /\
             (p:form) = (SKOLEM:form->form) (p':form))
        ==> (qfree:form->bool) (p:form) [45]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),2,41,42;
    !(p:form).
        (p:form) IN
        {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)}
        ==> (qfree:form->bool) (p:form) [46]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),2,41,45;
    (((!) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
     (\(y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :(term->bool)->(term->bool)->bool)
              ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
             ((terms :(num#num->bool)->term->bool)
              ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
               ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool)))
                     ((SKOLEM :form->form) (p :form))))))))))))
           (((!) :(num->bool)->bool)
            (\(f :num).
             ((((=) :((term)list->term)->((term)list->term)->bool)
               (((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (f :num))) ((Fn :num->(term)list->term) (f :num)))))))
         ((((/\) :bool->bool->bool)
           (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language :(form->bool)->(num#num->bool)#(num#num->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((SKOLEM :form->form) (p :form)))))))))
            (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
            (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :(term->bool)->(term->bool)->bool)
            ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
           (EMPTY :term->bool))))
        ((((/\) :bool->bool->bool)
          (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
         ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
           (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (s :form->bool))) ((SKOLEM :form->form) (p :form))))))))))))) [47]
    proof
      let y be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
      ((((==>) :bool->bool->bool)
        ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
          (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
         ((GSPEC :(form->bool)->form->bool)
          (\(v :form).
           (((?) :(form->bool)->bool)
            (\(p :form).
             ((((SETSPEC :form->bool->form->bool) (v :form))
               ((((IN) :form->(form->bool)->bool) (p :form))
                (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
       ((((==>) :bool->bool->bool)
         (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language :(form->bool)->(num#num->bool)#(num#num->bool))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
          (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(f :num).
            ((((=) :((term)list->term)->((term)list->term)->bool)
              (((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (f :num))) ((Fn :num->(term)list->term) (f :num))))))
         ((((==>) :bool->bool->bool)
           ((((=) :(term->bool)->(term->bool)->bool)
             ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
            ((terms :(num#num->bool)->term->bool)
             ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language :(form->bool)->(num#num->bool)#(num#num->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (s :form->bool)))
                    ((SKOLEM :form->form) (p :form))))))))))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :(term->bool)->(term->bool)->bool)
               ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
              (EMPTY :term->bool))))
           ((((/\) :bool->bool->bool)
             (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
               ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (s :form->bool)))
                     ((SKOLEM :form->form) (p :form)))))))))
              (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
            ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
              (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))))))) [48]
      proof
        assume (y:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
               {(SKOLEM:form->form) (p:form) | (p:form) IN
                                               (s:form->bool)} [49];
        assume (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(SKOLEM:form->form) (p:form) | (p:form) IN
                                               (s:form->bool)})
               (y:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [50];
        assume !(f:num).
                   (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                   (y:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (f:num) =
                   (Fn:num->(term)list->term) (f:num) [51];
        assume (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (y:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (terms:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(SKOLEM:form->form) (p:form) | (p:form) IN
                                               (s:form->bool)})) [52];
        ~(!(x:term).
              ~(terms:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(SKOLEM:form->form) (p:form) | (s:form->bool) (p:form)}))
               (x:term)) [53]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [terms_RULES]),2,41,52,51,50,49;
        ~((terms:(num#num->bool)->term->bool)
          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          {(SKOLEM:form->form) (p:form) | (p:form) IN (s:form->bool)})) =
          {}) [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN]),2,41,52,51,50,49,53;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,41,52,51,50,49,54;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),2,41,48;
    (((!) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
     (\(y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((canonical :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
         ((((/\) :bool->bool->bool)
           (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language :(form->bool)->(num#num->bool)#(num#num->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((SKOLEM :form->form) (p :form)))))))))
            (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
            (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :(term->bool)->(term->bool)->bool)
            ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
           (EMPTY :term->bool))))
        ((((/\) :bool->bool->bool)
          (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
         ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
           (y :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (s :form->bool))) ((SKOLEM :form->form) (p :form))))))))))))) [55]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [canonical]),2,41,47;
    ((((==>) :bool->bool->bool)
      (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
       (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        ((((/\) :bool->bool->bool)
          (((canonical :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
         ((((/\) :bool->bool->bool)
           (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language :(form->bool)->(num#num->bool)#(num#num->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((SKOLEM :form->form) (p :form)))))))))
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))))))
     (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
      (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :(term->bool)->(term->bool)->bool)
            ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
           (EMPTY :term->bool))))
        ((((/\) :bool->bool->bool)
          (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
         ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((IN) :form->(form->bool)->bool) (p :form))
                 (s :form->bool))) ((SKOLEM :form->form) (p :form))))))))))))) [56]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(!y. p y ==> p' y)\\n     ==> (?x. p x) ==> (?x. p' x)\"),\n      (MESON_TAC [])) in\nMATCH_MP_TAC lemma"),2,41,55;
    ((((==>) :bool->bool->bool)
      (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
       (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        ((((/\) :bool->bool->bool)
          (((canonical :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
         ((((/\) :bool->bool->bool)
           (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language :(form->bool)->(num#num->bool)#(num#num->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((SKOLEM :form->form) (p :form)))))))))
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))))))
     (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
      (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :(term->bool)->(term->bool)->bool)
            ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
           (EMPTY :term->bool))))
        ((((/\) :bool->bool->bool)
          (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             (s :form->bool)))
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
         ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (s :form->bool))))))) [57]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [SKOLEM_SATISFIABLE]),2,41,56;
    ((((==>) :bool->bool->bool)
      (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
       (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        ((((/\) :bool->bool->bool)
          (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language :(form->bool)->(num#num->bool)#(num#num->bool))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
         ((((/\) :bool->bool->bool)
           (((canonical :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language :(form->bool)->(num#num->bool)#(num#num->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((SKOLEM :form->form) (p :form)))))))))
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))))))
     (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
      (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
       ((((/\) :bool->bool->bool)
         (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language :(form->bool)->(num#num->bool)#(num#num->bool))
            (s :form->bool)))
          (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :(term->bool)->(term->bool)->bool)
             ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
            (EMPTY :term->bool))))
         ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (s :form->bool))))))) [58]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [AC CONJ_ACI (parse_term "a /\\ b /\\ c <=> b /\\ a /\\ c")]),2,41,57;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((==>) :bool->bool->bool)
            ((((IN) :form->(form->bool)->bool) (p :form))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))) ((SKOLEM :form->form) (p :form)))))))))
           ((qfree :form->bool) (p :form))))))
       (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
        (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
         ((((/\) :bool->bool->bool)
           (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language :(form->bool)->(num#num->bool)#(num#num->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((SKOLEM :form->form) (p :form)))))))))
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          ((((/\) :bool->bool->bool)
            (((canonical :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
              ((language :(form->bool)->(num#num->bool)#(num#num->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (s :form->bool)))
                    ((SKOLEM :form->form) (p :form)))))))))
             (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
           ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
             (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (s :form->bool))) ((SKOLEM :form->form) (p :form))))))))))))))
     (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
      (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
       ((((/\) :bool->bool->bool)
         (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language :(form->bool)->(num#num->bool)#(num#num->bool))
            (s :form->bool)))
          (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :(term->bool)->(term->bool)->bool)
             ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
            (EMPTY :term->bool))))
         ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (s :form->bool))))))) [59] by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),2,41,46,58;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((==>) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool) (p :form))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (s :form->bool)))
                    ((SKOLEM :form->form) (p :form)))))))))
             ((qfree :form->bool) (p :form))))))
         (((!) :((form->bool)->bool)->bool)
          (\(t :form->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((FINITE :(form->bool)->bool) (t :form->bool)))
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                (t :form->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (s :form->bool)))
                    ((SKOLEM :form->form) (p :form))))))))))
            (((?) :((A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)->bool)
             (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
              ((((/\) :bool->bool->bool)
                (((interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                  ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (s :form->bool)))
                        ((SKOLEM :form->form) (p :form)))))))))
                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :(A->bool)->(A->bool)->bool)
                    ((Dom :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))))
                   (EMPTY :A->bool))))
                ((((satisfies) :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(form->bool)->bool)
                  (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (t :form->bool)))))))))))
       (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
        (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
         ((((/\) :bool->bool->bool)
           (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language :(form->bool)->(num#num->bool)#(num#num->bool))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (s :form->bool)))
                   ((SKOLEM :form->form) (p :form)))))))))
            (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          ((((/\) :bool->bool->bool)
            (((canonical :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
              ((language :(form->bool)->(num#num->bool)#(num#num->bool))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (s :form->bool)))
                    ((SKOLEM :form->form) (p :form)))))))))
             (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
           ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
             (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (s :form->bool))) ((SKOLEM :form->form) (p :form))))))))))))))
     (((?) :((term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)->bool)
      (\(C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
       ((((/\) :bool->bool->bool)
         (((interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language :(form->bool)->(num#num->bool)#(num#num->bool))
            (s :form->bool)))
          (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :(term->bool)->(term->bool)->bool)
             ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
            (EMPTY :term->bool))))
         ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
           (C :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (s :form->bool))))))) [60]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,41,59;
    ?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (s:form->bool))
        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
        ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          {}) /\
        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        (s:form->bool) [61] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (INST
     [((parse_term "{SKOLEM p | p IN s}"), (parse_term "s:form->bool"));
     ((parse_term "{SKOLEM p | p IN s}"), (parse_term "ss:form->bool"))]
     COMPACT_CANON_QFREE)),2,41,60;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),2,41,61;
qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!u. FINITE u /\\ u SUBSET {SKOLEM p | p IN s}\n        ==> ?M. interpretation(language {SKOLEM p | p IN s}) M /\\\n                ~(Dom(M):A->bool = EMPTY) /\\\n                M satisfies u")
  ASSUME_TAC),2,39,40;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Split away the compactness argument.                                      *)
(* ------------------------------------------------------------------------- *)

let CANON = Miz3_inline.prove
 (`!M:(A->bool)#(num->A list->A)#(num->A list->bool) s.
        interpretation (language s) M /\
        ~(Dom(M) = EMPTY) /\
        (!p. p IN s ==> qfree p) /\ M satisfies s
        ==> ?C. interpretation (language s) C /\
                ~(Dom C :term->bool = EMPTY) /\
                C satisfies s`,
  ("@binding:Logic/canon.ml:440:4:CANON:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
    (s:form->bool).
    (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool))
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
      {}) /\
    (!(p:form).
         (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
    (s:form->bool)
    ==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
             (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               {}) /\
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
             (s:form->bool)) [1]
proof
  !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
      (s:form->bool).
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
      (s:form->bool)
      ==> (!(p:form).
               (p:form) IN (s:form->bool)
               ==> (qfree:form->bool) (p:form))
      ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {})
      ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
               ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 {}) /\
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
               (s:form->bool)) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    let s be form->bool;
    assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (s:form->bool) [3];
    assume !(p:form).
               (p:form) IN (s:form->bool)
               ==> (qfree:form->bool) (p:form) [4];
    assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) [5];
    assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [6];
    !(t:form->bool).
        (FINITE:(form->bool)->bool) (t:form->bool) /\
        (t:form->bool) SUBSET (s:form->bool)
        ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s:form->bool))
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {}) /\
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                 (t:form->bool)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [satisfies; SUBSET]),6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_LS),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conventional form of the LS theorem.                                      *)
(* ------------------------------------------------------------------------- *)

let term_of_num = new_definition
  `term_of_num n = (@t. num_of_term t = n)`;;

let TERM_OF_NUM = Miz3_inline.prove
 (`term_of_num(num_of_term t) = t`,
  ("@binding:Logic/canon.ml:458:4:TERM_OF_NUM:0", {miz|parameter t be term;
(term_of_num:num->term) ((num_of_term:term->num) (t:term)) = (t:term) [1] by REWRITE_TAC [term_of_num; NUM_OF_TERM_INJ];
|miz}));;

let LOWMOD = new_definition
  `LOWMOD M = {num_of_term t | t IN Dom(M)},
              (\g zs. num_of_term (Fun(M) g (MAP term_of_num zs))),
              (\p zs. Pred(M) p (MAP term_of_num zs))`;;

let LOWMOD_DOM_EMPTY = Miz3_inline.prove
 (`(Dom(LOWMOD M) = EMPTY) <=> (Dom(M) = EMPTY)`,
  ("@binding:Logic/canon.ml:467:4:LOWMOD_DOM_EMPTY:0", {miz|parameter M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
((Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
 ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) =
 {}) =
(Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
{} [1]
proof
  (!(x:num).
       ~(?(t:term).
             (t:term) IN
             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             (x:num) = (num_of_term:term->num) (t:term))) =
  (!(x:term).
       ~((x:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Dom_DEF; LOWMOD; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),2;
|miz}));;

let LOWMOD_TERMVAL = Miz3_inline.prove
 (`!v. valuation (LOWMOD M) v
       ==> !t. termval (LOWMOD M) v t =
               num_of_term (termval M (term_of_num o v) t)`,
  ("@binding:Logic/canon.ml:472:4:LOWMOD_TERMVAL:0", {miz|parameter M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
!(v:num->num).
    (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
    ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
    (v:num->num)
    ==> (!(t:term).
             (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num)
             (t:term) =
             (num_of_term:term->num)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((term_of_num:num->term) o (v:num->num))
             (t:term))) [1]
proof
  let v be num->num;
  (!(x:num).
       ?(t:term).
           (t:term) IN
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
           (v:num->num) (x:num) = (num_of_term:term->num) (t:term))
  ==> (!(t:term).
           (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num)
           (t:term) =
           (num_of_term:term->num)
           ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((term_of_num:num->term) o (v:num->num))
           (t:term))) [2]
  proof
    assume !(x:num).
               ?(t:term).
                   (t:term) IN
                   (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                   (v:num->num) (x:num) =
                   (num_of_term:term->num) (t:term) [3];
    !(v':num).
        (v:num->num) (v':num) =
        (num_of_term:term->num)
        ((term_of_num:num->term) ((v:num->num) (v':num))) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [TERM_OF_NUM]),3;
    !(s:num) (l:(term)list).
        (ALL:(term->bool)->(term)list->bool)
        (\(t:term).
             (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num)
             (t:term) =
             (num_of_term:term->num)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((term_of_num:num->term) o (v:num->num))
             (t:term)))
        (l:(term)list)
        ==> (num_of_term:term->num)
            ((Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (s:num)
            ((MAP:(num->term)->(num)list->(term)list)
             (term_of_num:num->term)
            ((MAP:(term->num)->(term)list->(num)list)
             ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
              ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num))
            (l:(term)list)))) =
            (num_of_term:term->num)
            ((Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (s:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((term_of_num:num->term) o (v:num->num)))
            (l:(term)list))) [5]
    proof
      let s be num;
      let l be (term)list;
      assume (ALL:(term->bool)->(term)list->bool)
             (\(t:term).
                  (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
                  ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                  (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                  (v:num->num)
                  (t:term) =
                  (num_of_term:term->num)
                  ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((term_of_num:num->term) o (v:num->num))
                  (t:term)))
             (l:(term)list) [6];
      !(x:term).
          (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
          ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (v:num->num)
          (x:term) =
          (num_of_term:term->num)
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((term_of_num:num->term) o (v:num->num))
          (x:term))
          ==> (MEM:term->(term)list->bool) (x:term) (l:(term)list)
          ==> ((term_of_num:num->term) o
               (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num))
              (x:term) =
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((term_of_num:num->term) o (v:num->num))
              (x:term) [7]
      proof
        let x be term;
        assume (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num)
               (x:term) =
               (num_of_term:term->num)
               ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((term_of_num:num->term) o (v:num->num))
               (x:term)) [8];
        assume (MEM:term->(term)list->bool) (x:term) (l:(term)list) [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [o_THM; TERM_OF_NUM]),3,6,9,8;
      !(x:term).
          (MEM:term->(term)list->bool) (x:term) (l:(term)list) /\
          (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
          ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (v:num->num)
          (x:term) =
          (num_of_term:term->num)
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((term_of_num:num->term) o (v:num->num))
          (x:term))
          ==> ((term_of_num:num->term) o
               (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num))
              (x:term) =
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((term_of_num:num->term) o (v:num->num))
              (x:term) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),3,6,7;
      (!(x:term).
           (MEM:term->(term)list->bool) (x:term) (l:(term)list) /\
           (\(t:term).
                (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                (t:term) =
                (num_of_term:term->num)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((term_of_num:num->term) o (v:num->num))
                (t:term)))
           (x:term)
           ==> (\(x:term).
                    ((term_of_num:num->term) o
                     (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
                     ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                     (v:num->num))
                    (x:term) =
                    (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((term_of_num:num->term) o (v:num->num))
                    (x:term))
               (x:term)) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term).
           (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num)
           (t:term) =
           (num_of_term:term->num)
           ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((term_of_num:num->term) o (v:num->num))
           (t:term)))
      (l:(term)list) [11]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [])),3,6,10;
      ?(P:term->bool).
          (!(x:term).
               (MEM:term->(term)list->bool) (x:term) (l:(term)list) /\
               (P:term->bool) (x:term)
               ==> (\(x:term).
                        ((term_of_num:num->term) o
                         (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
                         ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                         (v:num->num))
                        (x:term) =
                        (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((term_of_num:num->term) o (v:num->num))
                        (x:term))
                   (x:term)) /\
          (ALL:(term->bool)->(term)list->bool) (P:term->bool)
          (l:(term)list) [12]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) ((o) EXISTS_TAC lhand) concl))),3,6,11;
      (ALL:(term->bool)->(term)list->bool)
      (\(x:term).
           ((term_of_num:num->term) o
            (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num))
           (x:term) =
           (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((term_of_num:num->term) o (v:num->num))
           (x:term))
      (l:(term)list) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ALL_IMP),3,6,12;
      (MAP:(term->term)->(term)list->(term)list)
      ((term_of_num:num->term) o
       (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
       ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
       (v:num->num))
      (l:(term)list) =
      (MAP:(term->term)->(term)list->(term)list)
      ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((term_of_num:num->term) o (v:num->num)))
      (l:(term)list) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MAP_EQ),3,6,13;
      (MAP:(num->term)->(num)list->(term)list) (term_of_num:num->term)
      ((MAP:(term->num)->(term)list->(num)list)
       ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
        ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
       (v:num->num))
      (l:(term)list)) =
      (MAP:(term->term)->(term)list->(term)list)
      ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((term_of_num:num->term) o (v:num->num)))
      (l:(term)list) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),3,6,14;
      (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      (s:num)
      ((MAP:(num->term)->(num)list->(term)list) (term_of_num:num->term)
      ((MAP:(term->num)->(term)list->(num)list)
       ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
        ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
       (v:num->num))
      (l:(term)list))) =
      (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      (s:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       ((term_of_num:num->term) o (v:num->num)))
      (l:(term)list)) [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,6,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,6,16;
    (((!) :(num->bool)->bool)
    (\(s :num).
    (((!) :((term)list->bool)->bool)
    (\(l :(term)list).
    ((((==>) :bool->bool->bool)
    (((ALL :(term->bool)->(term)list->bool)
    (\(t :term).
    ((((=) :num->num->bool)
     ((((termval :(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
        ((((,) :(num->bool)->(num->(num)list->num)#(num->(num)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((IN) :term->(term->bool)->bool) (t :term))
                 ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
               ((num_of_term :term->num) (t :term))))))))
         ((((,) :(num->(num)list->num)->(num->(num)list->bool)->(num->(num)list->num)#(num->(num)list->bool))
           (\(g :num).
            (\(zs :(num)list).
             ((num_of_term :term->num)
              ((((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (g :num))
               (((MAP :(num->term)->(num)list->(term)list)
                 (term_of_num :num->term)) (zs :(num)list)))))))
          (\(p :num).
           (\(zs :(num)list).
            ((((Pred :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
              (p :num))
             (((MAP :(num->term)->(num)list->(term)list)
               (term_of_num :num->term)) (zs :(num)list))))))))
       (v :num->num)) (t :term)))
    ((num_of_term :term->num)
     ((((termval :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
        (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
       ((((o) :(num->term)->(num->num)->num->term)
         (term_of_num :num->term)) (v :num->num))) (t :term))))))
    (l :(term)list)))
    ((((=) :num->num->bool)
    ((num_of_term :term->num)
    ((((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
     (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
    (s :num))
    (((MAP :(num->term)->(num)list->(term)list)
     (term_of_num :num->term))
    (((MAP :(term->num)->(term)list->(num)list)
      (((termval :(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
        ((((,) :(num->bool)->(num->(num)list->num)#(num->(num)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((IN) :term->(term->bool)->bool) (t :term))
                 ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
               ((num_of_term :term->num) (t :term))))))))
         ((((,) :(num->(num)list->num)->(num->(num)list->bool)->(num->(num)list->num)#(num->(num)list->bool))
           (\(g :num).
            (\(zs :(num)list).
             ((num_of_term :term->num)
              ((((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (g :num))
               (((MAP :(num->term)->(num)list->(term)list)
                 (term_of_num :num->term)) (zs :(num)list)))))))
          (\(p :num).
           (\(zs :(num)list).
            ((((Pred :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
              (p :num))
             (((MAP :(num->term)->(num)list->(term)list)
               (term_of_num :num->term)) (zs :(num)list))))))))
       (v :num->num))) (l :(term)list))))))
    ((num_of_term :term->num)
    ((((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
    (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
    (s :num))
    (((MAP :(term->term)->(term)list->(term)list)
    (((termval :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
      (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
     ((((o) :(num->term)->(num->num)->num->term)
       (term_of_num :num->term)) (v :num->num)))) (l :(term)list)))))))))) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM LOWMOD]),3,5;
    !(s:num) (l:(term)list).
        (ALL:(term->bool)->(term)list->bool)
        (\(t:term).
             (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num)
             (t:term) =
             (num_of_term:term->num)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((term_of_num:num->term) o (v:num->num))
             (t:term)))
        (l:(term)list)
        ==> (Fun:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(num)list->num)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (s:num)
            ((MAP:(term->num)->(term)list->(num)list)
             ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
              ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num))
            (l:(term)list)) =
            (num_of_term:term->num)
            ((Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (s:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((term_of_num:num->term) o (v:num->num)))
            (l:(term)list))) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LOWMOD; Fun_DEF]),3,17;
    (!(v':num).
         (v:num->num) (v':num) =
         (num_of_term:term->num)
         ((term_of_num:num->term) ((v:num->num) (v':num)))) /\
    (!(s:num) (l:(term)list).
         (ALL:(term->bool)->(term)list->bool)
         (\(t:term).
              (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
              ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
              (v:num->num)
              (t:term) =
              (num_of_term:term->num)
              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((term_of_num:num->term) o (v:num->num))
              (t:term)))
         (l:(term)list)
         ==> (Fun:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(num)list->num)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (s:num)
             ((MAP:(term->num)->(term)list->(num)list)
              ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
              (v:num->num))
             (l:(term)list)) =
             (num_of_term:term->num)
             ((Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (s:num)
             ((MAP:(term->term)->(term)list->(term)list)
              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((term_of_num:num->term) o (v:num->num)))
             (l:(term)list)))) [19]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,4,18;
    (!(v':num).
         (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
         ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
         (v:num->num)
         ((V:num->term) (v':num)) =
         (num_of_term:term->num)
         ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((term_of_num:num->term) o (v:num->num))
         ((V:num->term) (v':num)))) /\
    (!(s:num) (l:(term)list).
         (ALL:(term->bool)->(term)list->bool)
         (\(t:term).
              (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
              ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
              (v:num->num)
              (t:term) =
              (num_of_term:term->num)
              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((term_of_num:num->term) o (v:num->num))
              (t:term)))
         (l:(term)list)
         ==> (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num)
             ((Fn:num->(term)list->term) (s:num) (l:(term)list)) =
             (num_of_term:term->num)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((term_of_num:num->term) o (v:num->num))
             ((Fn:num->(term)list->term) (s:num) (l:(term)list)))) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [termval; o_THM]),3,19;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),3,20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ASSUME_TAC (REWRITE_RULE [valuation; LOWMOD; Dom_DEF; IN_ELIM_THM]))),2;
|miz}));;

let LOWMOD_HOLDS = Miz3_inline.prove
 (`!p v. valuation (LOWMOD M) v
         ==> (holds (LOWMOD M) v p <=> holds M (term_of_num o v) p)`,
  ("@binding:Logic/canon.ml:488:4:LOWMOD_HOLDS:0", {miz|parameter M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
!(p:form) (v:num->num).
    (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
    ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
    (v:num->num)
    ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
        ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
        (v:num->num)
        (p:form) =
        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((term_of_num:num->term) o (v:num->num))
        (p:form) [1]
proof
  !(a0:num) (v:num->num) (a1:(term)list).
      (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
      ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
      (v:num->num)
      ==> (Pred:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(num)list->bool)
          ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (a0:num)
          ((MAP:(term->num)->(term)list->(num)list)
           ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num))
          (a1:(term)list)) =
          (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          (a0:num)
          ((MAP:(term->term)->(term)list->(term)list)
           ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((term_of_num:num->term) o (v:num->num)))
          (a1:(term)list)) [2]
  proof
    let a0 be num;
    let v be num->num;
    let a1 be (term)list;
    assume (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num) [3];
    !(x:term).
        (term_of_num:num->term)
        ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
         ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
         (v:num->num)
        (x:term)) =
        (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((term_of_num:num->term) o (v:num->num))
        (x:term) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LOWMOD_TERMVAL; TERM_OF_NUM]),3;
    (term_of_num:num->term) o
    (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
    ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
    (v:num->num) =
    (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ((term_of_num:num->term) o (v:num->num)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),3,4;
    (MAP:(term->term)->(term)list->(term)list)
    ((term_of_num:num->term) o
     (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
     ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
     (v:num->num)) =
    (MAP:(term->term)->(term)list->(term)list)
    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ((term_of_num:num->term) o (v:num->num))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,5;
    (MAP:(term->term)->(term)list->(term)list)
    ((term_of_num:num->term) o
     (termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
     ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
     (v:num->num))
    (a1:(term)list) =
    (MAP:(term->term)->(term)list->(term)list)
    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ((term_of_num:num->term) o (v:num->num)))
    (a1:(term)list) [7] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),3,6;
    (MAP:(num->term)->(num)list->(term)list) (term_of_num:num->term)
    ((MAP:(term->num)->(term)list->(num)list)
     ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
      ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
     (v:num->num))
    (a1:(term)list)) =
    (MAP:(term->term)->(term)list->(term)list)
    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ((term_of_num:num->term) o (v:num->num)))
    (a1:(term)list) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM MAP_o]),3,7;
    (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    (a0:num)
    ((MAP:(num->term)->(num)list->(term)list) (term_of_num:num->term)
    ((MAP:(term->num)->(term)list->(num)list)
     ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
      ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
     (v:num->num))
    (a1:(term)list))) =
    (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     ((term_of_num:num->term) o (v:num->num)))
    (a1:(term)list)) [9] by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,8;
    (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    (a0:num)
    ((MAP:(num->term)->(num)list->(term)list) (term_of_num:num->term)
    ((MAP:(term->num)->(term)list->(num)list)
     ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
      ({(num_of_term:term->num) (t:term) | (t:term) IN
                                           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))},
       (\(g:num) (zs:(num)list).
            (num_of_term:term->num)
            ((Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (g:num)
            ((MAP:(num->term)->(num)list->(term)list)
             (term_of_num:num->term)
            (zs:(num)list)))),
       (\(p:num) (zs:(num)list).
            (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(num->term)->(num)list->(term)list)
             (term_of_num:num->term)
            (zs:(num)list))))
     (v:num->num))
    (a1:(term)list))) =
    (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     ((term_of_num:num->term) o (v:num->num)))
    (a1:(term)list)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM LOWMOD]),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LOWMOD; Pred_DEF]),3,10;
  !(a0:num) (a1:(term)list) (v:num->num).
      (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
      ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
      (v:num->num)
      ==> (Pred:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(num)list->bool)
          ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (a0:num)
          ((MAP:(term->num)->(term)list->(num)list)
           ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num))
          (a1:(term)list)) =
          (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          (a0:num)
          ((MAP:(term->term)->(term)list->(term)list)
           ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((term_of_num:num->term) o (v:num->num)))
          (a1:(term)list)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(a0:form) (a1:form).
      (!(v:num->num).
           (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num)
           ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num)
               (a0:form) =
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((term_of_num:num->term) o (v:num->num))
               (a0:form)) /\
      (!(v:num->num).
           (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num)
           ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num)
               (a1:form) =
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((term_of_num:num->term) o (v:num->num))
               (a1:form))
      ==> (!(v:num->num).
               (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num)
               ==> ((holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                    ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                    (v:num->num)
                    (a0:form)
                    ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                        ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                        (v:num->num)
                        (a1:form)) =
                   ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((term_of_num:num->term) o (v:num->num))
                    (a0:form)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((term_of_num:num->term) o (v:num->num))
                        (a1:form))) [12] from MESON_TAC [];
  !(a0:num) (v:num->num) (a1:form).
      (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
      ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
      (v:num->num)
      ==> (!(v:num->num).
               (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num)
               ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                   ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                   (v:num->num)
                   (a1:form) =
                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((term_of_num:num->term) o (v:num->num))
                   (a1:form))
      ==> (!(a:num).
               (a:num) IN
               (Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                   ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                   ((valmod:num#num->(num->num)->num->num)
                    ((a0:num),(a:num))
                   (v:num->num))
                   (a1:form)) =
          (!(a:term).
               (a:term) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((valmod:num#term->(num->term)->num->term)
                    ((a0:num),(a:term))
                   ((term_of_num:num->term) o (v:num->num)))
                   (a1:form)) [13]
  proof
    let a0 be num;
    let v be num->num;
    let a1 be form;
    assume (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num) [14];
    assume !(v:num->num).
               (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num)
               ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                   ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                   (v:num->num)
                   (a1:form) =
                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((term_of_num:num->term) o (v:num->num))
                   (a1:form) [15];
    !(a:num).
        (a:num) IN
        {(num_of_term:term->num) (t:term) | (t:term) IN
                                            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))}
        ==> (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            ((valmod:num#num->(num->num)->num->num) ((a0:num),(a:num))
            (v:num->num)) [16]
    proof
      let a be num;
      (!(x:num).
           ?(t:term).
               (t:term) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
               (v:num->num) (x:num) = (num_of_term:term->num) (t:term))
      ==> (!(v:num->num).
               (!(x:num).
                    ?(t:term).
                        (t:term) IN
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                        (v:num->num) (x:num) =
                        (num_of_term:term->num) (t:term))
               ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                   ({(num_of_term:term->num) (t:term) | (t:term) IN
                                                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))},
                    (\(g:num) (zs:(num)list).
                         (num_of_term:term->num)
                         ((Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (g:num)
                         ((MAP:(num->term)->(num)list->(term)list)
                          (term_of_num:num->term)
                         (zs:(num)list)))),
                    (\(p:num) (zs:(num)list).
                         (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (p:num)
                         ((MAP:(num->term)->(num)list->(term)list)
                          (term_of_num:num->term)
                         (zs:(num)list))))
                   (v:num->num)
                   (a1:form) =
                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((term_of_num:num->term) o (v:num->num))
                   (a1:form))
      ==> (?(t:term).
               (t:term) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
               (a:num) = (num_of_term:term->num) (t:term))
      ==> (!(x:num).
               ((x:num) = (a0:num)
                ==> (?(t:term).
                         (t:term) IN
                         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                         (a:num) = (num_of_term:term->num) (t:term))) /\
               (~((x:num) = (a0:num))
                ==> (?(t:term).
                         (t:term) IN
                         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                         (v:num->num) (x:num) =
                         (num_of_term:term->num) (t:term)))) [17]
      proof
        assume !(x:num).
                   ?(t:term).
                       (t:term) IN
                       (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                       (v:num->num) (x:num) =
                       (num_of_term:term->num) (t:term) [18];
        assume !(v:num->num).
                   (!(x:num).
                        ?(t:term).
                            (t:term) IN
                            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                            (v:num->num) (x:num) =
                            (num_of_term:term->num) (t:term))
                   ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                       ({(num_of_term:term->num) (t:term) | (t:term) IN
                                                            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))},
                        (\(g:num) (zs:(num)list).
                             (num_of_term:term->num)
                             ((Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (g:num)
                             ((MAP:(num->term)->(num)list->(term)list)
                              (term_of_num:num->term)
                             (zs:(num)list)))),
                        (\(p:num) (zs:(num)list).
                             (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (p:num)
                             ((MAP:(num->term)->(num)list->(term)list)
                              (term_of_num:num->term)
                             (zs:(num)list))))
                       (v:num->num)
                       (a1:form) =
                       (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((term_of_num:num->term) o (v:num->num))
                       (a1:form) [19];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),19,18;
      (?(t:term).
           (t:term) IN
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
           (a:num) = (num_of_term:term->num) (t:term))
      ==> (!(x:num).
               ((x:num) = (a0:num)
                ==> (?(t:term).
                         (t:term) IN
                         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                         (a:num) = (num_of_term:term->num) (t:term))) /\
               (~((x:num) = (a0:num))
                ==> (?(t:term).
                         (t:term) IN
                         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                         (v:num->num) (x:num) =
                         (num_of_term:term->num) (t:term)))) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation; LOWMOD; Dom_DEF; IN_ELIM_THM])),15,14,17;
      ((((==>) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (a :num))
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((IN) :term->(term->bool)->bool) (t :term))
                ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
              ((num_of_term :term->num) (t :term)))))))))
       (((!) :(num->bool)->bool)
        (\(x :num).
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             ((((=) :num->num->bool) (x :num)) (a0 :num)))
            ((((IN) :num->(num->bool)->bool) (a :num))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   ((((IN) :term->(term->bool)->bool) (t :term))
                    ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                     (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
                  ((num_of_term :term->num) (t :term))))))))))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (x :num)) (a0 :num))))
           ((((IN) :num->(num->bool)->bool) ((v :num->num) (x :num)))
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((IN) :term->(term->bool)->bool) (t :term))
                   ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
                 ((num_of_term :term->num) (t :term))))))))))))) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),15,14,20;
      ((((==>) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (a :num))
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((IN) :term->(term->bool)->bool) (t :term))
                ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
              ((num_of_term :term->num) (t :term)))))))))
       (((!) :(num->bool)->bool)
        (\(x :num).
         ((((IN) :num->(num->bool)->bool)
           ((((COND :bool->num->num->num)
              ((((=) :num->num->bool) (x :num)) (a0 :num))) (a :num))
            ((v :num->num) (x :num))))
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((IN) :term->(term->bool)->bool) (t :term))
                 ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
               ((num_of_term :term->num) (t :term))))))))))) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV)),15,14,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [valuation; valmod; LOWMOD; Dom_DEF]),15,14,22;
    !(P:num->bool).
        (!(a:num).
             (?(t:term).
                  (t:term) IN
                  (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                  (a:num) = (num_of_term:term->num) (t:term))
             ==> (P:num->bool) (a:num)) =
        (!(a:term).
             (a:term) IN
             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ==> (P:num->bool) ((num_of_term:term->num) (a:term))) [23]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),15,14;
    !(P:num->bool).
        (!(a:num).
             (a:num) IN
             {(num_of_term:term->num) (t:term) | (t:term) IN
                                                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))}
             ==> (P:num->bool) (a:num)) =
        (!(a:term).
             (a:term) IN
             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ==> (P:num->bool) ((num_of_term:term->num) (a:term))) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),15,14,23;
    !(a:term).
        ((a:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((term_of_num:num->term) o
              (valmod:num#num->(num->num)->num->num)
              ((a0:num),(num_of_term:term->num) (a:term))
              (v:num->num))
             (a1:form)) =
        ((a:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((valmod:num#term->(num->term)->num->term)
              ((a0:num),(a:term))
             ((term_of_num:num->term) o (v:num->num)))
             (a1:form)) [25]
    proof
      let a be term;
      (a:term) IN
      (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((term_of_num:num->term) o
           (valmod:num#num->(num->num)->num->num)
           ((a0:num),(num_of_term:term->num) (a:term))
           (v:num->num))
          (a1:form) =
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((valmod:num#term->(num->term)->num->term)
           ((a0:num),(a:term))
          ((term_of_num:num->term) o (v:num->num)))
          (a1:form) [26]
      proof
        assume (a:term) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [27];
        !(x:num).
            (term_of_num:num->term)
            (if (x:num) = (a0:num)
             then (num_of_term:term->num) (a:term)
             else (v:num->num) (x:num)) =
            (if (x:num) = (a0:num)
             then (a:term)
             else (term_of_num:num->term) ((v:num->num) (x:num))) [28]
        proof
          let x be num;
          (x:num) = (a0:num)
          ==> (term_of_num:num->term)
              ((num_of_term:term->num) (a:term)) =
              (if (T:bool)
               then (a:term)
               else (term_of_num:num->term) ((v:num->num) (x:num))) [29]
          proof
            assume (x:num) = (a0:num) [30];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [TERM_OF_NUM]),15,14,27,30;
          ~((x:num) = (a0:num))
          ==> (term_of_num:num->term) ((v:num->num) (x:num)) =
              (if (F:bool)
               then (a:term)
               else (term_of_num:num->term) ((v:num->num) (x:num))) [31]
          proof
            assume ~((x:num) = (a0:num)) [32];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [TERM_OF_NUM]),15,14,27,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),15,14,27,29,31;
        (term_of_num:num->term) o
        (valmod:num#num->(num->num)->num->num)
        ((a0:num),(num_of_term:term->num) (a:term))
        (v:num->num) =
        (valmod:num#term->(num->term)->num->term) ((a0:num),(a:term))
        ((term_of_num:num->term) o (v:num->num)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod; FUN_EQ_THM; o_THM]),15,14,27,28;
        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((term_of_num:num->term) o
         (valmod:num#num->(num->num)->num->num)
         ((a0:num),(num_of_term:term->num) (a:term))
         (v:num->num)) =
        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((valmod:num#term->(num->term)->num->term) ((a0:num),(a:term))
        ((term_of_num:num->term) o (v:num->num))) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),15,14,27,33;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),15,14,27,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),15,14,26;
    (\(a:term).
         (a:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((term_of_num:num->term) o
              (valmod:num#num->(num->num)->num->num)
              ((a0:num),(num_of_term:term->num) (a:term))
              (v:num->num))
             (a1:form)) =
    (\(a:term).
         (a:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((valmod:num#term->(num->term)->num->term)
              ((a0:num),(a:term))
             ((term_of_num:num->term) o (v:num->num)))
             (a1:form)) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),15,14,25;
    (!(a:term).
         (a:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((term_of_num:num->term) o
              (valmod:num#num->(num->num)->num->num)
              ((a0:num),(num_of_term:term->num) (a:term))
              (v:num->num))
             (a1:form)) =
    (!(a:term).
         (a:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((valmod:num#term->(num->term)->num->term)
              ((a0:num),(a:term))
             ((term_of_num:num->term) o (v:num->num)))
             (a1:form)) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),15,14,35;
    (!(a:num).
         (a:num) IN
         {(num_of_term:term->num) (t:term) | (t:term) IN
                                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))}
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((term_of_num:num->term) o
              (valmod:num#num->(num->num)->num->num) ((a0:num),(a:num))
              (v:num->num))
             (a1:form)) =
    (!(a:term).
         (a:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((valmod:num#term->(num->term)->num->term)
              ((a0:num),(a:term))
             ((term_of_num:num->term) o (v:num->num)))
             (a1:form)) [37] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!P. (!a. a IN {num_of_term t | t IN Dom(M)} ==> P(a)) <=>\n                      (!a. a IN Dom(M) ==> P(num_of_term a))")
  (fun th -> REWRITE_TAC [th])),15,14,24,36;
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(a :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (a :num))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((IN) :term->(term->bool)->bool) (t :term))
                  ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                   (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
                ((num_of_term :term->num) (t :term)))))))))
         (((valuation :(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
           ((LOWMOD :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
          (((valmod :num#num->(num->num)->num->num)
            ((((,) :num->num->num#num) (a0 :num)) (a :num)))
           (v :num->num)))))))
     ((((=) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(a :num).
         ((((==>) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (a :num))
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  ((((IN) :term->(term->bool)->bool) (t :term))
                   ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
                 ((num_of_term :term->num) (t :term)))))))))
          ((((holds :(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
             ((LOWMOD :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
              (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
            (((valmod :num#num->(num->num)->num->num)
              ((((,) :num->num->num#num) (a0 :num)) (a :num)))
             (v :num->num))) (a1 :form))))))
      (((!) :(term->bool)->bool)
       (\(a :term).
        ((((==>) :bool->bool->bool)
          ((((IN) :term->(term->bool)->bool) (a :term))
           ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
         ((((holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (((valmod :num#term->(num->term)->num->term)
             ((((,) :num->term->num#term) (a0 :num)) (a :term)))
            ((((o) :(num->term)->(num->num)->num->term)
              (term_of_num :num->term)) (v :num->num)))) (a1 :form))))))) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> ASM_SIMP_TAC [th])),15,14,37;
    (!(a:num).
         (a:num) IN
         {(num_of_term:term->num) (t:term) | (t:term) IN
                                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))}
         ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             ((valmod:num#num->(num->num)->num->num) ((a0:num),(a:num))
             (v:num->num))
             (a1:form)) =
    (!(a:term).
         (a:term) IN
         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((valmod:num#term->(num->term)->num->term)
              ((a0:num),(a:term))
             ((term_of_num:num->term) o (v:num->num)))
             (a1:form)) [39] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a. a IN {num_of_term t | t IN Dom M}\n                      ==> valuation (LOWMOD M) (valmod (a0:num,a) v)")
  MP_TAC),15,14,16,38;
    ((((=) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(a :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (a :num))
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((IN) :term->(term->bool)->bool) (t :term))
                  ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                   (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
                ((num_of_term :term->num) (t :term)))))))))
         ((((holds :(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
            ((((,) :(num->bool)->(num->(num)list->num)#(num->(num)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((IN) :term->(term->bool)->bool) (t :term))
                     ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
                   ((num_of_term :term->num) (t :term))))))))
             ((((,) :(num->(num)list->num)->(num->(num)list->bool)->(num->(num)list->num)#(num->(num)list->bool))
               (\(g :num).
                (\(zs :(num)list).
                 ((num_of_term :term->num)
                  ((((Fun :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                     (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                    (g :num))
                   (((MAP :(num->term)->(num)list->(term)list)
                     (term_of_num :num->term)) (zs :(num)list)))))))
              (\(p :num).
               (\(zs :(num)list).
                ((((Pred :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                  (p :num))
                 (((MAP :(num->term)->(num)list->(term)list)
                   (term_of_num :num->term)) (zs :(num)list))))))))
           (((valmod :num#num->(num->num)->num->num)
             ((((,) :num->num->num#num) (a0 :num)) (a :num)))
            (v :num->num))) (a1 :form))))))
     (((!) :(term->bool)->bool)
      (\(a :term).
       ((((==>) :bool->bool->bool)
         ((((IN) :term->(term->bool)->bool) (a :term))
          ((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))))
        ((((holds :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
          (((valmod :num#term->(num->term)->num->term)
            ((((,) :num->term->num#term) (a0 :num)) (a :term)))
           ((((o) :(num->term)->(num->num)->num->term)
             (term_of_num :num->term)) (v :num->num)))) (a1 :form)))))) [40]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM LOWMOD]),15,14,39;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Dom_DEF; LOWMOD]),15,14,40;
  !(a0:num) (a1:form).
      (!(v:num->num).
           (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num)
           ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num)
               (a1:form) =
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((term_of_num:num->term) o (v:num->num))
               (a1:form))
      ==> (!(v:num->num).
               (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
               (v:num->num)
               ==> (!(a:num).
                        (a:num) IN
                        (Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
                        ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                        ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                            ((valmod:num#num->(num->num)->num->num)
                             ((a0:num),(a:num))
                            (v:num->num))
                            (a1:form)) =
                   (!(a:term).
                        (a:term) IN
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((valmod:num#term->(num->term)->num->term)
                             ((a0:num),(a:term))
                            ((term_of_num:num->term) o (v:num->num)))
                            (a1:form))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),13;
  (!(a0:num) (a1:(term)list) (v:num->num).
       (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
       ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
       (v:num->num)
       ==> (Pred:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(num)list->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (a0:num)
           ((MAP:(term->num)->(term)list->(num)list)
            ((termval:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->term->num)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num))
           (a1:(term)list)) =
           (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (a0:num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((term_of_num:num->term) o (v:num->num)))
           (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(v:num->num).
            (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num)
            ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                (a0:form) =
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((term_of_num:num->term) o (v:num->num))
                (a0:form)) /\
       (!(v:num->num).
            (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num)
            ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                (a1:form) =
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((term_of_num:num->term) o (v:num->num))
                (a1:form))
       ==> (!(v:num->num).
                (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                ==> ((holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                     ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                     (v:num->num)
                     (a0:form)
                     ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                         ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                         (v:num->num)
                         (a1:form)) =
                    ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((term_of_num:num->term) o (v:num->num))
                     (a0:form)
                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((term_of_num:num->term) o (v:num->num))
                         (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(v:num->num).
            (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num)
            ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                (a1:form) =
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((term_of_num:num->term) o (v:num->num))
                (a1:form))
       ==> (!(v:num->num).
                (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                ==> (!(a:num).
                         (a:num) IN
                         (Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
                         ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                         ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                             ((valmod:num#num->(num->num)->num->num)
                              ((a0:num),(a:num))
                             (v:num->num))
                             (a1:form)) =
                    (!(a:term).
                         (a:term) IN
                         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             ((valmod:num#term->(num->term)->num->term)
                              ((a0:num),(a:term))
                             ((term_of_num:num->term) o (v:num->num)))
                             (a1:form)))) [42]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),11,12,41;
  (!(v:num->num).
       (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
       ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
       (v:num->num)
       ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num)
           (False:form) =
           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((term_of_num:num->term) o (v:num->num))
           (False:form)) /\
  (!(a0:num) (a1:(term)list) (v:num->num).
       (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
       ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
       (v:num->num)
       ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v:num->num)
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list)) =
           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((term_of_num:num->term) o (v:num->num))
           ((Atom:num->(term)list->form) (a0:num) (a1:(term)list))) /\
  (!(a0:form) (a1:form).
       (!(v:num->num).
            (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num)
            ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                (a0:form) =
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((term_of_num:num->term) o (v:num->num))
                (a0:form)) /\
       (!(v:num->num).
            (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num)
            ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                (a1:form) =
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((term_of_num:num->term) o (v:num->num))
                (a1:form))
       ==> (!(v:num->num).
                (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                    ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                    (v:num->num)
                    ((a0:form) --> (a1:form)) =
                    (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((term_of_num:num->term) o (v:num->num))
                    ((a0:form) --> (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(v:num->num).
            (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num)
            ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                (a1:form) =
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((term_of_num:num->term) o (v:num->num))
                (a1:form))
       ==> (!(v:num->num).
                (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                (v:num->num)
                ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                    ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                    (v:num->num)
                    ((!! :num->form->form) (a0:num) (a1:form)) =
                    (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((term_of_num:num->term) o (v:num->num))
                    ((!! :num->form->form) (a0:num) (a1:form)))) [43]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),42;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),43;
|miz}));;

let LOWMOD_INTERPRETATION = Miz3_inline.prove
 (`!L M. interpretation L (LOWMOD M) = interpretation L M`,
  ("@binding:Logic/canon.ml:521:4:LOWMOD_INTERPRETATION:0", {miz|!(L:(num#num->bool)#(num#num->bool)) (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
    (interpretation:(num#num->bool)#(num#num->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) =
    (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [1]
proof
  !(P:term->bool) (x:term).
      (?(y:term). (P:term->bool) (y:term) /\ (x:term) = (y:term)) =
      (P:term->bool) (x:term) [2] by MESON_TAC [];
  !(P:term->bool) (x:term).
      ((num_of_term:term->num) (x:term) IN
       {(num_of_term:term->num) (y:term) | (P:term->bool) (y:term)}) =
      ((x:term) IN (P:term->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; IN; NUM_OF_TERM_INJ]),2;
  !(p1:num#num->bool) (p1'':num->(term)list->term) (p1':term->bool).
      (!(f:num) (l:(num)list).
           (f:num),(LENGTH:(num)list->num) (l:(num)list) IN
           (p1:num#num->bool) /\
           (ALL:(num->bool)->(num)list->bool)
           (\(x:num).
                (x:num) IN
                {(num_of_term:term->num) (t:term) | (t:term) IN
                                                    (p1':term->bool)})
           (l:(num)list)
           ==> (p1'':num->(term)list->term) (f:num)
               ((MAP:(num->term)->(num)list->(term)list)
                (term_of_num:num->term)
               (l:(num)list)) IN
               (\(t:term). (t:term) IN (p1':term->bool))) =
      (!(f:num) (l:(term)list).
           (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (p1:num#num->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           (\(x:term). (x:term) IN (p1':term->bool))
           (l:(term)list)
           ==> (p1'':num->(term)list->term) (f:num) (l:(term)list) IN
               (p1':term->bool)) [4]
  proof
    let p1 be num#num->bool;
    let p1'' be num->(term)list->term;
    let p1' be term->bool;
    !(f:num).
        (!(l:(num)list).
             (f:num),(LENGTH:(num)list->num) (l:(num)list) IN
             (p1:num#num->bool) /\
             (ALL:(num->bool)->(num)list->bool)
             (\(x:num).
                  (x:num) IN
                  {(num_of_term:term->num) (t:term) | (t:term) IN
                                                      (p1':term->bool)})
             (l:(num)list)
             ==> (p1'':num->(term)list->term) (f:num)
                 ((MAP:(num->term)->(num)list->(term)list)
                  (term_of_num:num->term)
                 (l:(num)list)) IN
                 (\(t:term). (t:term) IN (p1':term->bool))) =
        (!(l:(term)list).
             (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
             (p1:num#num->bool) /\
             (ALL:(term->bool)->(term)list->bool)
             (\(x:term). (x:term) IN (p1':term->bool))
             (l:(term)list)
             ==> (p1'':num->(term)list->term) (f:num) (l:(term)list) IN
                 (p1':term->bool)) [5]
    proof
      let f be num;
      (!(l:(num)list).
           (f:num),(LENGTH:(num)list->num) (l:(num)list) IN
           (p1:num#num->bool) /\
           (ALL:(num->bool)->(num)list->bool)
           (\(x:num).
                (x:num) IN
                {(num_of_term:term->num) (t:term) | (t:term) IN
                                                    (p1':term->bool)})
           (l:(num)list)
           ==> (p1'':num->(term)list->term) (f:num)
               ((MAP:(num->term)->(num)list->(term)list)
                (term_of_num:num->term)
               (l:(num)list)) IN
               (\(t:term). (t:term) IN (p1':term->bool)))
      ==> (!(l:(term)list).
               (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
               (p1:num#num->bool) /\
               (ALL:(term->bool)->(term)list->bool)
               (\(x:term). (x:term) IN (p1':term->bool))
               (l:(term)list)
               ==> (p1'':num->(term)list->term) (f:num) (l:(term)list) IN
                   (p1':term->bool)) [6]
      proof
        assume !(l:(num)list).
                   (f:num),(LENGTH:(num)list->num) (l:(num)list) IN
                   (p1:num#num->bool) /\
                   (ALL:(num->bool)->(num)list->bool)
                   (\(x:num).
                        (x:num) IN
                        {(num_of_term:term->num) (t:term) | (t:term) IN
                                                            (p1':term->bool)})
                   (l:(num)list)
                   ==> (p1'':num->(term)list->term) (f:num)
                       ((MAP:(num->term)->(num)list->(term)list)
                        (term_of_num:num->term)
                       (l:(num)list)) IN
                       (\(t:term). (t:term) IN (p1':term->bool)) [7];
        (f:num),0 IN (p1:num#num->bool)
        ==> (p1'':num->(term)list->term) (f:num) [] IN (p1':term->bool) [8]
        proof
          assume (f:num),0 IN (p1:num#num->bool) [9];
          (p1'':num->(term)list->term) (f:num) [] IN
          (\(t:term). (t:term) IN (p1':term->bool))
          ==> (p1'':num->(term)list->term) (f:num) [] IN
              (p1':term->bool) [10]
            by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [IN]),9;
          ((f:num),(LENGTH:(num)list->num) [] IN (p1:num#num->bool) /\
           (ALL:(num->bool)->(num)list->bool)
           (\(x:num).
                (x:num) IN
                {(num_of_term:term->num) (t:term) | (t:term) IN
                                                    (p1':term->bool)})
           []
           ==> (p1'':num->(term)list->term) (f:num)
               ((MAP:(num->term)->(num)list->(term)list)
                (term_of_num:num->term)
               []) IN
               (\(t:term). (t:term) IN (p1':term->bool)))
          ==> (p1'':num->(term)list->term) (f:num) [] IN
              (p1':term->bool) [11]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL; MAP; LENGTH]),9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "[] :num list")))),7,9,11;
        (f:num),(LENGTH:(term)list->num) [] IN (p1:num#num->bool) /\
        (ALL:(term->bool)->(term)list->bool)
        (\(x:term). (x:term) IN (p1':term->bool))
        []
        ==> (p1'':num->(term)list->term) (f:num) [] IN (p1':term->bool) [12]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP; LENGTH]),7,8;
        !(h:term) (t:(term)list).
            ((f:num),(LENGTH:(term)list->num) (t:(term)list) IN
             (p1:num#num->bool) /\
             (ALL:(term->bool)->(term)list->bool)
             (\(x:term). (x:term) IN (p1':term->bool))
             (t:(term)list)
             ==> (p1'':num->(term)list->term) (f:num) (t:(term)list) IN
                 (p1':term->bool))
            ==> (f:num),
                (LENGTH:(term)list->num)
                ((CONS:term->(term)list->(term)list) (h:term)
                (t:(term)list)) IN
                (p1:num#num->bool) /\
                (ALL:(term->bool)->(term)list->bool)
                (\(x:term). (x:term) IN (p1':term->bool))
                ((CONS:term->(term)list->(term)list) (h:term)
                (t:(term)list))
            ==> (p1'':num->(term)list->term) (f:num)
                ((CONS:term->(term)list->(term)list) (h:term)
                (t:(term)list)) IN
                (p1':term->bool) [13]
        proof
          let h be term;
          let t be (term)list;
          assume (f:num),(LENGTH:(term)list->num) (t:(term)list) IN
                 (p1:num#num->bool) /\
                 (ALL:(term->bool)->(term)list->bool)
                 (\(x:term). (x:term) IN (p1':term->bool))
                 (t:(term)list)
                 ==> (p1'':num->(term)list->term) (f:num)
                     (t:(term)list) IN
                     (p1':term->bool) [14];
          (ALL:(term->bool)->(term)list->bool)
          (\(x:term). (x:term) IN (p1':term->bool))
          (t:(term)list)
          ==> (h:term) IN (p1':term->bool)
          ==> (f:num),
              (SUC:num->num) ((LENGTH:(term)list->num) (t:(term)list)) IN
              (p1:num#num->bool)
          ==> (p1'':num->(term)list->term) (f:num)
              ((CONS:term->(term)list->(term)list) (h:term)
              (t:(term)list)) IN
              (p1':term->bool) [15]
          proof
            assume (ALL:(term->bool)->(term)list->bool)
                   (\(x:term). (x:term) IN (p1':term->bool))
                   (t:(term)list) [16];
            assume (h:term) IN (p1':term->bool) [17];
            assume (f:num),
                   (SUC:num->num)
                   ((LENGTH:(term)list->num) (t:(term)list)) IN
                   (p1:num#num->bool) [18];
            ?(t:term).
                (t:term) IN (p1':term->bool) /\
                (num_of_term:term->num) (h:term) =
                (num_of_term:term->num) (t:term) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),14,18,17,16;
            !(x:term).
                (MEM:term->(term)list->bool) (x:term) (t:(term)list) /\
                (x:term) IN (p1':term->bool)
                ==> (?(t:term).
                         (t:term) IN (p1':term->bool) /\
                         (x:term) = (t:term)) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),14,18,17,16;
            !(x:term).
                (MEM:term->(term)list->bool) (x:term) (t:(term)list) /\
                (x:term) IN (p1':term->bool)
                ==> ((\(x:num).
                          ?(t:term).
                              (t:term) IN (p1':term->bool) /\
                              (x:num) =
                              (num_of_term:term->num) (t:term)) o
                     (num_of_term:term->num))
                    (x:term) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; NUM_OF_TERM_INJ]),14,18,17,16,20;
            (!(x:term).
                 (MEM:term->(term)list->bool) (x:term) (t:(term)list) /\
                 (\(x:term). (x:term) IN (p1':term->bool)) (x:term)
                 ==> ((\(x:num).
                           ?(t:term).
                               (t:term) IN (p1':term->bool) /\
                               (x:num) =
                               (num_of_term:term->num) (t:term)) o
                      (num_of_term:term->num))
                     (x:term)) /\
            (ALL:(term->bool)->(term)list->bool)
            (\(x:term). (x:term) IN (p1':term->bool))
            (t:(term)list) [22]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),14,18,17,16,21;
            ?(P:term->bool).
                (!(x:term).
                     (MEM:term->(term)list->bool) (x:term)
                     (t:(term)list) /\
                     (P:term->bool) (x:term)
                     ==> ((\(x:num).
                               ?(t:term).
                                   (t:term) IN (p1':term->bool) /\
                                   (x:num) =
                                   (num_of_term:term->num) (t:term)) o
                          (num_of_term:term->num))
                         (x:term)) /\
                (ALL:(term->bool)->(term)list->bool) (P:term->bool)
                (t:(term)list) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) EXISTS_TAC lhand) concl)),14,18,17,16,22;
            (ALL:(term->bool)->(term)list->bool)
            ((\(x:num).
                  ?(t:term).
                      (t:term) IN (p1':term->bool) /\
                      (x:num) = (num_of_term:term->num) (t:term)) o
             (num_of_term:term->num))
            (t:(term)list) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),14,18,17,16,23;
            (?(t:term).
                 (t:term) IN (p1':term->bool) /\
                 (num_of_term:term->num) (h:term) =
                 (num_of_term:term->num) (t:term)) /\
            (ALL:(term->bool)->(term)list->bool)
            ((\(x:num).
                  ?(t:term).
                      (t:term) IN (p1':term->bool) /\
                      (x:num) = (num_of_term:term->num) (t:term)) o
             (num_of_term:term->num))
            (t:(term)list) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),14,18,17,16,19,24;
            (p1'':num->(term)list->term) (f:num)
            ((CONS:term->(term)list->(term)list) (h:term)
            ((MAP:(term->term)->(term)list->(term)list)
             (\(x:term). (x:term))
            (t:(term)list))) IN
            (p1':term->bool)
            ==> (p1'':num->(term)list->term) (f:num)
                ((CONS:term->(term)list->(term)list) (h:term)
                (t:(term)list)) IN
                (p1':term->bool) [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [MAP_EQ_DEGEN; ALL_T]),14,18,17,16;
            (p1'':num->(term)list->term) (f:num)
            ((CONS:term->(term)list->(term)list)
             ((term_of_num:num->term)
             ((num_of_term:term->num) (h:term)))
            ((MAP:(num->term)->(num)list->(term)list)
             (term_of_num:num->term)
            ((MAP:(term->num)->(term)list->(num)list)
             (num_of_term:term->num)
            (t:(term)list)))) IN
            (p1':term->bool)
            ==> (p1'':num->(term)list->term) (f:num)
                ((CONS:term->(term)list->(term)list) (h:term)
                (t:(term)list)) IN
                (p1':term->bool) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TERM_OF_NUM; GSYM MAP_o; o_DEF]),14,18,17,16,26;
            ((?(t:term).
                  (t:term) IN (p1':term->bool) /\
                  (num_of_term:term->num) (h:term) =
                  (num_of_term:term->num) (t:term)) /\
             (ALL:(term->bool)->(term)list->bool)
             ((\(x:num).
                   ?(t:term).
                       (t:term) IN (p1':term->bool) /\
                       (x:num) = (num_of_term:term->num) (t:term)) o
              (num_of_term:term->num))
             (t:(term)list)
             ==> (p1'':num->(term)list->term) (f:num)
                 ((CONS:term->(term)list->(term)list)
                  ((term_of_num:num->term)
                  ((num_of_term:term->num) (h:term)))
                 ((MAP:(num->term)->(num)list->(term)list)
                  (term_of_num:num->term)
                 ((MAP:(term->num)->(term)list->(num)list)
                  (num_of_term:term->num)
                 (t:(term)list)))) IN
                 (p1':term->bool))
            ==> (p1'':num->(term)list->term) (f:num)
                ((CONS:term->(term)list->(term)list) (h:term)
                (t:(term)list)) IN
                (p1':term->bool) [28] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),14,18,17,16,25,27;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool)
                    ((num_of_term :term->num) (h :term)))
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(term->bool)->bool)
                      (\(t :term).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((IN) :term->(term->bool)->bool) (t :term))
                          (p1' :term->bool)))
                        ((num_of_term :term->num) (t :term)))))))))
                 (((ALL :(num->bool)->(num)list->bool)
                   (\(x :num).
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(term->bool)->bool)
                        (\(t :term).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((IN) :term->(term->bool)->bool)
                             (t :term)) (p1' :term->bool)))
                          ((num_of_term :term->num) (t :term))))))))))
                  (((MAP :(term->num)->(term)list->(num)list)
                    (num_of_term :term->num)) (t :(term)list)))))
               ((((IN) :term->(term->bool)->bool)
                 (((p1'' :num->(term)list->term) (f :num))
                  (((CONS :term->(term)list->(term)list)
                    ((term_of_num :num->term)
                     ((num_of_term :term->num) (h :term))))
                   (((MAP :(num->term)->(num)list->(term)list)
                     (term_of_num :num->term))
                    (((MAP :(term->num)->(term)list->(num)list)
                      (num_of_term :term->num)) (t :(term)list))))))
                (\(t :term).
                 ((((IN) :term->(term->bool)->bool) (t :term))
                  (p1' :term->bool))))))
             ((((IN) :term->(term->bool)->bool)
               (((p1'' :num->(term)list->term) (f :num))
                (((CONS :term->(term)list->(term)list) (h :term))
                 (t :(term)list)))) (p1' :term->bool))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP; IN_ELIM_THM]),14,18,17,16,28;
            ((f:num),
             (LENGTH:(num)list->num)
             ((CONS:num->(num)list->(num)list)
              ((num_of_term:term->num) (h:term))
             ((MAP:(term->num)->(term)list->(num)list)
              (num_of_term:term->num)
             (t:(term)list))) IN
             (p1:num#num->bool) /\
             (ALL:(num->bool)->(num)list->bool)
             (\(x:num).
                  (x:num) IN
                  {(num_of_term:term->num) (t:term) | (t:term) IN
                                                      (p1':term->bool)})
             ((CONS:num->(num)list->(num)list)
              ((num_of_term:term->num) (h:term))
             ((MAP:(term->num)->(term)list->(num)list)
              (num_of_term:term->num)
             (t:(term)list)))
             ==> (p1'':num->(term)list->term) (f:num)
                 ((MAP:(num->term)->(num)list->(term)list)
                  (term_of_num:num->term)
                 ((CONS:num->(num)list->(num)list)
                  ((num_of_term:term->num) (h:term))
                 ((MAP:(term->num)->(term)list->(num)list)
                  (num_of_term:term->num)
                 (t:(term)list)))) IN
                 (\(t:term). (t:term) IN (p1':term->bool)))
            ==> (p1'':num->(term)list->term) (f:num)
                ((CONS:term->(term)list->(term)list) (h:term)
                (t:(term)list)) IN
                (p1':term->bool) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL; MAP; LENGTH; LENGTH_MAP]),14,18,17,16,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "CONS (num_of_term h) (MAP num_of_term t)")))),7,14,18,17,16,30;
          (f:num),
          (SUC:num->num) ((LENGTH:(term)list->num) (t:(term)list)) IN
          (p1:num#num->bool) /\
          (h:term) IN (p1':term->bool) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(x:term). (x:term) IN (p1':term->bool))
          (t:(term)list)
          ==> (p1'':num->(term)list->term) (f:num)
              ((CONS:term->(term)list->(term)list) (h:term)
              (t:(term)list)) IN
              (p1':term->bool) [31]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),7,14,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; MAP; LENGTH]),7,14,31;
      qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,12,13;
      (!(l:(term)list).
           (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (p1:num#num->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           (\(x:term). (x:term) IN (p1':term->bool))
           (l:(term)list)
           ==> (p1'':num->(term)list->term) (f:num) (l:(term)list) IN
               (p1':term->bool))
      ==> (!(l:(num)list).
               (f:num),(LENGTH:(num)list->num) (l:(num)list) IN
               (p1:num#num->bool) /\
               (ALL:(num->bool)->(num)list->bool)
               (\(x:num).
                    (x:num) IN
                    {(num_of_term:term->num) (t:term) | (t:term) IN
                                                        (p1':term->bool)})
               (l:(num)list)
               ==> (p1'':num->(term)list->term) (f:num)
                   ((MAP:(num->term)->(num)list->(term)list)
                    (term_of_num:num->term)
                   (l:(num)list)) IN
                   (\(t:term). (t:term) IN (p1':term->bool))) [32]
      proof
        assume !(l:(term)list).
                   (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
                   (p1:num#num->bool) /\
                   (ALL:(term->bool)->(term)list->bool)
                   (\(x:term). (x:term) IN (p1':term->bool))
                   (l:(term)list)
                   ==> (p1'':num->(term)list->term) (f:num)
                       (l:(term)list) IN
                       (p1':term->bool) [33];
        (f:num),0 IN (p1:num#num->bool)
        ==> (p1'':num->(term)list->term) (f:num) [] IN
            (\(t:term). (t:term) IN (p1':term->bool)) [34]
        proof
          assume (f:num),0 IN (p1:num#num->bool) [35];
          (p1'':num->(term)list->term) (f:num) [] IN (p1':term->bool)
          ==> (p1'':num->(term)list->term) (f:num) [] IN
              (\(t:term). (t:term) IN (p1':term->bool)) [36]
            by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [IN]),35;
          ((f:num),(LENGTH:(term)list->num) [] IN (p1:num#num->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           (\(x:term). (x:term) IN (p1':term->bool))
           []
           ==> (p1'':num->(term)list->term) (f:num) [] IN
               (p1':term->bool))
          ==> (p1'':num->(term)list->term) (f:num) [] IN
              (\(t:term). (t:term) IN (p1':term->bool)) [37]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL; MAP; LENGTH]),35,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "[] :term list")))),33,35,37;
        (f:num),(LENGTH:(num)list->num) [] IN (p1:num#num->bool) /\
        (ALL:(num->bool)->(num)list->bool)
        (\(x:num).
             (x:num) IN
             {(num_of_term:term->num) (t:term) | (t:term) IN
                                                 (p1':term->bool)})
        []
        ==> (p1'':num->(term)list->term) (f:num)
            ((MAP:(num->term)->(num)list->(term)list)
             (term_of_num:num->term)
            []) IN
            (\(t:term). (t:term) IN (p1':term->bool)) [38]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP; LENGTH]),33,34;
        (((!) :(num->bool)->bool)
         (\(h :num).
          (((!) :((num)list->bool)->bool)
           (\(t :(num)list).
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool)
                    ((((,) :num->num->num#num) (f :num))
                     ((LENGTH :(num)list->num) (t :(num)list))))
                   (p1 :num#num->bool)))
                 (((ALL :(num->bool)->(num)list->bool)
                   (\(x :num).
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(term->bool)->bool)
                        (\(t :term).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((IN) :term->(term->bool)->bool)
                             (t :term)) (p1' :term->bool)))
                          ((num_of_term :term->num) (t :term))))))))))
                  (t :(num)list))))
               ((((IN) :term->(term->bool)->bool)
                 (((p1'' :num->(term)list->term) (f :num))
                  (((MAP :(num->term)->(num)list->(term)list)
                    (term_of_num :num->term)) (t :(num)list))))
                (\(t :term).
                 ((((IN) :term->(term->bool)->bool) (t :term))
                  (p1' :term->bool))))))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool)
                   ((((,) :num->num->num#num) (f :num))
                    ((LENGTH :(num)list->num)
                     (((CONS :num->(num)list->(num)list) (h :num))
                      (t :(num)list))))) (p1 :num#num->bool)))
                (((ALL :(num->bool)->(num)list->bool)
                  (\(x :num).
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(term->bool)->bool)
                       (\(t :term).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((IN) :term->(term->bool)->bool) (t :term))
                           (p1' :term->bool)))
                         ((num_of_term :term->num) (t :term))))))))))
                 (((CONS :num->(num)list->(num)list) (h :num))
                  (t :(num)list)))))
              ((((IN) :term->(term->bool)->bool)
                (((p1'' :num->(term)list->term) (f :num))
                 (((MAP :(num->term)->(num)list->(term)list)
                   (term_of_num :num->term))
                  (((CONS :num->(num)list->(num)list) (h :num))
                   (t :(num)list)))))
               (\(t :term).
                ((((IN) :term->(term->bool)->bool) (t :term))
                 (p1' :term->bool)))))))))) [39]
        proof
          let h be num;
          let t be (num)list;
          assume (f:num),(LENGTH:(num)list->num) (t:(num)list) IN
                 (p1:num#num->bool) /\
                 (ALL:(num->bool)->(num)list->bool)
                 (\(x:num).
                      (x:num) IN
                      {(num_of_term:term->num) (t:term) | (t:term) IN
                                                          (p1':term->bool)})
                 (t:(num)list)
                 ==> (p1'':num->(term)list->term) (f:num)
                     ((MAP:(num->term)->(num)list->(term)list)
                      (term_of_num:num->term)
                     (t:(num)list)) IN
                     (\(t:term). (t:term) IN (p1':term->bool)) [40];
          ((((==>) :bool->bool->bool)
            (((ALL :(num->bool)->(num)list->bool)
              (\(x :num).
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((IN) :term->(term->bool)->bool) (t :term))
                       (p1' :term->bool)))
                     ((num_of_term :term->num) (t :term))))))))))
             (t :(num)list)))
           ((((==>) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (h :num))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    ((((IN) :term->(term->bool)->bool) (t :term))
                     (p1' :term->bool)))
                   ((num_of_term :term->num) (t :term)))))))))
            ((((==>) :bool->bool->bool)
              ((((IN) :num#num->(num#num->bool)->bool)
                ((((,) :num->num->num#num) (f :num))
                 ((SUC :num->num)
                  ((LENGTH :(num)list->num) (t :(num)list)))))
               (p1 :num#num->bool)))
             ((((IN) :term->(term->bool)->bool)
               (((p1'' :num->(term)list->term) (f :num))
                (((CONS :term->(term)list->(term)list)
                  ((term_of_num :num->term) (h :num)))
                 (((MAP :(num->term)->(num)list->(term)list)
                   (term_of_num :num->term)) (t :(num)list)))))
              (\(t :term).
               ((((IN) :term->(term->bool)->bool) (t :term))
                (p1' :term->bool))))))) [41]
          proof
            assume (ALL:(num->bool)->(num)list->bool)
                   (\(x:num).
                        (x:num) IN
                        {(num_of_term:term->num) (t:term) | (t:term) IN
                                                            (p1':term->bool)})
                   (t:(num)list) [42];
            assume (h:num) IN
                   {(num_of_term:term->num) (t:term) | (t:term) IN
                                                       (p1':term->bool)} [43];
            assume (f:num),
                   (SUC:num->num)
                   ((LENGTH:(num)list->num) (t:(num)list)) IN
                   (p1:num#num->bool) [44];
            (ALL:(num->bool)->(num)list->bool)
            (\(x:num).
                 ?(t:term).
                     (t:term) IN (p1':term->bool) /\
                     (x:num) = (num_of_term:term->num) (t:term))
            (t:(num)list)
            ==> (?(t:term).
                     (t:term) IN (p1':term->bool) /\
                     (h:num) = (num_of_term:term->num) (t:term))
            ==> (f:num),
                (SUC:num->num) ((LENGTH:(num)list->num) (t:(num)list)) IN
                (p1:num#num->bool)
            ==> ((f:num),(LENGTH:(num)list->num) (t:(num)list) IN
                 (p1:num#num->bool) /\
                 (ALL:(num->bool)->(num)list->bool)
                 (\(x:num).
                      ?(t:term).
                          (t:term) IN (p1':term->bool) /\
                          (x:num) = (num_of_term:term->num) (t:term))
                 (t:(num)list)
                 ==> (p1'':num->(term)list->term) (f:num)
                     ((MAP:(num->term)->(num)list->(term)list)
                      (term_of_num:num->term)
                     (t:(num)list)) IN
                     (p1':term->bool))
            ==> (term_of_num:num->term) (h:num) IN (p1':term->bool) [45]
            proof
              assume (ALL:(num->bool)->(num)list->bool)
                     (\(x:num).
                          ?(t:term).
                              (t:term) IN (p1':term->bool) /\
                              (x:num) =
                              (num_of_term:term->num) (t:term))
                     (t:(num)list) [46];
              assume ?(t:term).
                         (t:term) IN (p1':term->bool) /\
                         (h:num) = (num_of_term:term->num) (t:term) [47];
              assume (f:num),
                     (SUC:num->num)
                     ((LENGTH:(num)list->num) (t:(num)list)) IN
                     (p1:num#num->bool) [48];
              assume (f:num),(LENGTH:(num)list->num) (t:(num)list) IN
                     (p1:num#num->bool) /\
                     (ALL:(num->bool)->(num)list->bool)
                     (\(x:num).
                        ?(t:term).
                            (t:term) IN (p1':term->bool) /\
                            (x:num) = (num_of_term:term->num) (t:term))
                     (t:(num)list)
                     ==> (p1'':num->(term)list->term) (f:num)
                       ((MAP:(num->term)->(num)list->(term)list)
                        (term_of_num:num->term)
                       (t:(num)list)) IN
                       (p1':term->bool) [49];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [TERM_OF_NUM]),49,48,47,46;
            (term_of_num:num->term) (h:num) IN (p1':term->bool) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_ELIM_THM])),40,44,43,42,45;
            !(x:num).
                (MEM:num->(num)list->bool) (x:num) (t:(num)list) /\
                (?(t:term).
                     (t:term) IN (p1':term->bool) /\
                     (x:num) = (num_of_term:term->num) (t:term))
                ==> (term_of_num:num->term) (x:num) IN (p1':term->bool) [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [TERM_OF_NUM]),40,44,43,42;
            !(x:num).
                (MEM:num->(num)list->bool) (x:num) (t:(num)list) /\
                (x:num) IN
                {(num_of_term:term->num) (t:term) | (t:term) IN
                                                    (p1':term->bool)}
                ==> ((\(x:term). (x:term) IN (p1':term->bool)) o
                     (term_of_num:num->term))
                    (x:num) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; o_THM]),40,44,43,42,51;
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((MEM :num->(num)list->bool) (x :num))
                     (t :(num)list)))
                   ((\(x :num).
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(term->bool)->bool)
                         (\(t :term).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((IN) :term->(term->bool)->bool)
                              (t :term)) (p1' :term->bool)))
                           ((num_of_term :term->num) (t :term)))))))))
                    (x :num))))
                 (((((o) :(term->bool)->(num->term)->num->bool)
                    (\(x :term).
                     ((((IN) :term->(term->bool)->bool) (x :term))
                      (p1' :term->bool)))) (term_of_num :num->term))
                  (x :num))))))
             (((ALL :(num->bool)->(num)list->bool)
               (\(x :num).
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(term->bool)->bool)
                    (\(t :term).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       ((((IN) :term->(term->bool)->bool) (t :term))
                        (p1' :term->bool)))
                      ((num_of_term :term->num) (t :term))))))))))
              (t :(num)list))) [53]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),40,44,43,42,52;
            ?(P:num->bool).
                (!(x:num).
                     (MEM:num->(num)list->bool) (x:num) (t:(num)list) /\
                     (P:num->bool) (x:num)
                     ==> ((\(x:term). (x:term) IN (p1':term->bool)) o
                          (term_of_num:num->term))
                         (x:num)) /\
                (ALL:(num->bool)->(num)list->bool) (P:num->bool)
                (t:(num)list) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) EXISTS_TAC lhand) concl)),40,44,43,42,53;
            (ALL:(num->bool)->(num)list->bool)
            ((\(x:term). (x:term) IN (p1':term->bool)) o
             (term_of_num:num->term))
            (t:(num)list) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),40,44,43,42,54;
            (ALL:(term->bool)->(term)list->bool)
            (\(x:term). (x:term) IN (p1':term->bool))
            ((MAP:(num->term)->(num)list->(term)list)
             (term_of_num:num->term)
            (t:(num)list)) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),40,44,43,42,55;
            (term_of_num:num->term) (h:num) IN (p1':term->bool) /\
            (ALL:(term->bool)->(term)list->bool)
            (\(x:term). (x:term) IN (p1':term->bool))
            ((MAP:(num->term)->(num)list->(term)list)
             (term_of_num:num->term)
            (t:(num)list)) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),40,44,43,42,50,56;
            (p1'':num->(term)list->term) (f:num)
            ((CONS:term->(term)list->(term)list)
             ((term_of_num:num->term) (h:num))
            ((MAP:(num->term)->(num)list->(term)list)
             (term_of_num:num->term)
            (t:(num)list))) IN
            (p1':term->bool)
            ==> (p1'':num->(term)list->term) (f:num)
                ((CONS:term->(term)list->(term)list)
                 ((term_of_num:num->term) (h:num))
                ((MAP:(num->term)->(num)list->(term)list)
                 (term_of_num:num->term)
                (t:(num)list))) IN
                (\(t:term). (t:term) IN (p1':term->bool)) [58]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [IN]),40,44,43,42;
            ((term_of_num:num->term) (h:num) IN (p1':term->bool) /\
             (ALL:(term->bool)->(term)list->bool)
             (\(x:term). (x:term) IN (p1':term->bool))
             ((MAP:(num->term)->(num)list->(term)list)
              (term_of_num:num->term)
             (t:(num)list))
             ==> (p1'':num->(term)list->term) (f:num)
                 ((CONS:term->(term)list->(term)list)
                  ((term_of_num:num->term) (h:num))
                 ((MAP:(num->term)->(num)list->(term)list)
                  (term_of_num:num->term)
                 (t:(num)list))) IN
                 (p1':term->bool))
            ==> (p1'':num->(term)list->term) (f:num)
                ((CONS:term->(term)list->(term)list)
                 ((term_of_num:num->term) (h:num))
                ((MAP:(num->term)->(num)list->(term)list)
                 (term_of_num:num->term)
                (t:(num)list))) IN
                (\(t:term). (t:term) IN (p1':term->bool)) [59] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),40,44,43,42,57,58;
            ((f:num),
             (LENGTH:(term)list->num)
             ((CONS:term->(term)list->(term)list)
              ((term_of_num:num->term) (h:num))
             ((MAP:(num->term)->(num)list->(term)list)
              (term_of_num:num->term)
             (t:(num)list))) IN
             (p1:num#num->bool) /\
             (ALL:(term->bool)->(term)list->bool)
             (\(x:term). (x:term) IN (p1':term->bool))
             ((CONS:term->(term)list->(term)list)
              ((term_of_num:num->term) (h:num))
             ((MAP:(num->term)->(num)list->(term)list)
              (term_of_num:num->term)
             (t:(num)list)))
             ==> (p1'':num->(term)list->term) (f:num)
                 ((CONS:term->(term)list->(term)list)
                  ((term_of_num:num->term) (h:num))
                 ((MAP:(num->term)->(num)list->(term)list)
                  (term_of_num:num->term)
                 (t:(num)list))) IN
                 (p1':term->bool))
            ==> (p1'':num->(term)list->term) (f:num)
                ((CONS:term->(term)list->(term)list)
                 ((term_of_num:num->term) (h:num))
                ((MAP:(num->term)->(num)list->(term)list)
                 (term_of_num:num->term)
                (t:(num)list))) IN
                (\(t:term). (t:term) IN (p1':term->bool)) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL; MAP; LENGTH; LENGTH_MAP]),40,44,43,42,59;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "CONS (term_of_num h) (MAP term_of_num t)")))),33,40,44,43,42,60;
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :num#num->(num#num->bool)->bool)
                ((((,) :num->num->num#num) (f :num))
                 ((SUC :num->num)
                  ((LENGTH :(num)list->num) (t :(num)list)))))
               (p1 :num#num->bool)))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (h :num))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((IN) :term->(term->bool)->bool) (t :term))
                       (p1' :term->bool)))
                     ((num_of_term :term->num) (t :term)))))))))
              (((ALL :(num->bool)->(num)list->bool)
                (\(x :num).
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(term->bool)->bool)
                     (\(t :term).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((IN) :term->(term->bool)->bool) (t :term))
                         (p1' :term->bool)))
                       ((num_of_term :term->num) (t :term))))))))))
               (t :(num)list)))))
           ((((IN) :term->(term->bool)->bool)
             (((p1'' :num->(term)list->term) (f :num))
              (((CONS :term->(term)list->(term)list)
                ((term_of_num :num->term) (h :num)))
               (((MAP :(num->term)->(num)list->(term)list)
                 (term_of_num :num->term)) (t :(num)list)))))
            (\(t :term).
             ((((IN) :term->(term->bool)->bool) (t :term))
              (p1' :term->bool))))) [61]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),33,40,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; MAP; LENGTH]),33,40,61;
      qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),33,38,39;
    qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),6,32;
    (\(f:num).
         !(l:(num)list).
             (f:num),(LENGTH:(num)list->num) (l:(num)list) IN
             (p1:num#num->bool) /\
             (ALL:(num->bool)->(num)list->bool)
             (\(x:num).
                  (x:num) IN
                  {(num_of_term:term->num) (t:term) | (t:term) IN
                                                      (p1':term->bool)})
             (l:(num)list)
             ==> (p1'':num->(term)list->term) (f:num)
                 ((MAP:(num->term)->(num)list->(term)list)
                  (term_of_num:num->term)
                 (l:(num)list)) IN
                 (\(t:term). (t:term) IN (p1':term->bool))) =
    (\(f:num).
         !(l:(term)list).
             (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
             (p1:num#num->bool) /\
             (ALL:(term->bool)->(term)list->bool)
             (\(x:term). (x:term) IN (p1':term->bool))
             (l:(term)list)
             ==> (p1'':num->(term)list->term) (f:num) (l:(term)list) IN
                 (p1':term->bool)) [62]
      by MIZ3_HOL_BRANCHES [] 1 (ABS_TAC),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),62;
  !(p1:num#num->bool) (p1':term->bool) (p1'':num->(term)list->term).
      (!(f:num) (l:(num)list).
           (f:num),(LENGTH:(num)list->num) (l:(num)list) IN
           (p1:num#num->bool) /\
           (ALL:(num->bool)->(num)list->bool)
           (\(x:num).
                (x:num) IN
                {(num_of_term:term->num) (t:term) | (t:term) IN
                                                    (p1':term->bool)})
           (l:(num)list)
           ==> (p1'':num->(term)list->term) (f:num)
               ((MAP:(num->term)->(num)list->(term)list)
                (term_of_num:num->term)
               (l:(num)list)) IN
               (\(t:term). (t:term) IN (p1':term->bool))) =
      (!(f:num) (l:(term)list).
           (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (p1:num#num->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           (\(x:term). (x:term) IN (p1':term->bool))
           (l:(term)list)
           ==> (p1'':num->(term)list->term) (f:num) (l:(term)list) IN
               (p1':term->bool)) [63]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),4;
  (((!) :((num#num->bool)->bool)->bool)
   (\(p1 :num#num->bool).
    (((!) :((term->bool)->bool)->bool)
     (\(p1' :term->bool).
      (((!) :((num->(term)list->term)->bool)->bool)
       (\(p1'' :num->(term)list->term).
        ((((=) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(f :num).
            (((!) :((num)list->bool)->bool)
             (\(l :(num)list).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool)
                    ((((,) :num->num->num#num) (f :num))
                     ((LENGTH :(num)list->num) (l :(num)list))))
                   (p1 :num#num->bool)))
                 (((ALL :(num->bool)->(num)list->bool)
                   (\(x :num).
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(term->bool)->bool)
                        (\(t :term).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((IN) :term->(term->bool)->bool)
                             (t :term)) (p1' :term->bool)))
                          ((num_of_term :term->num) (t :term))))))))))
                  (l :(num)list))))
               ((((IN) :num->(num->bool)->bool)
                 ((num_of_term :term->num)
                  (((p1'' :num->(term)list->term) (f :num))
                   (((MAP :(num->term)->(num)list->(term)list)
                     (term_of_num :num->term)) (l :(num)list)))))
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      ((((IN) :term->(term->bool)->bool) (t :term))
                       (p1' :term->bool)))
                     ((num_of_term :term->num) (t :term))))))))))))))
         (((!) :(num->bool)->bool)
          (\(f :num).
           (((!) :((term)list->bool)->bool)
            (\(l :(term)list).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool)
                   ((((,) :num->num->num#num) (f :num))
                    ((LENGTH :(term)list->num) (l :(term)list))))
                  (p1 :num#num->bool)))
                (((ALL :(term->bool)->(term)list->bool)
                  (\(x :term).
                   ((((IN) :term->(term->bool)->bool) (x :term))
                    (p1' :term->bool)))) (l :(term)list))))
              ((((IN) :term->(term->bool)->bool)
                (((p1'' :num->(term)list->term) (f :num))
                 (l :(term)list))) (p1' :term->bool)))))))))))))) [64] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term "!P x. num_of_term x IN {num_of_term y | P y} <=> x IN P")
  (fun th -> REWRITE_TAC [th])),3,63;
  !(p1:num#num->bool) (p1':term->bool) (p1'':num->(term)list->term) 
      (p2:num->(term)list->bool).
      (!(f:num) (l:(num)list).
           (f:num),(LENGTH:(num)list->num) (l:(num)list) IN
           (p1:num#num->bool) /\
           (ALL:(num->bool)->(num)list->bool)
           (\(x:num).
                (x:num) IN
                (Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
                ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                ((p1':term->bool),
                 (p1'':num->(term)list->term),
                 (p2:num->(term)list->bool))))
           (l:(num)list)
           ==> (Fun:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->(num)list->num)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               ((p1':term->bool),
                (p1'':num->(term)list->term),
                (p2:num->(term)list->bool)))
               (f:num)
               (l:(num)list) IN
               (Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
               ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
               ((p1':term->bool),
                (p1'':num->(term)list->term),
                (p2:num->(term)list->bool)))) =
      (!(f:num) (l:(term)list).
           (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (p1:num#num->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           (\(x:term).
                (x:term) IN
                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                ((p1':term->bool),
                 (p1'':num->(term)list->term),
                 (p2:num->(term)list->bool)))
           (l:(term)list)
           ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               ((p1':term->bool),
                (p1'':num->(term)list->term),
                (p2:num->(term)list->bool))
               (f:num)
               (l:(term)list) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               ((p1':term->bool),
                (p1'':num->(term)list->term),
                (p2:num->(term)list->bool))) [65]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Fun_DEF; Dom_DEF; LOWMOD]),64;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; interpretation]),65;
|miz}));;

let LS = Miz3_inline.prove
 (`!M:(A->bool)#(num->A list->A)#(num->A list->bool) s.
        interpretation (language s) M /\
        ~(Dom(M) = EMPTY) /\
        (!p. p IN s ==> qfree p) /\ M satisfies s
        ==> ?N. interpretation (language s) N /\
                ~(Dom N :num->bool = EMPTY) /\
                N satisfies s`,
  ("@binding:Logic/canon.ml:562:4:LS:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
    (s:form->bool).
    (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool))
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
      {}) /\
    (!(p:form).
         (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
    (s:form->bool)
    ==> (?(N:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)).
             (interpretation:(num#num->bool)#(num#num->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))
             (N:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)) /\
             ~((Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
               (N:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)) =
               {}) /\
             (N:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)) satisfies
             (s:form->bool)) [1]
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let s be form->bool;
  !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
      (s:form->bool)
      ==> ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
            {})
      ==> (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ==> (?(N:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               (N:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)) /\
               ~((Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
                 (N:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)) =
                 {}) /\
               (N:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)) satisfies
               (s:form->bool)) [2]
  proof
    let C be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
    assume (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool) [3];
    assume ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
             {}) [4];
    assume (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [5];
    !(v:num->num) (p:form).
        (p:form) IN (s:form->bool)
        ==> (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
            ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
            (v:num->num)
        ==> (!(v:num->term) (p:form).
                 (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term) /\
                 (p:form) IN (s:form->bool)
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     (p:form))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((term_of_num:num->term) o (v:num->num))
            (p:form) [6]
    proof
      let v be num->num;
      let p be form;
      assume (p:form) IN (s:form->bool) [7];
      assume (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num) [8];
      assume !(v:num->term) (p:form).
                 (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term) /\
                 (p:form) IN (s:form->bool)
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     (p:form) [9];
      (!(x:num).
           ?(t:term).
               (t:term) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
               (v:num->num) (x:num) = (num_of_term:term->num) (t:term))
      ==> (!(x:num).
               (term_of_num:num->term) ((v:num->num) (x:num)) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [TERM_OF_NUM]),5,4,9,7;
      (!(x:num).
           (v:num->num) (x:num) IN
           {(num_of_term:term->num) (t:term) | (t:term) IN
                                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))})
      ==> (!(x:num).
               ((term_of_num:num->term) o (v:num->num)) (x:num) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; o_THM]),5,4,9,7,10;
      (!(x:num).
           (v:num->num) (x:num) IN
           (Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
      ==> (!(x:num).
               ((term_of_num:num->term) o (v:num->num)) (x:num) IN
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LOWMOD; Dom_DEF]),5,4,9,7,11;
      (!(x:num).
           (v:num->num) (x:num) IN
           (Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
           ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))))
      ==> (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((term_of_num:num->term) o (v:num->num)) /\
          (p:form) IN (s:form->bool) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),5,4,9,7,12;
      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((term_of_num:num->term) o (v:num->num)) /\
      (p:form) IN (s:form->bool) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [valuation]))),5,4,9,8,7,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,9,8,7,14;
    (!(v:num->term) (p:form).
         (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (v:num->term) /\
         (p:form) IN (s:form->bool)
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             (p:form))
    ==> (!(v:num->num) (p:form).
             (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num) /\
             (p:form) IN (s:form->bool)
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((term_of_num:num->term) o (v:num->num))
                 (p:form)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),5,4,6;
    (!(v:num->term) (p:form).
         (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (v:num->term) /\
         (p:form) IN (s:form->bool)
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             (p:form))
    ==> (!(v:num->num) (p:form).
             (valuation:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->bool)
             ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
             (v:num->num) /\
             (p:form) IN (s:form->bool)
             ==> (holds:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->(num->num)->form->bool)
                 ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
                 (v:num->num)
                 (p:form)) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [LOWMOD_HOLDS]),5,4,15;
    (!(v:num->term) (p:form).
         (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (v:num->term) /\
         (p:form) IN (s:form->bool)
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             (p:form))
    ==> (LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        (s:form->bool) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [satisfies]),5,4,16;
    (LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
    (s:form->bool) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [satisfies]))),5,4,3,17;
    (interpretation:(num#num->bool)#(num#num->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool))
    ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) /\
    ~((Dom:(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->num->bool)
      ((LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) =
      {}) /\
    (LOWMOD:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool))
    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
    (s:form->bool) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LOWMOD_DOM_EMPTY; LOWMOD_INTERPRETATION]),5,4,3,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "LOWMOD C")),5,4,3,19;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC (MATCH_MP CANON))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now the Uniformity Lemma.                                                 *)
(* ------------------------------------------------------------------------- *)

let UNIFORMITY = Miz3_inline.prove
 (`qfree p /\ (!C v. ~(Dom C = EMPTY) /\
                     valuation(C) v ==> holds C (v:num->term) (ITLIST ?? xs p))
   ==> ?is. (!i x. MEM i is ==> terms(FST(language {p})) (i x)) /\
            !d. pholds(d) (ITLIST (||) (MAP (\i. formsubst i p) is) False)`,
  ("@binding:Logic/canon.ml:586:4:UNIFORMITY:0", {miz|parameter xs be (num)list;
parameter p be form;
(qfree:form->bool) (p:form) /\
(!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
     (v:num->term).
     ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
       (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
       {}) /\
     (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     (v:num->term)
     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (v:num->term)
         ((ITLIST:(num->form->form)->(num)list->form->form)
          (?? :num->form->form)
          (xs:(num)list)
         (p:form)))
==> (?(is:(num->term)list).
         (!(i:num->term) (x:num).
              (MEM:(num->term)->(num->term)list->bool) (i:num->term)
              (is:(num->term)list)
              ==> (terms:(num#num->bool)->term->bool)
                  ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(p:form)}))
                  ((i:num->term) (x:num))) /\
         (!(d:form->bool).
              (pholds:(form->bool)->form->bool) (d:form->bool)
              ((ITLIST:(form->form->form)->(form)list->form->form)
               ((||):form->form->form)
               ((MAP:((num->term)->form)->(num->term)list->(form)list)
                (\(i:num->term).
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form))
               (is:(num->term)list))
              (False:form)))) [1]
proof
  (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
       (v:num->term).
       ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         {}) /\
       (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
       (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       (v:num->term)
       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (v:num->term)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (?? :num->form->form)
            (xs:(num)list)
           (p:form)))
  ==> (qfree:form->bool) (p:form)
  ==> (?(is:(num->term)list).
           (!(i:num->term) (x:num).
                (MEM:(num->term)->(num->term)list->bool) (i:num->term)
                (is:(num->term)list)
                ==> (terms:(num#num->bool)->term->bool)
                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(p:form)}))
                    ((i:num->term) (x:num))) /\
           (!(d:form->bool).
                (pholds:(form->bool)->form->bool) (d:form->bool)
                ((ITLIST:(form->form->form)->(form)list->form->form)
                 ((||):form->form->form)
                 ((MAP:((num->term)->form)->(num->term)list->(form)list)
                  (\(i:num->term).
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (p:form))
                 (is:(num->term)list))
                (False:form)))) [2]
  proof
    assume !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
               (v:num->term).
               ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 {}) /\
               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (v:num->term)
                   ((ITLIST:(num->form->form)->(num)list->form->form)
                    (?? :num->form->form)
                    (xs:(num)list)
                   (p:form)) [3];
    assume (qfree:form->bool) (p:form) [4];
    !(d:form->bool).
        ?(p':form).
            (p':form) IN
            {(formsubst:(num->term)->form->form) (i:num->term) (q:form) | 
            (q:form) IN {(p:form)} /\
            (!(x:num).
                 (i:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})))} /\
            (pholds:(form->bool)->form->bool) (d:form->bool) (p':form) [5]
    proof
      let d be form->bool;
      (!(v:num->term) (p':form).
           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            {(p:form)})
           (d:form->bool))
           (v:num->term) /\
           (p':form) = (Not:form->form) (p:form)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)})
               (d:form->bool))
               (v:num->term)
               (p':form))
      ==> (F:bool) [6]
      proof
        assume !(v:num->term) (p':form).
                   (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(p:form)})
                   (d:form->bool))
                   (v:num->term) /\
                   (p':form) = (Not:form->form) (p:form)
                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)})
                       (d:form->bool))
                       (v:num->term)
                       (p':form) [7];
        ?(x:term).
            (terms:(num#num->bool)->term->bool)
            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            {(p:form)}))
            (x:term) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [terms_RULES]),4,7;
        ?(x:term).
            (x:term) IN
            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             {(p:form)})
            (d:form->bool)) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Dom_DEF; canon_of_prop; IN]),4,7,8;
        ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           {(p:form)})
          (d:form->bool)) =
          {}) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY]),4,7,9;
        ?(v:num->term).
            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             {(p:form)})
            (d:form->bool))
            (v:num->term) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC VALUATION_EXISTS),4,7,10;
        !(v:num->term).
            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             {(p:form)})
            (d:form->bool))
            (v:num->term)
            ==> (?(v:num->term).
                     (~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         {(p:form)})
                        (d:form->bool)) =
                        {}) /\
                      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool))
                      (v:num->term)) /\
                     ~(?(as:(term)list).
                           (LENGTH:(term)list->num) (as:(term)list) =
                           (LENGTH:(num)list->num) (xs:(num)list) /\
                           (ALL:(term->bool)->(term)list->bool)
                           ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool)))
                           (as:(term)list) /\
                           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                            (valmod:num#term->(num->term)->num->term)
                            ((REVERSE:(num#term)list->(num#term)list)
                            ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                             (\(x:num) (a:term). (x:num),(a:term))
                             (xs:(num)list)
                            (as:(term)list)))
                           (v:num->term))
                           (p:form))) [12]
        proof
          let v be num->term;
          assume (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(p:form)})
                 (d:form->bool))
                 (v:num->term) [13];
          !(as:(term)list).
              (ALL:(term->bool)->(term)list->bool)
              ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(p:form)})
              (d:form->bool)))
              (as:(term)list)
              ==> (LENGTH:(term)list->num) (as:(term)list) =
                  (LENGTH:(num)list->num) (xs:(num)list)
              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool))
                  ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                   (valmod:num#term->(num->term)->num->term)
                   ((REVERSE:(num#term)list->(num#term)list)
                   ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                    (\(x:num) (a:term). (x:num),(a:term))
                    (xs:(num)list)
                   (as:(term)list)))
                  (v:num->term))
                  ((Not:form->form) (p:form)) [14]
          proof
            let as be (term)list;
            assume (ALL:(term->bool)->(term)list->bool)
                   ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(p:form)})
                   (d:form->bool)))
                   (as:(term)list) [15];
            assume (LENGTH:(term)list->num) (as:(term)list) =
                   (LENGTH:(num)list->num) (xs:(num)list) [16];
            !(x:num).
                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool))
                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                 (valmod:num#term->(num->term)->num->term)
                 ((REVERSE:(num#term)list->(num#term)list)
                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                  (\(x:num) (a:term). (x:num),(a:term))
                  (xs:(num)list)
                 (as:(term)list)))
                 (v:num->term)
                (x:num)) [17]
            proof
              let x be num;
              !(v:num->term).
                  (!(x:num).
                       (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)})
                       (d:form->bool))
                       ((v:num->term) (x:num)))
                  ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool))
                      ((v:num->term) (x:num)) [18]
                by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,7;
              !(v:num->term).
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool))
                  (v:num->term)
                  ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool))
                      ((v:num->term) (x:num)) [19]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [valuation; IN]),4,7,18;
              (LENGTH:(term)list->num) [] = (LENGTH:(num)list->num) []
              ==> (ALL:(term->bool)->(term)list->bool)
                  ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool)))
                  []
              ==> (!(v:num->term).
                       (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)})
                       (d:form->bool))
                       (v:num->term)
                       ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                            (valmod:num#term->(num->term)->num->term)
                            ((REVERSE:(num#term)list->(num#term)list)
                            ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                             (\(x:num) (a:term). (x:num),(a:term))
                             []
                            []))
                            (v:num->term)
                           (x:num))) [20]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH; NOT_SUC; MAP2; REVERSE; ITLIST; ALL]),4,7,19;
              !(h:term) (t:(term)list).
                  ((LENGTH:(term)list->num) (t:(term)list) =
                   (LENGTH:(num)list->num) []
                   ==> (ALL:(term->bool)->(term)list->bool)
                       ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)})
                       (d:form->bool)))
                       (t:(term)list)
                   ==> (!(v:num->term).
                            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)})
                            (d:form->bool))
                            (v:num->term)
                            ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)})
                                (d:form->bool))
                                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                 (valmod:num#term->(num->term)->num->term)
                                 ((REVERSE:(num#term)list->(num#term)list)
                                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                  (\(x:num) (a:term). (x:num),(a:term))
                                  []
                                 (t:(term)list)))
                                 (v:num->term)
                                (x:num))))
                  ==> (LENGTH:(term)list->num)
                      ((CONS:term->(term)list->(term)list) (h:term)
                      (t:(term)list)) =
                      (LENGTH:(num)list->num) []
                  ==> (ALL:(term->bool)->(term)list->bool)
                      ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool)))
                      ((CONS:term->(term)list->(term)list) (h:term)
                      (t:(term)list))
                  ==> (!(v:num->term).
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           (v:num->term)
                           ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                (valmod:num#term->(num->term)->num->term)
                                ((REVERSE:(num#term)list->(num#term)list)
                                ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                 (\(x:num) (a:term). (x:num),(a:term))
                                 []
                                ((CONS:term->(term)list->(term)list)
                                 (h:term)
                                (t:(term)list))))
                                (v:num->term)
                               (x:num))) [21]
              proof
                let h be term;
                let t be (term)list;
                assume (LENGTH:(term)list->num) (t:(term)list) =
                       (LENGTH:(num)list->num) []
                       ==> (ALL:(term->bool)->(term)list->bool)
                           ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool)))
                           (t:(term)list)
                       ==> (!(v:num->term).
                                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)})
                                (d:form->bool))
                                (v:num->term)
                                ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     {(p:form)})
                                    (d:form->bool))
                                    ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                     (valmod:num#term->(num->term)->num->term)
                                     ((REVERSE:(num#term)list->(num#term)list)
                                     ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                      (\(x:num) (a:term).
                                           (x:num),(a:term))
                                      []
                                     (t:(term)list)))
                                     (v:num->term)
                                    (x:num))) [22];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH; NOT_SUC; MAP2; REVERSE; ITLIST; ALL]),4,7,22;
              !(as:(term)list).
                  (LENGTH:(term)list->num) (as:(term)list) =
                  (LENGTH:(num)list->num) []
                  ==> (ALL:(term->bool)->(term)list->bool)
                      ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool)))
                      (as:(term)list)
                  ==> (!(v:num->term).
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           (v:num->term)
                           ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                (valmod:num#term->(num->term)->num->term)
                                ((REVERSE:(num#term)list->(num#term)list)
                                ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                 (\(x:num) (a:term). (x:num),(a:term))
                                 []
                                (as:(term)list)))
                                (v:num->term)
                               (x:num))) [23]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,7,20,21;
              !(h:num) (t:(num)list).
                  (!(as:(term)list).
                       (LENGTH:(term)list->num) (as:(term)list) =
                       (LENGTH:(num)list->num) (t:(num)list)
                       ==> (ALL:(term->bool)->(term)list->bool)
                           ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool)))
                           (as:(term)list)
                       ==> (!(v:num->term).
                                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)})
                                (d:form->bool))
                                (v:num->term)
                                ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     {(p:form)})
                                    (d:form->bool))
                                    ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                     (valmod:num#term->(num->term)->num->term)
                                     ((REVERSE:(num#term)list->(num#term)list)
                                     ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                      (\(x:num) 
                                           (a:term).
                                           (x:num),(a:term))
                                      (t:(num)list)
                                     (as:(term)list)))
                                     (v:num->term)
                                    (x:num))))
                  ==> (!(as:(term)list).
                           (LENGTH:(term)list->num) (as:(term)list) =
                           (LENGTH:(num)list->num)
                           ((CONS:num->(num)list->(num)list) (h:num)
                           (t:(num)list))
                           ==> (ALL:(term->bool)->(term)list->bool)
                               ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool)))
                               (as:(term)list)
                           ==> (!(v:num->term).
                                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     {(p:form)})
                                    (d:form->bool))
                                    (v:num->term)
                                    ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                         {(p:form)})
                                        (d:form->bool))
                                        ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                         (valmod:num#term->(num->term)->num->term)
                                         ((REVERSE:(num#term)list->(num#term)list)
                                         ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                          (\(x:num) 
                                            (a:term).
                                            (x:num),(a:term))
                                          ((CONS:num->(num)list->(num)list)
                                           (h:num)
                                          (t:(num)list))
                                         (as:(term)list)))
                                         (v:num->term)
                                        (x:num)))) [24]
              proof
                let h be num;
                let t be (num)list;
                assume !(as:(term)list).
                           (LENGTH:(term)list->num) (as:(term)list) =
                           (LENGTH:(num)list->num) (t:(num)list)
                           ==> (ALL:(term->bool)->(term)list->bool)
                               ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool)))
                               (as:(term)list)
                           ==> (!(v:num->term).
                                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     {(p:form)})
                                    (d:form->bool))
                                    (v:num->term)
                                    ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                         {(p:form)})
                                        (d:form->bool))
                                        ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                         (valmod:num#term->(num->term)->num->term)
                                         ((REVERSE:(num#term)list->(num#term)list)
                                         ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                          (\(x:num) (a:term).
                                               (x:num),(a:term))
                                          (t:(num)list)
                                         (as:(term)list)))
                                         (v:num->term)
                                        (x:num))) [25];
                (LENGTH:(term)list->num) [] =
                (LENGTH:(num)list->num)
                ((CONS:num->(num)list->(num)list) (h:num)
                (t:(num)list))
                ==> (ALL:(term->bool)->(term)list->bool)
                    ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {(p:form)})
                    (d:form->bool)))
                    []
                ==> (!(v:num->term).
                         (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                         ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)})
                         (d:form->bool))
                         (v:num->term)
                         ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)})
                             (d:form->bool))
                             ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                              (valmod:num#term->(num->term)->num->term)
                              ((REVERSE:(num#term)list->(num#term)list)
                              ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                               (\(x:num) (a:term). (x:num),(a:term))
                               ((CONS:num->(num)list->(num)list)
                                (h:num)
                               (t:(num)list))
                              []))
                              (v:num->term)
                             (x:num))) [26]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH; NOT_SUC; MAP2; REVERSE; ITLIST; ALL]),4,7,25;
                !(h':term) (t':(term)list).
                    ((LENGTH:(term)list->num) (t':(term)list) =
                     (LENGTH:(num)list->num)
                     ((CONS:num->(num)list->(num)list) (h:num)
                     (t:(num)list))
                     ==> (ALL:(term->bool)->(term)list->bool)
                         ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                         ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)})
                         (d:form->bool)))
                         (t':(term)list)
                     ==> (!(v:num->term).
                              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)})
                              (d:form->bool))
                              (v:num->term)
                              ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(p:form)})
                                  (d:form->bool))
                                  ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                   (valmod:num#term->(num->term)->num->term)
                                   ((REVERSE:(num#term)list->(num#term)list)
                                   ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                    (\(x:num) (a:term).
                                         (x:num),(a:term))
                                    ((CONS:num->(num)list->(num)list)
                                     (h:num)
                                    (t:(num)list))
                                   (t':(term)list)))
                                   (v:num->term)
                                  (x:num))))
                    ==> (LENGTH:(term)list->num)
                        ((CONS:term->(term)list->(term)list) (h':term)
                        (t':(term)list)) =
                        (LENGTH:(num)list->num)
                        ((CONS:num->(num)list->(num)list) (h:num)
                        (t:(num)list))
                    ==> (ALL:(term->bool)->(term)list->bool)
                        ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         {(p:form)})
                        (d:form->bool)))
                        ((CONS:term->(term)list->(term)list) (h':term)
                        (t':(term)list))
                    ==> (!(v:num->term).
                             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)})
                             (d:form->bool))
                             (v:num->term)
                             ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {(p:form)})
                                 (d:form->bool))
                                 ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                  (valmod:num#term->(num->term)->num->term)
                                  ((REVERSE:(num#term)list->(num#term)list)
                                  ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                   (\(x:num) (a:term).
                                        (x:num),(a:term))
                                   ((CONS:num->(num)list->(num)list)
                                    (h:num)
                                   (t:(num)list))
                                  ((CONS:term->(term)list->(term)list)
                                   (h':term)
                                  (t':(term)list))))
                                  (v:num->term)
                                 (x:num))) [27]
                proof
                  let h' be term;
                  let t' be (term)list;
                  assume (LENGTH:(term)list->num) (t':(term)list) =
                         (LENGTH:(num)list->num)
                         ((CONS:num->(num)list->(num)list) (h:num)
                         (t:(num)list))
                         ==> (ALL:(term->bool)->(term)list->bool)
                             ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)})
                             (d:form->bool)))
                             (t':(term)list)
                         ==> (!(v:num->term).
                                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(p:form)})
                                  (d:form->bool))
                                  (v:num->term)
                                  ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                       {(p:form)})
                                      (d:form->bool))
                                      ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                       (valmod:num#term->(num->term)->num->term)
                                       ((REVERSE:(num#term)list->(num#term)list)
                                       ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                        (\(x:num) (a:term).
                                             (x:num),(a:term))
                                        ((CONS:num->(num)list->(num)list)
                                         (h:num)
                                        (t:(num)list))
                                       (t':(term)list)))
                                       (v:num->term)
                                      (x:num))) [28];
                  ((ALL:(term->bool)->(term)list->bool)
                   ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(p:form)})
                   (d:form->bool)))
                   (t':(term)list)
                   ==> (!(v:num->term).
                            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)})
                            (d:form->bool))
                            (v:num->term)
                            ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)})
                                (d:form->bool))
                                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                 (valmod:num#term->(num->term)->num->term)
                                 ((REVERSE:(num#term)list->(num#term)list)
                                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                  (\(x:num) (a:term). (x:num),(a:term))
                                  (t:(num)list)
                                 (t':(term)list)))
                                 (v:num->term)
                                (x:num))))
                  ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool))
                      (h':term) /\
                      (ALL:(term->bool)->(term)list->bool)
                      ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool)))
                      (t':(term)list)
                  ==> (!(v:num->term).
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           (v:num->term)
                           ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                (valmod:num#term->(num->term)->num->term)
                                ((REVERSE:(num#term)list->(num#term)list)
                                ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                 (\(x:num) (a:term). (x:num),(a:term))
                                 (t:(num)list)
                                (t':(term)list)))
                                ((valmod:num#term->(num->term)->num->term)
                                 ((h:num),(h':term))
                                (v:num->term))
                               (x:num))) [29]
                  proof
                    assume (ALL:(term->bool)->(term)list->bool)
                           ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool)))
                           (t':(term)list)
                           ==> (!(v:num->term).
                                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     {(p:form)})
                                    (d:form->bool))
                                    (v:num->term)
                                    ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                         {(p:form)})
                                        (d:form->bool))
                                        ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                         (valmod:num#term->(num->term)->num->term)
                                         ((REVERSE:(num#term)list->(num#term)list)
                                         ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                          (\(x:num) (a:term).
                                               (x:num),(a:term))
                                          (t:(num)list)
                                         (t':(term)list)))
                                         (v:num->term)
                                        (x:num))) [30];
                    (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {(p:form)})
                    (d:form->bool))
                    (h':term)
                    ==> (ALL:(term->bool)->(term)list->bool)
                        ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         {(p:form)})
                        (d:form->bool)))
                        (t':(term)list)
                    ==> (!(v:num->term).
                             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)})
                             (d:form->bool))
                             (v:num->term)
                             ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {(p:form)})
                                 (d:form->bool))
                                 ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                  (valmod:num#term->(num->term)->num->term)
                                  ((REVERSE:(num#term)list->(num#term)list)
                                  ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                   (\(x:num) (a:term).
                                        (x:num),(a:term))
                                   (t:(num)list)
                                  (t':(term)list)))
                                  ((valmod:num#term->(num->term)->num->term)
                                   ((h:num),(h':term))
                                  (v:num->term))
                                 (x:num))) [31]
                    proof
                      assume (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)})
                             (d:form->bool))
                             (h':term) [32];
                      (!(v:num->term).
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           (v:num->term)
                           ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                (valmod:num#term->(num->term)->num->term)
                                ((REVERSE:(num#term)list->(num#term)list)
                                ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                 (\(x:num) (a:term). (x:num),(a:term))
                                 (t:(num)list)
                                (t':(term)list)))
                                (v:num->term)
                               (x:num)))
                      ==> (!(v:num->term).
                               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               (v:num->term)
                               ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)})
                                   (d:form->bool))
                                   ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                    (valmod:num#term->(num->term)->num->term)
                                    ((REVERSE:(num#term)list->(num#term)list)
                                    ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                     (\(x:num) (a:term).
                                          (x:num),(a:term))
                                     (t:(num)list)
                                    (t':(term)list)))
                                    ((valmod:num#term->(num->term)->num->term)
                                     ((h:num),(h':term))
                                    (v:num->term))
                                   (x:num))) [33]
                      proof
                        assume !(v:num->term).
                                   (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)})
                                   (d:form->bool))
                                   (v:num->term)
                                   ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                        {(p:form)})
                                       (d:form->bool))
                                       ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                        (valmod:num#term->(num->term)->num->term)
                                        ((REVERSE:(num#term)list->(num#term)list)
                                        ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                         (\(x:num) (a:term).
                                              (x:num),(a:term))
                                         (t:(num)list)
                                        (t':(term)list)))
                                        (v:num->term)
                                       (x:num)) [34];
                        !(v:num->term).
                            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)})
                            (d:form->bool))
                            (v:num->term)
                            ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)})
                                (d:form->bool))
                                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                 (valmod:num#term->(num->term)->num->term)
                                 ((REVERSE:(num#term)list->(num#term)list)
                                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                  (\(x:num) (a:term). (x:num),(a:term))
                                  (t:(num)list)
                                 (t':(term)list)))
                                 ((valmod:num#term->(num->term)->num->term)
                                  ((h:num),(h':term))
                                 (v:num->term))
                                (x:num)) [35]
                        proof
                          let v be num->term;
                          assume (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {(p:form)})
                                 (d:form->bool))
                                 (v:num->term) [36];
                          (!(x:num).
                               (v:num->term) (x:num) IN
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool)))
                          ==> (!(v:num->term).
                                   (!(x:num).
                                        (v:num->term) (x:num) IN
                                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                         {(p:form)})
                                        (d:form->bool)))
                                   ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                        {(p:form)})
                                       (d:form->bool))
                                       ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                        (valmod:num#term->(num->term)->num->term)
                                        ((REVERSE:(num#term)list->(num#term)list)
                                        ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                         (\(x:num) (a:term).
                                              (x:num),(a:term))
                                         (t:(num)list)
                                        (t':(term)list)))
                                        (v:num->term)
                                       (x:num)))
                          ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)})
                              (d:form->bool))
                              (h':term)
                          ==> ((ALL:(term->bool)->(term)list->bool)
                               ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool)))
                               (t':(term)list)
                               ==> (!(v:num->term).
                                        (!(x:num).
                                             (v:num->term) (x:num) IN
                                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                              {(p:form)})
                                             (d:form->bool)))
                                        ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                             {(p:form)})
                                            (d:form->bool))
                                            ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                             (valmod:num#term->(num->term)->num->term)
                                             ((REVERSE:(num#term)list->(num#term)list)
                                             ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                              (\(x:num) (a:term).
                                                   (x:num),(a:term))
                                              (t:(num)list)
                                             (t':(term)list)))
                                             (v:num->term)
                                            (x:num))))
                          ==> ((LENGTH:(term)list->num) (t':(term)list) =
                               (LENGTH:(num)list->num)
                               ((CONS:num->(num)list->(num)list)
                                (h:num)
                               (t:(num)list))
                               ==> (ALL:(term->bool)->(term)list->bool)
                                   ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)})
                                   (d:form->bool)))
                                   (t':(term)list)
                               ==> (!(v:num->term).
                                        (!(x:num).
                                             (v:num->term) (x:num) IN
                                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                              {(p:form)})
                                             (d:form->bool)))
                                        ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                             {(p:form)})
                                            (d:form->bool))
                                            ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                             (valmod:num#term->(num->term)->num->term)
                                             ((REVERSE:(num#term)list->(num#term)list)
                                             ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                              (\(x:num) (a:term).
                                                   (x:num),(a:term))
                                              ((CONS:num->(num)list->(num)list)
                                               (h:num)
                                              (t:(num)list))
                                             (t':(term)list)))
                                             (v:num->term)
                                            (x:num))))
                          ==> (!(as:(term)list).
                                   (LENGTH:(term)list->num)
                                   (as:(term)list) =
                                   (LENGTH:(num)list->num)
                                   (t:(num)list)
                                   ==> (ALL:(term->bool)->(term)list->bool)
                                       ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                        {(p:form)})
                                       (d:form->bool)))
                                       (as:(term)list)
                                   ==> (!(v:num->term).
                                            (!(x:num).
                                                 (v:num->term) (x:num) IN
                                                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                  {(p:form)})
                                                 (d:form->bool)))
                                            ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                 {(p:form)})
                                                (d:form->bool))
                                                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                                 (valmod:num#term->(num->term)->num->term)
                                                 ((REVERSE:(num#term)list->(num#term)list)
                                                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                                  (\(x:num) 
                                                       (a:term).
                                                       (x:num),(a:term))
                                                  (t:(num)list)
                                                 (as:(term)list)))
                                                 (v:num->term)
                                                (x:num))))
                          ==> (!(v:num->term) (p':form).
                                   (!(x:num).
                                        (v:num->term) (x:num) IN
                                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                        ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                         {(p:form)})
                                        (d:form->bool))) /\
                                   (p':form) =
                                   (Not:form->form) (p:form)
                                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                        {(p:form)})
                                       (d:form->bool))
                                       (v:num->term)
                                       (p':form))
                          ==> (!(x:num).
                                   (if (x:num) = (h:num)
                                    then (h':term)
                                    else (v:num->term) (x:num)) IN
                                   (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)})
                                   (d:form->bool))) [37]
                          proof
                            assume !(x:num).
                                       (v:num->term) (x:num) IN
                                       (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                        {(p:form)})
                                       (d:form->bool)) [38];
                            assume !(v:num->term).
                                       (!(x:num).
                                            (v:num->term) (x:num) IN
                                            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                             {(p:form)})
                                            (d:form->bool)))
                                       ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                            {(p:form)})
                                           (d:form->bool))
                                           ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                            (valmod:num#term->(num->term)->num->term)
                                            ((REVERSE:(num#term)list->(num#term)list)
                                            ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                             (\(x:num) (a:term).
                                                  (x:num),(a:term))
                                             (t:(num)list)
                                            (t':(term)list)))
                                            (v:num->term)
                                           (x:num)) [39];
                            assume (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)})
                                   (d:form->bool))
                                   (h':term) [40];
                            assume (ALL:(term->bool)->(term)list->bool)
                                   ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)})
                                   (d:form->bool)))
                                   (t':(term)list)
                                   ==> (!(v:num->term).
                                            (!(x:num).
                                                 (v:num->term) (x:num) IN
                                                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                  {(p:form)})
                                                 (d:form->bool)))
                                            ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                 {(p:form)})
                                                (d:form->bool))
                                                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                                 (valmod:num#term->(num->term)->num->term)
                                                 ((REVERSE:(num#term)list->(num#term)list)
                                                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                                  (\(x:num) (a:term).
                                                       (x:num),(a:term))
                                                  (t:(num)list)
                                                 (t':(term)list)))
                                                 (v:num->term)
                                                (x:num))) [41];
                            assume (LENGTH:(term)list->num)
                                   (t':(term)list) =
                                   (LENGTH:(num)list->num)
                                   ((CONS:num->(num)list->(num)list)
                                    (h:num)
                                   (t:(num)list))
                                   ==> (ALL:(term->bool)->(term)list->bool)
                                       ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                        {(p:form)})
                                       (d:form->bool)))
                                       (t':(term)list)
                                   ==> (!(v:num->term).
                                            (!(x:num).
                                                 (v:num->term) (x:num) IN
                                                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                  {(p:form)})
                                                 (d:form->bool)))
                                            ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                 {(p:form)})
                                                (d:form->bool))
                                                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                                 (valmod:num#term->(num->term)->num->term)
                                                 ((REVERSE:(num#term)list->(num#term)list)
                                                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                                  (\(x:num) (a:term).
                                                       (x:num),(a:term))
                                                  ((CONS:num->(num)list->(num)list)
                                                   (h:num)
                                                  (t:(num)list))
                                                 (t':(term)list)))
                                                 (v:num->term)
                                                (x:num))) [42];
                            assume !(as:(term)list).
                                       (LENGTH:(term)list->num)
                                       (as:(term)list) =
                                       (LENGTH:(num)list->num)
                                       (t:(num)list)
                                       ==> (ALL:(term->bool)->(term)list->bool)
                                           ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                            {(p:form)})
                                           (d:form->bool)))
                                           (as:(term)list)
                                       ==> (!(v:num->term).
                                                (!(x:num).
                                                     (v:num->term)
                                                     (x:num) IN
                                                     (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                     ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                      {(p:form)})
                                                     (d:form->bool)))
                                                ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                     {(p:form)})
                                                    (d:form->bool))
                                                    ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                                     (valmod:num#term->(num->term)->num->term)
                                                     ((REVERSE:(num#term)list->(num#term)list)
                                                     ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                                      (\(x:num) (a:term).
                                                           (x:num),
                                                           (a:term))
                                                      (t:(num)list)
                                                     (as:(term)list)))
                                                     (v:num->term)
                                                    (x:num))) [43];
                            assume !(v:num->term) (p':form).
                                       (!(x:num).
                                            (v:num->term) (x:num) IN
                                            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                             {(p:form)})
                                            (d:form->bool))) /\
                                       (p':form) =
                                       (Not:form->form) (p:form)
                                       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                            {(p:form)})
                                           (d:form->bool))
                                           (v:num->term)
                                           (p':form) [44];
                            !(x':num).
                                (if (x':num) = (h:num)
                                 then (h':term)
                                 else (v:num->term) (x':num)) IN
                                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)})
                                (d:form->bool)) [45]
                            proof
                              let x' be num;
                              (x':num) = (h:num)
                              ==> (h':term) IN
                                  (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(p:form)})
                                  (d:form->bool)) [46]
                              proof
                                assume (x':num) = (h:num) [47];
                                (h':term) IN
                                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)})
                                (d:form->bool)) [48]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN]),4,44,43,42,41,40,39,38,47;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,44,43,42,41,40,39,38,47,48;
                              ~((x':num) = (h:num))
                              ==> (v:num->term) (x':num) IN
                                  (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(p:form)})
                                  (d:form->bool)) [49]
                              proof
                                assume ~((x':num) = (h:num)) [50];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,44,43,42,41,40,39,38,50;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,44,43,42,41,40,39,38,46,49;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,44,43,42,41,40,39,38,45;
                          !(x:num).
                              (if (x:num) = (h:num)
                               then (h':term)
                               else (v:num->term) (x:num)) IN
                              (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)})
                              (d:form->bool)) [51]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation])),4,7,25,28,30,32,34,36,37;
                          (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                          ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)})
                          (d:form->bool))
                          ((valmod:num#term->(num->term)->num->term)
                           ((h:num),(h':term))
                          (v:num->term)) [52]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; valmod]),4,7,25,28,30,32,34,36,51;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,7,25,28,30,32,34,36,52;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,7,25,28,30,32,34,35;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),4,7,25,28,30,32,33;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,7,25,28,30,31;
                  (LENGTH:(term)list->num) (t':(term)list) =
                  (LENGTH:(num)list->num) (t:(num)list)
                  ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool))
                      (h':term) /\
                      (ALL:(term->bool)->(term)list->bool)
                      ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool)))
                      (t':(term)list)
                  ==> (!(v:num->term).
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           (v:num->term)
                           ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                (valmod:num#term->(num->term)->num->term)
                                ((REVERSE:(num#term)list->(num#term)list)
                                ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                 (\(x:num) (a:term). (x:num),(a:term))
                                 (t:(num)list)
                                (t':(term)list)))
                                ((valmod:num#term->(num->term)->num->term)
                                 ((h:num),(h':term))
                                (v:num->term))
                               (x:num))) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),4,7,25,28,29;
                  (SUC:num->num)
                  ((LENGTH:(term)list->num) (t':(term)list)) =
                  (SUC:num->num)
                  ((LENGTH:(num)list->num) (t:(num)list))
                  ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool))
                      (h':term) /\
                      (ALL:(term->bool)->(term)list->bool)
                      ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool)))
                      (t':(term)list)
                  ==> (!(v:num->term).
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           (v:num->term)
                           ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                (valmod:num#term->(num->term)->num->term)
                                ((APPEND:(num#term)list->(num#term)list->(num#term)list)
                                 ((REVERSE:(num#term)list->(num#term)list)
                                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                  (\(x:num) (a:term). (x:num),(a:term))
                                  (t:(num)list)
                                 (t':(term)list)))
                                [(h:num),(h':term)])
                                (v:num->term)
                               (x:num))) [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUC_INJ; ITLIST_EXTRA]),4,7,25,28,53;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH; NOT_SUC; MAP2; REVERSE; ITLIST; ALL]),4,7,25,28,54;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),4,7,25,26,27;
              !(xs:(num)list) (as:(term)list).
                  (LENGTH:(term)list->num) (as:(term)list) =
                  (LENGTH:(num)list->num) (xs:(num)list)
                  ==> (ALL:(term->bool)->(term)list->bool)
                      ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool)))
                      (as:(term)list)
                  ==> (!(v:num->term).
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           (v:num->term)
                           ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                (valmod:num#term->(num->term)->num->term)
                                ((REVERSE:(num#term)list->(num#term)list)
                                ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                 (\(x:num) (a:term). (x:num),(a:term))
                                 (xs:(num)list)
                                (as:(term)list)))
                                (v:num->term)
                               (x:num))) [55]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,7,23,24;
              !(as:(term)list).
                  (LENGTH:(term)list->num) (as:(term)list) =
                  (LENGTH:(num)list->num) (xs:(num)list)
                  ==> (ALL:(term->bool)->(term)list->bool)
                      ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool)))
                      (as:(term)list)
                  ==> (!(v:num->term).
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           (v:num->term)
                           ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})
                               (d:form->bool))
                               ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                                (valmod:num#term->(num->term)->num->term)
                                ((REVERSE:(num#term)list->(num#term)list)
                                ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                                 (\(x:num) (a:term). (x:num),(a:term))
                                 (xs:(num)list)
                                (as:(term)list)))
                                (v:num->term)
                               (x:num))) [56]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "xs:num list"), (parse_term "xs:num list"))),4,7,55;
              (LENGTH:(term)list->num) (as:(term)list) =
              (LENGTH:(num)list->num) (xs:(num)list)
              ==> (ALL:(term->bool)->(term)list->bool)
                  ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool)))
                  (as:(term)list)
              ==> (!(v:num->term).
                       (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)})
                       (d:form->bool))
                       (v:num->term)
                       ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                            (valmod:num#term->(num->term)->num->term)
                            ((REVERSE:(num#term)list->(num#term)list)
                            ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                             (\(x:num) (a:term). (x:num),(a:term))
                             (xs:(num)list)
                            (as:(term)list)))
                            (v:num->term)
                           (x:num))) [57]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "as:term list"), (parse_term "as:term list"))),4,7,56;
              (ALL:(term->bool)->(term)list->bool)
              ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(p:form)})
              (d:form->bool)))
              (as:(term)list)
              ==> (!(v:num->term).
                       (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                       ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)})
                       (d:form->bool))
                       (v:num->term)
                       ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)})
                           (d:form->bool))
                           ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                            (valmod:num#term->(num->term)->num->term)
                            ((REVERSE:(num#term)list->(num#term)list)
                            ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                             (\(x:num) (a:term). (x:num),(a:term))
                             (xs:(num)list)
                            (as:(term)list)))
                            (v:num->term)
                           (x:num))) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "LENGTH (as:term list) = LENGTH (xs:num list)")),4,7,16,57;
              !(v:num->term).
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool))
                  (v:num->term)
                  ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                      ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)})
                      (d:form->bool))
                      ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                       (valmod:num#term->(num->term)->num->term)
                       ((REVERSE:(num#term)list->(num#term)list)
                       ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                        (\(x:num) (a:term). (x:num),(a:term))
                        (xs:(num)list)
                       (as:(term)list)))
                       (v:num->term)
                      (x:num)) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL (Dom (canon_of_prop (language {p}) d)) as")),4,7,16,15,58;
              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(p:form)})
              (d:form->bool))
              (v:num->term)
              ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool))
                  ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                   (valmod:num#term->(num->term)->num->term)
                   ((REVERSE:(num#term)list->(num#term)list)
                   ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                    (\(x:num) (a:term). (x:num),(a:term))
                    (xs:(num)list)
                   (as:(term)list)))
                   (v:num->term)
                  (x:num)) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->term"), (parse_term "v:num->term"))),4,7,16,15,59;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "valuation (canon_of_prop (language {p}) d) (v:num->term)")),4,7,13,16,15,60;
            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             {(p:form)})
            (d:form->bool))
            ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
             (valmod:num#term->(num->term)->num->term)
             ((REVERSE:(num#term)list->(num#term)list)
             ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
              (\(x:num) (a:term). (x:num),(a:term))
              (xs:(num)list)
             (as:(term)list)))
            (v:num->term)) /\
            (Not:form->form) (p:form) = (Not:form->form) (p:form) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; IN]),4,7,13,16,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,7,13,16,15,61;
          !(as:(term)list).
              (LENGTH:(term)list->num) (as:(term)list) =
              (LENGTH:(num)list->num) (xs:(num)list) /\
              (ALL:(term->bool)->(term)list->bool)
              ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(p:form)})
              (d:form->bool)))
              (as:(term)list)
              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool))
                  ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                   (valmod:num#term->(num->term)->num->term)
                   ((REVERSE:(num#term)list->(num#term)list)
                   ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                    (\(x:num) (a:term). (x:num),(a:term))
                    (xs:(num)list)
                   (as:(term)list)))
                  (v:num->term))
                  ((Not:form->form) (p:form)) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,7,13,14;
          !(as:(term)list).
              (LENGTH:(term)list->num) (as:(term)list) =
              (LENGTH:(num)list->num) (xs:(num)list) /\
              (ALL:(term->bool)->(term)list->bool)
              ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(p:form)})
              (d:form->bool)))
              (as:(term)list)
              ==> ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(p:form)})
                   (d:form->bool))
                   ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                    (valmod:num#term->(num->term)->num->term)
                    ((REVERSE:(num#term)list->(num#term)list)
                    ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                     (\(x:num) (a:term). (x:num),(a:term))
                     (xs:(num)list)
                    (as:(term)list)))
                   (v:num->term))
                   (p:form) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM HOLDS]),4,7,13,62;
          !(as:(term)list).
              ~((LENGTH:(term)list->num) (as:(term)list) =
                (LENGTH:(num)list->num) (xs:(num)list) /\
                (ALL:(term->bool)->(term)list->bool)
                ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool)))
                (as:(term)list) /\
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool))
                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                 (valmod:num#term->(num->term)->num->term)
                 ((REVERSE:(num#term)list->(num#term)list)
                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                  (\(x:num) (a:term). (x:num),(a:term))
                  (xs:(num)list)
                 (as:(term)list)))
                (v:num->term))
                (p:form)) [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b /\\ c) <=> a /\\ b ==> ~c")]),4,7,13,63;
          ~(?(as:(term)list).
                (LENGTH:(term)list->num) (as:(term)list) =
                (LENGTH:(num)list->num) (xs:(num)list) /\
                (ALL:(term->bool)->(term)list->bool)
                ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool)))
                (as:(term)list) /\
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool))
                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                 (valmod:num#term->(num->term)->num->term)
                 ((REVERSE:(num#term)list->(num#term)list)
                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                  (\(x:num) (a:term). (x:num),(a:term))
                  (xs:(num)list)
                 (as:(term)list)))
                (v:num->term))
                (p:form)) [65]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),4,7,13,64;
          ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             {(p:form)})
            (d:form->bool)) =
            {}) /\
          ~(?(as:(term)list).
                (LENGTH:(term)list->num) (as:(term)list) =
                (LENGTH:(num)list->num) (xs:(num)list) /\
                (ALL:(term->bool)->(term)list->bool)
                ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool)))
                (as:(term)list) /\
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool))
                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                 (valmod:num#term->(num->term)->num->term)
                 ((REVERSE:(num#term)list->(num#term)list)
                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                  (\(x:num) (a:term). (x:num),(a:term))
                  (xs:(num)list)
                 (as:(term)list)))
                (v:num->term))
                (p:form)) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,7,13,10,65;
          (~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              {(p:form)})
             (d:form->bool)) =
             {}) /\
           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
           ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            {(p:form)})
           (d:form->bool))
           (v:num->term)) /\
          ~(?(as:(term)list).
                (LENGTH:(term)list->num) (as:(term)list) =
                (LENGTH:(num)list->num) (xs:(num)list) /\
                (ALL:(term->bool)->(term)list->bool)
                ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool)))
                (as:(term)list) /\
                (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool))
                ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                 (valmod:num#term->(num->term)->num->term)
                 ((REVERSE:(num#term)list->(num#term)list)
                 ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                  (\(x:num) (a:term). (x:num),(a:term))
                  (xs:(num)list)
                 (as:(term)list)))
                (v:num->term))
                (p:form)) [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,13,66;
          ?(v:num->term).
              (~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(p:form)})
                 (d:form->bool)) =
                 {}) /\
               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)})
               (d:form->bool))
               (v:num->term)) /\
              ~(?(as:(term)list).
                    (LENGTH:(term)list->num) (as:(term)list) =
                    (LENGTH:(num)list->num) (xs:(num)list) /\
                    (ALL:(term->bool)->(term)list->bool)
                    ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {(p:form)})
                    (d:form->bool)))
                    (as:(term)list) /\
                    (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {(p:form)})
                    (d:form->bool))
                    ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                     (valmod:num#term->(num->term)->num->term)
                     ((REVERSE:(num#term)list->(num#term)list)
                     ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                      (\(x:num) (a:term). (x:num),(a:term))
                      (xs:(num)list)
                     (as:(term)list)))
                    (v:num->term))
                    (p:form)) [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "v:num->term")),4,7,13,67;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,7,13,68;
        ?(v:num->term).
            (~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)})
               (d:form->bool)) =
               {}) /\
             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              {(p:form)})
             (d:form->bool))
             (v:num->term)) /\
            ~(?(as:(term)list).
                  (LENGTH:(term)list->num) (as:(term)list) =
                  (LENGTH:(num)list->num) (xs:(num)list) /\
                  (ALL:(term->bool)->(term)list->bool)
                  ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool)))
                  (as:(term)list) /\
                  (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)})
                  (d:form->bool))
                  ((ITLIST:(num#term->(num->term)->num->term)->(num#term)list->(num->term)->num->term)
                   (valmod:num#term->(num->term)->num->term)
                   ((REVERSE:(num#term)list->(num#term)list)
                   ((MAP2:(num->term->num#term)->(num)list->(term)list->(num#term)list)
                    (\(x:num) (a:term). (x:num),(a:term))
                    (xs:(num)list)
                   (as:(term)list)))
                  (v:num->term))
                  (p:form)) [69] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "?v:num->term. valuation (canon_of_prop (language {p}) d) v")
  CHOOSE_TAC),4,7,11,12;
        (!(v:num->term).
             ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)})
               (d:form->bool)) =
               {}) /\
             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
             ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              {(p:form)})
             (d:form->bool))
             (v:num->term)
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(p:form)})
                 (d:form->bool))
                 (v:num->term)
                 ((ITLIST:(num->form->form)->(num)list->form->form)
                  (?? :num->form->form)
                  (xs:(num)list)
                 (p:form)))
        ==> (F:bool) [70]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_EXISTS; NOT_FORALL_THM; NOT_IMP]),4,7,69;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "canon_of_prop (language {p}) d")))),4,3,7,70;
      ~(!(v:num->term) (p':form).
            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             {(p:form)})
            (d:form->bool))
            (v:num->term) /\
            (p':form) = (Not:form->form) (p:form)
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                (d:form->bool))
                (v:num->term)
                (p':form)) [71]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
      ~((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(p:form)})
        (d:form->bool) satisfies
        {(Not:form->form) (p:form)}) [72]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),4,3,71;
      ~((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        {(p:form)})
        (d:form->bool) satisfies
        {(Not:form->form) (p:form)})
      ==> (?(p':form).
               (p':form) IN
               {(formsubst:(num->term)->form->form) (i:num->term)
                (q:form) | (q:form) IN {(p:form)} /\
                           (!(x:num).
                                (i:num->term) (x:num) IN
                                (terms:(num#num->bool)->term->bool)
                                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)})))} /\
               (pholds:(form->bool)->form->bool) (d:form->bool)
               (p':form)) [73]
      proof
        assume ~((canon_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})
                 (d:form->bool) satisfies
                 {(Not:form->form) (p:form)}) [74];
        !(q:form).
            (q:form) = (Not:form->form) (p:form)
            ==> (qfree:form->bool) (q:form) [75]
        proof
          let q be form;
          assume (q:form) = (Not:form->form) (p:form) [76];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [QFREE]),4,3,74,76;
        !(q:form).
            (q:form) IN {(Not:form->form) (p:form)}
            ==> (qfree:form->bool) (q:form) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),4,3,74,75;
        (!(q:form).
             (q:form) IN {(Not:form->form) (p:form)}
             ==> (qfree:form->bool) (q:form))
        ==> (?(p':form).
                 (p':form) IN
                 {(formsubst:(num->term)->form->form) (i:num->term)
                  (q:form) | (q:form) IN {(p:form)} /\
                             (!(x:num).
                                  (i:num->term) (x:num) IN
                                  (terms:(num#num->bool)->term->bool)
                                  ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {(p:form)})))} /\
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 (p':form)) [78]
        proof
          assume !(q:form).
                     (q:form) IN {(Not:form->form) (p:form)}
                     ==> (qfree:form->bool) (q:form) [79];
          ~(!(p':form).
                (?(v:num->term).
                     (!(x:num).
                          (v:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (p':form) =
                     (Not:form->form)
                     ((formsubst:(num->term)->form->form) (v:num->term)
                     (p:form)))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    (p':form))
          ==> (?(p':form).
                   (?(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (p':form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form)) /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p':form)) [80]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [el 3 (CONJUNCTS PHOLDS)]),4,3,74,79;
          ~(!(p':form).
                (?(v:num->term).
                     (!(x:num).
                          (v:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (p':form) =
                     (formsubst:(num->term)->form->form) (v:num->term)
                     (p:form) -->
                     (False:form))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    (p':form))
          ==> (?(p':form).
                   (?(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (p':form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form)) /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p':form)) [81]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM Not_DEF]),4,3,74,79,80;
          ~(!(p':form).
                (?(v:num->term).
                     (!(x:num).
                          (v:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (p':form) =
                     (formsubst:(num->term)->form->form) (v:num->term)
                     ((Not:form->form) (p:form)))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    (p':form))
          ==> (?(p':form).
                   (?(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (p':form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form)) /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p':form)) [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Not_DEF; formsubst]),4,3,74,79,81;
          ~(!(p':form).
                (?(v:num->term).
                     (!(x:num).
                          (v:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (?(p'':form).
                          (p'':form) = (Not:form->form) (p:form) /\
                          (p':form) =
                          (formsubst:(num->term)->form->form)
                          (v:num->term)
                          (p'':form)))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    (p':form))
          ==> (?(p':form).
                   (?(i:num->term) (q:form).
                        (q:form) = (p:form) /\
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (p':form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (q:form)) /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p':form)) [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),4,3,74,79,82;
          ~(!(p':form).
                (?(v:num->term) (p'':form).
                     ((!(x:num).
                           (v:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (p'':form) = (Not:form->form) (p:form)) /\
                     (p':form) =
                     (formsubst:(num->term)->form->form) (v:num->term)
                     (p'':form))
                ==> (pholds:(form->bool)->form->bool) (d:form->bool)
                    (p':form))
          ==> (?(p':form).
                   (?(i:num->term) (q:form).
                        ((q:form) = (p:form) /\
                         (!(x:num).
                              (i:num->term) (x:num) IN
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)})))) /\
                        (p':form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (q:form)) /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p':form)) [84]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; GSYM CONJ_ASSOC]),4,3,74,79,83;
          ~((d:form->bool) psatisfies
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p':form) | (!(x:num).
                              (v':num->term) (x:num) IN
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)}))) /\
                         (p':form) IN {(Not:form->form) (p:form)}})
          ==> (?(p':form).
                   (p':form) IN
                   {(formsubst:(num->term)->form->form) (i:num->term)
                    (q:form) | (q:form) IN {(p:form)} /\
                               (!(x:num).
                                    (i:num->term) (x:num) IN
                                    (terms:(num#num->bool)->term->bool)
                                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)})))} /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p':form)) [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [psatisfies; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),4,3,74,79,84;
          ~((!(p':form).
                 (p':form) IN {(Not:form->form) (p:form)}
                 ==> (qfree:form->bool) (p':form)) /\
            (d:form->bool) psatisfies
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p':form) | (!(x:num).
                              (v':num->term) (x:num) IN
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)}))) /\
                         (p':form) IN {(Not:form->form) (p:form)}})
          ==> (?(p':form).
                   (p':form) IN
                   {(formsubst:(num->term)->form->form) (i:num->term)
                    (q:form) | (q:form) IN {(p:form)} /\
                               (!(x:num).
                                    (i:num->term) (x:num) IN
                                    (terms:(num#num->bool)->term->bool)
                                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)})))} /\
                   (pholds:(form->bool)->form->bool) (d:form->bool)
                   (p':form)) [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,74,79,85;
          ?(p':form).
              (p':form) IN
              {(formsubst:(num->term)->form->form) (i:num->term)
               (q:form) | (q:form) IN {(p:form)} /\
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)})))} /\
              (pholds:(form->bool)->form->bool) (d:form->bool)
              (p':form) [87]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP (GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM] PSATISFIES_INSTANCES)))),4,3,74,79,86;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),4,3,74,79,87;
        ?(p':form).
            (p':form) IN
            {(formsubst:(num->term)->form->form) (i:num->term) (q:form) | 
            (q:form) IN {(p:form)} /\
            (!(x:num).
                 (i:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)})))} /\
            (pholds:(form->bool)->form->bool) (d:form->bool) (p':form) [88]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!q. q IN {(Not p)} ==> qfree q") ASSUME_TAC),4,3,74,77,78;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,74,88;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "~((canon_of_prop (language {p}) d) satisfies {(Not p)})")
  ASSUME_TAC),4,3,72,73;
    !(ps:(form)list).
        (!(d:form->bool).
             (pholds:(form->bool)->form->bool) (d:form->bool)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((||):form->form->form)
              (ps:(form)list)
             (False:form)))
        ==> (ALL:(form->bool)->(form)list->bool)
            (\(p':form).
                 ?(i:num->term).
                     (!(x:num).
                          (i:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (p':form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form))
            (ps:(form)list)
        ==> (?(is:(num->term)list).
                 (!(i:num->term) (x:num).
                      (MEM:(num->term)->(num->term)list->bool)
                      (i:num->term)
                      (is:(num->term)list)
                      ==> (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))
                          ((i:num->term) (x:num))) /\
                 (!(d:form->bool).
                      (pholds:(form->bool)->form->bool) (d:form->bool)
                      ((ITLIST:(form->form->form)->(form)list->form->form)
                       ((||):form->form->form)
                       ((MAP:((num->term)->form)->(num->term)list->(form)list)
                        (\(i:num->term).
                             (formsubst:(num->term)->form->form)
                             (i:num->term)
                             (p:form))
                       (is:(num->term)list))
                      (False:form)))) [89]
    proof
      let ps be (form)list;
      assume !(d:form->bool).
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((||):form->form->form)
                  (ps:(form)list)
                 (False:form)) [90];
      assume (ALL:(form->bool)->(form)list->bool)
             (\(p':form).
                  ?(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (p':form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
             (ps:(form)list) [91];
      !(i:num->term) (x:num).
          (MEM:(num->term)->(num->term)list->bool) (i:num->term)
          ((MAP:(form->num->term)->(form)list->(num->term)list)
           (\(q:form).
                @(i:num->term).
                    (!(x:num).
                         (i:num->term) (x:num) IN
                         (terms:(num#num->bool)->term->bool)
                         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         {(p:form)}))) /\
                    (q:form) =
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (p:form))
          (ps:(form)list))
          ==> (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              {(p:form)}))
              ((i:num->term) (x:num)) [92]
      proof
        let i be num->term;
        let x be num;
        (ALL:(form->bool)->(form)list->bool)
        (\(p':form).
             ?(i:num->term).
                 (!(x:num).
                      (i:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))) /\
                 (p':form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form))
        []
        ==> (MEM:(num->term)->(num->term)list->bool) (i:num->term)
            ((MAP:(form->num->term)->(form)list->(num->term)list)
             (\(q:form).
                  @(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (q:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
            [])
        ==> (terms:(num#num->bool)->term->bool)
            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            {(p:form)}))
            ((i:num->term) (x:num)) [93]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ALL; MAP; MEM]),4,3,90;
        !(h:form) (t:(form)list).
            ((ALL:(form->bool)->(form)list->bool)
             (\(p':form).
                  ?(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (p':form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
             (t:(form)list)
             ==> (MEM:(num->term)->(num->term)list->bool) (i:num->term)
                 ((MAP:(form->num->term)->(form)list->(num->term)list)
                  (\(q:form).
                       @(i:num->term).
                           (!(x:num).
                                (i:num->term) (x:num) IN
                                (terms:(num#num->bool)->term->bool)
                                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)}))) /\
                           (q:form) =
                           (formsubst:(num->term)->form->form)
                           (i:num->term)
                           (p:form))
                 (t:(form)list))
             ==> (terms:(num#num->bool)->term->bool)
                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)}))
                 ((i:num->term) (x:num)))
            ==> (ALL:(form->bool)->(form)list->bool)
                (\(p':form).
                     ?(i:num->term).
                         (!(x:num).
                              (i:num->term) (x:num) IN
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)}))) /\
                         (p':form) =
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (p:form))
                ((CONS:form->(form)list->(form)list) (h:form)
                (t:(form)list))
            ==> (MEM:(num->term)->(num->term)list->bool) (i:num->term)
                ((MAP:(form->num->term)->(form)list->(num->term)list)
                 (\(q:form).
                      @(i:num->term).
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)}))) /\
                          (q:form) =
                          (formsubst:(num->term)->form->form)
                          (i:num->term)
                          (p:form))
                ((CONS:form->(form)list->(form)list) (h:form)
                (t:(form)list)))
            ==> (terms:(num#num->bool)->term->bool)
                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)}))
                ((i:num->term) (x:num)) [94]
        proof
          let h be form;
          let t be (form)list;
          assume (ALL:(form->bool)->(form)list->bool)
                 (\(p':form).
                      ?(i:num->term).
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)}))) /\
                          (p':form) =
                          (formsubst:(num->term)->form->form)
                          (i:num->term)
                          (p:form))
                 (t:(form)list)
                 ==> (MEM:(num->term)->(num->term)list->bool)
                     (i:num->term)
                     ((MAP:(form->num->term)->(form)list->(num->term)list)
                      (\(q:form).
                           @(i:num->term).
                               (!(x:num).
                                    (i:num->term) (x:num) IN
                                    (terms:(num#num->bool)->term->bool)
                                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)}))) /\
                               (q:form) =
                               (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (p:form))
                     (t:(form)list))
                 ==> (terms:(num#num->bool)->term->bool)
                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {(p:form)}))
                     ((i:num->term) (x:num)) [95];
          (?(i:num->term).
               (!(x:num).
                    (i:num->term) (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(p:form)}))) /\
               (h:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (p:form)) /\
          (ALL:(form->bool)->(form)list->bool)
          (\(p':form).
               ?(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (p':form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
          (t:(form)list)
          ==> (i:num->term) =
              (@(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (h:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form)) \/
              (MEM:(num->term)->(num->term)list->bool) (i:num->term)
              ((MAP:(form->num->term)->(form)list->(num->term)list)
               (\(q:form).
                    @(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (q:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form))
              (t:(form)list))
          ==> (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              {(p:form)}))
              ((i:num->term) (x:num)) [96]
          proof
            assume (?(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (h:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form)) /\
                   (ALL:(form->bool)->(form)list->bool)
                   (\(p':form).
                        ?(i:num->term).
                            (!(x:num).
                                 (i:num->term) (x:num) IN
                                 (terms:(num#num->bool)->term->bool)
                                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)}))) /\
                            (p':form) =
                            (formsubst:(num->term)->form->form)
                            (i:num->term)
                            (p:form))
                   (t:(form)list) [97];
            (!(x:num).
                 (@(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (h:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
                 (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(p:form)}))) /\
            (h:form) =
            (formsubst:(num->term)->form->form)
            (@(i:num->term).
                 (!(x:num).
                      (i:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))) /\
                 (h:form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form))
            (p:form)
            ==> (i:num->term) =
                (@(i:num->term).
                     (!(x:num).
                          (i:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (h:form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form))
            ==> (terms:(num#num->bool)->term->bool)
                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)}))
                ((i:num->term) (x:num)) [98]
            proof
              assume (!(x:num).
                          (@(i:num->term).
                               (!(x:num).
                                    (i:num->term) (x:num) IN
                                    (terms:(num#num->bool)->term->bool)
                                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)}))) /\
                               (h:form) =
                               (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (p:form))
                          (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (h:form) =
                     (formsubst:(num->term)->form->form)
                     (@(i:num->term).
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)}))) /\
                          (h:form) =
                          (formsubst:(num->term)->form->form)
                          (i:num->term)
                          (p:form))
                     (p:form) [99];
              (!(x:num).
                   (terms:(num#num->bool)->term->bool)
                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)}))
                   ((@(i:num->term).
                         (!(x:num).
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)}))
                              ((i:num->term) (x:num))) /\
                         (h:form) =
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (p:form))
                   (x:num))) /\
              (h:form) =
              (formsubst:(num->term)->form->form)
              (@(i:num->term).
                   (!(x:num).
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))
                        ((i:num->term) (x:num))) /\
                   (h:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
              (p:form)
              ==> (?(i:num->term).
                       (!(x:num).
                            (terms:(num#num->bool)->term->bool)
                            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)}))
                            ((i:num->term) (x:num))) /\
                       (h:form) =
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (p:form)) /\
                  (ALL:(form->bool)->(form)list->bool)
                  (\(p':form).
                       ?(i:num->term).
                           (!(x:num).
                                (terms:(num#num->bool)->term->bool)
                                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)}))
                                ((i:num->term) (x:num))) /\
                           (p':form) =
                           (formsubst:(num->term)->form->form)
                           (i:num->term)
                           (p:form))
                  (t:(form)list)
              ==> ((ALL:(form->bool)->(form)list->bool)
                   (\(p':form).
                        ?(i:num->term).
                            (!(x:num).
                                 (terms:(num#num->bool)->term->bool)
                                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)}))
                                 ((i:num->term) (x:num))) /\
                            (p':form) =
                            (formsubst:(num->term)->form->form)
                            (i:num->term)
                            (p:form))
                   (t:(form)list)
                   ==> (MEM:(num->term)->(num->term)list->bool)
                       (i:num->term)
                       ((MAP:(form->num->term)->(form)list->(num->term)list)
                        (\(q:form).
                             @(i:num->term).
                                 (!(x:num).
                                      (terms:(num#num->bool)->term->bool)
                                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                      {(p:form)}))
                                      ((i:num->term) (x:num))) /\
                                 (q:form) =
                                 (formsubst:(num->term)->form->form)
                                 (i:num->term)
                                 (p:form))
                       (t:(form)list))
                   ==> (terms:(num#num->bool)->term->bool)
                       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)}))
                       ((i:num->term) (x:num)))
              ==> (terms:(num#num->bool)->term->bool)
                  ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(p:form)}))
                  ((@(i:num->term).
                        (!(x:num).
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))
                             ((i:num->term) (x:num))) /\
                        (h:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form))
                  (x:num)) [100]
              proof
                assume (!(x:num).
                            (terms:(num#num->bool)->term->bool)
                            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)}))
                            ((@(i:num->term).
                                  (!(x:num).
                                       (terms:(num#num->bool)->term->bool)
                                       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                       {(p:form)}))
                                       ((i:num->term) (x:num))) /\
                                  (h:form) =
                                  (formsubst:(num->term)->form->form)
                                  (i:num->term)
                                  (p:form))
                            (x:num))) /\
                       (h:form) =
                       (formsubst:(num->term)->form->form)
                       (@(i:num->term).
                            (!(x:num).
                                 (terms:(num#num->bool)->term->bool)
                                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)}))
                                 ((i:num->term) (x:num))) /\
                            (h:form) =
                            (formsubst:(num->term)->form->form)
                            (i:num->term)
                            (p:form))
                       (p:form) [101];
                assume (?(i:num->term).
                            (!(x:num).
                                 (terms:(num#num->bool)->term->bool)
                                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)}))
                                 ((i:num->term) (x:num))) /\
                            (h:form) =
                            (formsubst:(num->term)->form->form)
                            (i:num->term)
                            (p:form)) /\
                       (ALL:(form->bool)->(form)list->bool)
                       (\(p':form).
                            ?(i:num->term).
                                (!(x:num).
                                     (terms:(num#num->bool)->term->bool)
                                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     {(p:form)}))
                                     ((i:num->term) (x:num))) /\
                                (p':form) =
                                (formsubst:(num->term)->form->form)
                                (i:num->term)
                                (p:form))
                       (t:(form)list) [102];
                assume (ALL:(form->bool)->(form)list->bool)
                       (\(p':form).
                            ?(i:num->term).
                                (!(x:num).
                                     (terms:(num#num->bool)->term->bool)
                                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     {(p:form)}))
                                     ((i:num->term) (x:num))) /\
                                (p':form) =
                                (formsubst:(num->term)->form->form)
                                (i:num->term)
                                (p:form))
                       (t:(form)list)
                       ==> (MEM:(num->term)->(num->term)list->bool)
                           (i:num->term)
                           ((MAP:(form->num->term)->(form)list->(num->term)list)
                            (\(q:form).
                                 @(i:num->term).
                                     (!(x:num).
                                          (terms:(num#num->bool)->term->bool)
                                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                          {(p:form)}))
                                          ((i:num->term) (x:num))) /\
                                     (q:form) =
                                     (formsubst:(num->term)->form->form)
                                     (i:num->term)
                                     (p:form))
                           (t:(form)list))
                       ==> (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))
                           ((i:num->term) (x:num)) [103];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM ((o) ((o) MATCH_ACCEPT_TAC CONJUNCT1) SPEC_ALL)),4,3,90,103,102,101;
              (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              {(p:form)}))
              ((@(i:num->term).
                    (!(x:num).
                         (terms:(num#num->bool)->term->bool)
                         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         {(p:form)}))
                         ((i:num->term) (x:num))) /\
                    (h:form) =
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (p:form))
              (x:num)) [104]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),4,3,90,95,97,99,100;
              (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              {(p:form)}))
              ((@(i:num->term).
                    (!(x:num).
                         (i:num->term) (x:num) IN
                         (terms:(num#num->bool)->term->bool)
                         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         {(p:form)}))) /\
                    (h:form) =
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (p:form))
              (x:num)) [105]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),4,3,90,95,97,99,104;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,90,95,97,99,105;
            (i:num->term) =
            (@(i:num->term).
                 (!(x:num).
                      (i:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))) /\
                 (h:form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form))
            ==> (terms:(num#num->bool)->term->bool)
                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)}))
                ((i:num->term) (x:num)) [106]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) ASSUME_TAC SELECT_RULE) CONJUNCT1)),4,3,90,95,97,98;
            (ALL:(form->bool)->(form)list->bool)
            (\(p':form).
                 ?(i:num->term).
                     (!(x:num).
                          (i:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (p':form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form))
            (t:(form)list) [107]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,90,95,97;
            (MEM:(num->term)->(num->term)list->bool) (i:num->term)
            ((MAP:(form->num->term)->(form)list->(num->term)list)
             (\(q:form).
                  @(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (q:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
            (t:(form)list))
            ==> (terms:(num#num->bool)->term->bool)
                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)}))
                ((i:num->term) (x:num)) [108]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,90,95,97,107;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),4,3,90,95,97,106,108;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL; MAP; MEM]),4,3,90,95,96;
        !(ps:(form)list).
            (ALL:(form->bool)->(form)list->bool)
            (\(p':form).
                 ?(i:num->term).
                     (!(x:num).
                          (i:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (p':form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form))
            (ps:(form)list)
            ==> (MEM:(num->term)->(num->term)list->bool) (i:num->term)
                ((MAP:(form->num->term)->(form)list->(num->term)list)
                 (\(q:form).
                      @(i:num->term).
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)}))) /\
                          (q:form) =
                          (formsubst:(num->term)->form->form)
                          (i:num->term)
                          (p:form))
                (ps:(form)list))
            ==> (terms:(num#num->bool)->term->bool)
                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(p:form)}))
                ((i:num->term) (x:num)) [109]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,90,93,94;
        (ALL:(form->bool)->(form)list->bool)
        (\(p':form).
             ?(i:num->term).
                 (!(x:num).
                      (i:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))) /\
                 (p':form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form))
        (ps:(form)list)
        ==> (MEM:(num->term)->(num->term)list->bool) (i:num->term)
            ((MAP:(form->num->term)->(form)list->(num->term)list)
             (\(q:form).
                  @(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (q:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
            (ps:(form)list))
        ==> (terms:(num#num->bool)->term->bool)
            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            {(p:form)}))
            ((i:num->term) (x:num)) [110]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "ps:form list"), (parse_term "ps:form list"))),4,3,90,109;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) UNDISCH_TAC (check ((o) ((=) (parse_term "ps:form list")) rand)))
     concl)),4,3,91,90,110;
      !(d:form->bool).
          (pholds:(form->bool)->form->bool) (d:form->bool)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((||):form->form->form)
           ((MAP:(form->form)->(form)list->(form)list)
            (\(x:form).
                 (formsubst:(num->term)->form->form)
                 (@(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (x:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
                 (p:form))
           (ps:(form)list))
          (False:form)) [111]
      proof
        let d be form->bool;
        (ALL:(form->bool)->(form)list->bool)
        (\(p':form).
             ?(i:num->term).
                 (!(x:num).
                      (i:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))) /\
                 (p':form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form))
        []
        ==> (ALL:(form->bool)->(form)list->bool)
            (\(x:form).
                 (x:form) =
                 (\(x:form).
                      (formsubst:(num->term)->form->form)
                      (@(i:num->term).
                           (!(x:num).
                                (i:num->term) (x:num) IN
                                (terms:(num#num->bool)->term->bool)
                                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)}))) /\
                           (x:form) =
                           (formsubst:(num->term)->form->form)
                           (i:num->term)
                           (p:form))
                      (p:form))
                 (x:form))
            [] [112]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ALL; MAP; MEM])),4,3,90;
        !(h:form) (t:(form)list).
            ((ALL:(form->bool)->(form)list->bool)
             (\(p':form).
                  ?(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (p':form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
             (t:(form)list)
             ==> (ALL:(form->bool)->(form)list->bool)
                 (\(x:form).
                      (x:form) =
                      (\(x:form).
                           (formsubst:(num->term)->form->form)
                           (@(i:num->term).
                                (!(x:num).
                                     (i:num->term) (x:num) IN
                                     (terms:(num#num->bool)->term->bool)
                                     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                     {(p:form)}))) /\
                                (x:form) =
                                (formsubst:(num->term)->form->form)
                                (i:num->term)
                                (p:form))
                           (p:form))
                      (x:form))
                 (t:(form)list))
            ==> (ALL:(form->bool)->(form)list->bool)
                (\(p':form).
                     ?(i:num->term).
                         (!(x:num).
                              (i:num->term) (x:num) IN
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)}))) /\
                         (p':form) =
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (p:form))
                ((CONS:form->(form)list->(form)list) (h:form)
                (t:(form)list))
            ==> (ALL:(form->bool)->(form)list->bool)
                (\(x:form).
                     (x:form) =
                     (\(x:form).
                          (formsubst:(num->term)->form->form)
                          (@(i:num->term).
                               (!(x:num).
                                    (i:num->term) (x:num) IN
                                    (terms:(num#num->bool)->term->bool)
                                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)}))) /\
                               (x:form) =
                               (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (p:form))
                          (p:form))
                     (x:form))
                ((CONS:form->(form)list->(form)list) (h:form)
                (t:(form)list)) [113]
        proof
          let h be form;
          let t be (form)list;
          assume (ALL:(form->bool)->(form)list->bool)
                 (\(p':form).
                      ?(i:num->term).
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)}))) /\
                          (p':form) =
                          (formsubst:(num->term)->form->form)
                          (i:num->term)
                          (p:form))
                 (t:(form)list)
                 ==> (ALL:(form->bool)->(form)list->bool)
                     (\(x:form).
                          (x:form) =
                          (\(x:form).
                               (formsubst:(num->term)->form->form)
                               (@(i:num->term).
                                    (!(x:num).
                                         (i:num->term) (x:num) IN
                                         (terms:(num#num->bool)->term->bool)
                                         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                         {(p:form)}))) /\
                                    (x:form) =
                                    (formsubst:(num->term)->form->form)
                                    (i:num->term)
                                    (p:form))
                               (p:form))
                          (x:form))
                     (t:(form)list) [114];
          (ALL:(form->bool)->(form)list->bool)
          (\(p':form).
               ?(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (p':form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
          (t:(form)list)
          ==> (!(x:num).
                   (@(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (h:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form))
                   (x:num) IN
                   (terms:(num#num->bool)->term->bool)
                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)}))) /\
              (h:form) =
              (formsubst:(num->term)->form->form)
              (@(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (h:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
              (p:form)
          ==> (h:form) =
              (formsubst:(num->term)->form->form)
              (@(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (h:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
              (p:form) /\
              (ALL:(form->bool)->(form)list->bool)
              (\(x:form).
                   (x:form) =
                   (formsubst:(num->term)->form->form)
                   (@(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (x:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form))
                   (p:form))
              (t:(form)list) [115]
          proof
            assume (ALL:(form->bool)->(form)list->bool)
                   (\(p':form).
                        ?(i:num->term).
                            (!(x:num).
                                 (i:num->term) (x:num) IN
                                 (terms:(num#num->bool)->term->bool)
                                 ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                 {(p:form)}))) /\
                            (p':form) =
                            (formsubst:(num->term)->form->form)
                            (i:num->term)
                            (p:form))
                   (t:(form)list) [116];
            assume (!(x:num).
                        (@(i:num->term).
                             (!(x:num).
                                  (i:num->term) (x:num) IN
                                  (terms:(num#num->bool)->term->bool)
                                  ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                  {(p:form)}))) /\
                             (h:form) =
                             (formsubst:(num->term)->form->form)
                             (i:num->term)
                             (p:form))
                        (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (h:form) =
                   (formsubst:(num->term)->form->form)
                   (@(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (h:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form))
                   (p:form) [117];
            (h:form) =
            (formsubst:(num->term)->form->form)
            (@(i:num->term).
                 (!(x:num).
                      (i:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))) /\
                 (h:form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form))
            (p:form) [118]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM ((o) MATCH_ACCEPT_TAC CONJUNCT2))),4,3,90,114,117,116;
            !(r:form).
                (MEM:form->(form)list->bool) (r:form) (t:(form)list) /\
                (\(p':form).
                     ?(i:num->term).
                         (!(x:num).
                              (i:num->term) (x:num) IN
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)}))) /\
                         (p':form) =
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (p:form))
                (r:form)
                ==> (\(x:form).
                         (x:form) =
                         (formsubst:(num->term)->form->form)
                         (@(i:num->term).
                              (!(x:num).
                                   (i:num->term) (x:num) IN
                                   (terms:(num#num->bool)->term->bool)
                                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(p:form)}))) /\
                              (x:form) =
                              (formsubst:(num->term)->form->form)
                              (i:num->term)
                              (p:form))
                         (p:form))
                    (r:form) [119]
            proof
              let r be form;
              (!(x:num).
                   (@(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (r:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form))
                   (x:num) IN
                   (terms:(num#num->bool)->term->bool)
                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   {(p:form)}))) /\
              (r:form) =
              (formsubst:(num->term)->form->form)
              (@(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (r:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
              (p:form)
              ==> (r:form) =
                  (formsubst:(num->term)->form->form)
                  (@(i:num->term).
                       (!(x:num).
                            (i:num->term) (x:num) IN
                            (terms:(num#num->bool)->term->bool)
                            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)}))) /\
                       (r:form) =
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (p:form))
                  (p:form) [120]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (DISCH_THEN ((o) ACCEPT_TAC CONJUNCT2))),4,3,90,114,117,116;
              (MEM:form->(form)list->bool) (r:form) (t:(form)list) /\
              (?(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (r:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
              ==> (r:form) =
                  (formsubst:(num->term)->form->form)
                  (@(i:num->term).
                       (!(x:num).
                            (i:num->term) (x:num) IN
                            (terms:(num#num->bool)->term->bool)
                            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)}))) /\
                       (r:form) =
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (p:form))
                  (p:form) [121]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC SELECT_RULE) CONJUNCT2))),4,3,90,114,117,116,120;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,3,90,114,117,116,121;
            !(x:form).
                (MEM:form->(form)list->bool) (x:form) (t:(form)list) /\
                (\(p':form).
                     ?(i:num->term).
                         (!(x:num).
                              (i:num->term) (x:num) IN
                              (terms:(num#num->bool)->term->bool)
                              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                              {(p:form)}))) /\
                         (p':form) =
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (p:form))
                (x:form)
                ==> (\(x:form).
                         (x:form) =
                         (formsubst:(num->term)->form->form)
                         (@(i:num->term).
                              (!(x:num).
                                   (i:num->term) (x:num) IN
                                   (terms:(num#num->bool)->term->bool)
                                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                   {(p:form)}))) /\
                              (x:form) =
                              (formsubst:(num->term)->form->form)
                              (i:num->term)
                              (p:form))
                         (p:form))
                    (x:form) [122]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:form"))),4,3,90,114,117,116,119;
            ?(P:form->bool).
                (!(x:form).
                     (MEM:form->(form)list->bool) (x:form)
                     (t:(form)list) /\
                     (P:form->bool) (x:form)
                     ==> (\(x:form).
                              (x:form) =
                              (formsubst:(num->term)->form->form)
                              (@(i:num->term).
                                   (!(x:num).
                                        (i:num->term) (x:num) IN
                                        (terms:(num#num->bool)->term->bool)
                                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                        {(p:form)}))) /\
                                   (x:form) =
                                   (formsubst:(num->term)->form->form)
                                   (i:num->term)
                                   (p:form))
                              (p:form))
                         (x:form)) /\
                (ALL:(form->bool)->(form)list->bool) (P:form->bool)
                (t:(form)list) [123] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     thenl_ (then_ (EXISTS_TAC (lhand (concl th))) CONJ_TAC)
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]))),4,3,90,114,117,116,122;
            (ALL:(form->bool)->(form)list->bool)
            (\(x:form).
                 (x:form) =
                 (formsubst:(num->term)->form->form)
                 (@(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (x:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
                 (p:form))
            (t:(form)list) [124]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP)),4,3,90,114,117,116,123;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),4,3,90,114,117,116,118,124;
          (?(i:num->term).
               (!(x:num).
                    (i:num->term) (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    {(p:form)}))) /\
               (h:form) =
               (formsubst:(num->term)->form->form) (i:num->term)
               (p:form)) /\
          (ALL:(form->bool)->(form)list->bool)
          (\(p':form).
               ?(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (p':form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
          (t:(form)list)
          ==> (h:form) =
              (formsubst:(num->term)->form->form)
              (@(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (h:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
              (p:form) /\
              (ALL:(form->bool)->(form)list->bool)
              (\(x:form).
                   (x:form) =
                   (formsubst:(num->term)->form->form)
                   (@(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (x:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form))
                   (p:form))
              (t:(form)list) [125]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SELECT_RULE) ASSUME_TAC))),4,3,90,114,115;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL; MAP; MEM])),4,3,90,114,125;
        !(ps:(form)list).
            (ALL:(form->bool)->(form)list->bool)
            (\(p':form).
                 ?(i:num->term).
                     (!(x:num).
                          (i:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (p':form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form))
            (ps:(form)list)
            ==> (ALL:(form->bool)->(form)list->bool)
                (\(x:form).
                     (x:form) =
                     (\(x:form).
                          (formsubst:(num->term)->form->form)
                          (@(i:num->term).
                               (!(x:num).
                                    (i:num->term) (x:num) IN
                                    (terms:(num#num->bool)->term->bool)
                                    ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                    {(p:form)}))) /\
                               (x:form) =
                               (formsubst:(num->term)->form->form)
                               (i:num->term)
                               (p:form))
                          (p:form))
                     (x:form))
                (ps:(form)list) [126]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC)),4,3,90,112,113;
        (ALL:(form->bool)->(form)list->bool)
        (\(p':form).
             ?(i:num->term).
                 (!(x:num).
                      (i:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))) /\
                 (p':form) =
                 (formsubst:(num->term)->form->form) (i:num->term)
                 (p:form))
        (ps:(form)list)
        ==> (ALL:(form->bool)->(form)list->bool)
            (\(x:form).
                 (x:form) =
                 (\(x:form).
                      (formsubst:(num->term)->form->form)
                      (@(i:num->term).
                           (!(x:num).
                                (i:num->term) (x:num) IN
                                (terms:(num#num->bool)->term->bool)
                                ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                {(p:form)}))) /\
                           (x:form) =
                           (formsubst:(num->term)->form->form)
                           (i:num->term)
                           (p:form))
                      (p:form))
                 (x:form))
            (ps:(form)list) [127]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "ps:form list"), (parse_term "ps:form list")))),4,3,90,126;
        (ALL:(form->bool)->(form)list->bool)
        (\(x:form).
             (x:form) =
             (\(x:form).
                  (formsubst:(num->term)->form->form)
                  (@(i:num->term).
                       (!(x:num).
                            (i:num->term) (x:num) IN
                            (terms:(num#num->bool)->term->bool)
                            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)}))) /\
                       (x:form) =
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (p:form))
                  (p:form))
             (x:form))
        (ps:(form)list) [128] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) UNDISCH_TAC (check ((o) ((=) (parse_term "ps:form list")) rand)))
     concl))),4,3,91,90,127;
        (ps:(form)list) =
        (MAP:(form->form)->(form)list->(form)list)
        (\(x:form).
             (formsubst:(num->term)->form->form)
             (@(i:num->term).
                  (!(x:num).
                       (i:num->term) (x:num) IN
                       (terms:(num#num->bool)->term->bool)
                       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)}))) /\
                  (x:form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (p:form))
             (p:form))
        (ps:(form)list) [129]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (GSYM MAP_EQ_DEGEN)),4,3,91,90,128;
        (ITLIST:(form->form->form)->(form)list->form->form)
        ((||):form->form->form)
        (ps:(form)list) =
        (ITLIST:(form->form->form)->(form)list->form->form)
        ((||):form->form->form)
        ((MAP:(form->form)->(form)list->(form)list)
         (\(x:form).
              (formsubst:(num->term)->form->form)
              (@(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (x:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
              (p:form))
        (ps:(form)list)) [130]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,91,90,129;
        (ITLIST:(form->form->form)->(form)list->form->form)
        ((||):form->form->form)
        (ps:(form)list)
        (False:form) =
        (ITLIST:(form->form->form)->(form)list->form->form)
        ((||):form->form->form)
        ((MAP:(form->form)->(form)list->(form)list)
         (\(x:form).
              (formsubst:(num->term)->form->form)
              (@(i:num->term).
                   (!(x:num).
                        (i:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        {(p:form)}))) /\
                   (x:form) =
                   (formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))
              (p:form))
        (ps:(form)list))
        (False:form) [131]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),4,3,91,90,130;
        (pholds:(form->bool)->form->bool) (d:form->bool)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((||):form->form->form)
         (ps:(form)list)
        (False:form)) =
        (pholds:(form->bool)->form->bool) (d:form->bool)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((||):form->form->form)
         ((MAP:(form->form)->(form)list->(form)list)
          (\(x:form).
               (formsubst:(num->term)->form->form)
               (@(i:num->term).
                    (!(x:num).
                         (i:num->term) (x:num) IN
                         (terms:(num#num->bool)->term->bool)
                         ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         {(p:form)}))) /\
                    (x:form) =
                    (formsubst:(num->term)->form->form) (i:num->term)
                    (p:form))
               (p:form))
         (ps:(form)list))
        (False:form)) [132]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,91,90,131;
        (pholds:(form->bool)->form->bool) (d:form->bool)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((||):form->form->form)
         (ps:(form)list)
        (False:form))
        ==> (pholds:(form->bool)->form->bool) (d:form->bool)
            ((ITLIST:(form->form->form)->(form)list->form->form)
             ((||):form->form->form)
             ((MAP:(form->form)->(form)list->(form)list)
              (\(x:form).
                   (formsubst:(num->term)->form->form)
                   (@(i:num->term).
                        (!(x:num).
                             (i:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                             {(p:form)}))) /\
                        (x:form) =
                        (formsubst:(num->term)->form->form)
                        (i:num->term)
                        (p:form))
                   (p:form))
             (ps:(form)list))
            (False:form)) [133]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,91,90,132;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "d:form->bool")))),4,3,91,90,133;
      (!(i:num->term) (x:num).
           (MEM:(num->term)->(num->term)list->bool) (i:num->term)
           ((MAP:(form->num->term)->(form)list->(num->term)list)
            (\(q:form).
                 @(i:num->term).
                     (!(x:num).
                          (i:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (q:form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form))
           (ps:(form)list))
           ==> (terms:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(p:form)}))
               ((i:num->term) (x:num))) /\
      (!(d:form->bool).
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((||):form->form->form)
            ((MAP:(form->form)->(form)list->(form)list)
             (\(x:form).
                  (formsubst:(num->term)->form->form)
                  (@(i:num->term).
                       (!(x:num).
                            (i:num->term) (x:num) IN
                            (terms:(num#num->bool)->term->bool)
                            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                            {(p:form)}))) /\
                       (x:form) =
                       (formsubst:(num->term)->form->form)
                       (i:num->term)
                       (p:form))
                  (p:form))
            (ps:(form)list))
           (False:form))) [134]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,91,90,92,111;
      (!(i:num->term) (x:num).
           (MEM:(num->term)->(num->term)list->bool) (i:num->term)
           ((MAP:(form->num->term)->(form)list->(num->term)list)
            (\(q:form).
                 @(i:num->term).
                     (!(x:num).
                          (i:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                          {(p:form)}))) /\
                     (q:form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form))
           (ps:(form)list))
           ==> (terms:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               {(p:form)}))
               ((i:num->term) (x:num))) /\
      (!(d:form->bool).
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((||):form->form->form)
            ((MAP:((num->term)->form)->(num->term)list->(form)list)
             (\(i:num->term).
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (p:form))
            ((MAP:(form->num->term)->(form)list->(num->term)list)
             (\(q:form).
                  @(i:num->term).
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                           {(p:form)}))) /\
                      (q:form) =
                      (formsubst:(num->term)->form->form) (i:num->term)
                      (p:form))
            (ps:(form)list)))
           (False:form))) [135]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o; o_DEF]),4,3,91,90,134;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "MAP (\\q. @i. (!x. i x IN terms (FST (language {p}))) /\\\n                             (q = formsubst i p)) ps")),4,3,91,90,135;
    (?(ps:(form)list).
         (ALL:(form->bool)->(form)list->bool)
         (\(p':form).
              ?(i:num->term).
                  (!(x:num).
                       (i:num->term) (x:num) IN
                       (terms:(num#num->bool)->term->bool)
                       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)}))) /\
                  (p':form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (p:form))
         (ps:(form)list) /\
         (!(d:form->bool).
              (pholds:(form->bool)->form->bool) (d:form->bool)
              ((ITLIST:(form->form->form)->(form)list->form->form)
               ((||):form->form->form)
               (ps:(form)list)
              (False:form))))
    ==> (?(is:(num->term)list).
             (!(i:num->term) (x:num).
                  (MEM:(num->term)->(num->term)list->bool)
                  (i:num->term)
                  (is:(num->term)list)
                  ==> (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))
                      ((i:num->term) (x:num))) /\
             (!(d:form->bool).
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  ((ITLIST:(form->form->form)->(form)list->form->form)
                   ((||):form->form->form)
                   ((MAP:((num->term)->form)->(num->term)list->(form)list)
                    (\(i:num->term).
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (p:form))
                   (is:(num->term)list))
                  (False:form)))) [136]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ps:form list") STRIP_ASSUME_TAC)),4,3,89;
    (?(ps:(form)list).
         (ALL:(form->bool)->(form)list->bool)
         (\(p':form).
              ?(i:num->term) (q:form).
                  (q:form) = (p:form) /\
                  (!(x:num).
                       (i:num->term) (x:num) IN
                       (terms:(num#num->bool)->term->bool)
                       ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       {(p:form)}))) /\
                  (p':form) =
                  (formsubst:(num->term)->form->form) (i:num->term)
                  (q:form))
         (ps:(form)list) /\
         (!(d:form->bool).
              (pholds:(form->bool)->form->bool) (d:form->bool)
              ((ITLIST:(form->form->form)->(form)list->form->form)
               ((||):form->form->form)
               (ps:(form)list)
              (False:form))))
    ==> (?(is:(num->term)list).
             (!(i:num->term) (x:num).
                  (MEM:(num->term)->(num->term)list->bool)
                  (i:num->term)
                  (is:(num->term)list)
                  ==> (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))
                      ((i:num->term) (x:num))) /\
             (!(d:form->bool).
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  ((ITLIST:(form->form->form)->(form)list->form->form)
                   ((||):form->form->form)
                   ((MAP:((num->term)->form)->(num->term)list->(form)list)
                    (\(i:num->term).
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (p:form))
                   (is:(num->term)list))
                  (False:form)))) [137]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),4,3,136;
    (?(ps:(form)list).
         (ALL:(form->bool)->(form)list->bool)
         (\(p':form).
              (p':form) IN
              {(formsubst:(num->term)->form->form) (i:num->term)
               (q:form) | (q:form) IN {(p:form)} /\
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               {(p:form)})))})
         (ps:(form)list) /\
         (!(d:form->bool).
              (pholds:(form->bool)->form->bool) (d:form->bool)
              ((ITLIST:(form->form->form)->(form)list->form->form)
               ((||):form->form->form)
               (ps:(form)list)
              (False:form))))
    ==> (?(is:(num->term)list).
             (!(i:num->term) (x:num).
                  (MEM:(num->term)->(num->term)list->bool)
                  (i:num->term)
                  (is:(num->term)list)
                  ==> (terms:(num#num->bool)->term->bool)
                      ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                      {(p:form)}))
                      ((i:num->term) (x:num))) /\
             (!(d:form->bool).
                  (pholds:(form->bool)->form->bool) (d:form->bool)
                  ((ITLIST:(form->form->form)->(form)list->form->form)
                   ((||):form->form->form)
                   ((MAP:((num->term)->form)->(num->term)list->(form)list)
                    (\(i:num->term).
                         (formsubst:(num->term)->form->form)
                         (i:num->term)
                         (p:form))
                   (is:(num->term)list))
                  (False:form)))) [138]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM; GSYM CONJ_ASSOC]),4,3,137;
    ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      (((!) :((form->bool)->bool)->bool)
       (\(d :form->bool).
        (((?) :(form->bool)->bool)
         (\(p' :form).
          ((((/\) :bool->bool->bool)
            ((((IN) :form->(form->bool)->bool) (p' :form))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (q :form))
                        ((((INSERT) :form->(form->bool)->form->bool)
                          (p :form)) (EMPTY :form->bool))))
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((IN) :term->(term->bool)->bool)
                          ((i :num->term) (x :num)))
                         ((terms :(num#num->bool)->term->bool)
                          ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                            ((((INSERT) :form->(form->bool)->form->bool)
                              (p :form)) (EMPTY :form->bool))))))))))
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (q :form)))))))))))
           (((pholds :(form->bool)->form->bool) (d :form->bool))
            (p' :form))))))))
     (((?) :((form)list->bool)->bool)
      (\(ps :(form)list).
       ((((/\) :bool->bool->bool)
         (((ALL :(form->bool)->(form)list->bool)
           (\(p' :form).
            ((((IN) :form->(form->bool)->bool) (p' :form))
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (q :form))
                        ((((INSERT) :form->(form->bool)->form->bool)
                          (p :form)) (EMPTY :form->bool))))
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((IN) :term->(term->bool)->bool)
                          ((i :num->term) (x :num)))
                         ((terms :(num#num->bool)->term->bool)
                          ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
                           ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                            ((((INSERT) :form->(form->bool)->form->bool)
                              (p :form)) (EMPTY :form->bool))))))))))
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (q :form))))))))))))
          (ps :(form)list)))
        (((!) :((form->bool)->bool)->bool)
         (\(d :form->bool).
          (((pholds :(form->bool)->form->bool) (d :form->bool))
           ((((ITLIST :(form->form->form)->(form)list->form->form)
              ((||) :form->form->form)) (ps :(form)list))
            (False :form))))))))))
    (((?) :((num->term)list->bool)->bool)
    (\(is :(num->term)list).
     ((((/\) :bool->bool->bool)
       (((!) :((num->term)->bool)->bool)
        (\(i :num->term).
         (((!) :(num->bool)->bool)
          (\(x :num).
           ((((==>) :bool->bool->bool)
             (((MEM :(num->term)->(num->term)list->bool)
               (i :num->term)) (is :(num->term)list)))
            (((terms :(num#num->bool)->term->bool)
              ((FST :(num#num->bool)#(num#num->bool)->num#num->bool)
               ((language :(form->bool)->(num#num->bool)#(num#num->bool))
                ((((INSERT) :form->(form->bool)->form->bool) (p :form))
                 (EMPTY :form->bool))))) ((i :num->term) (x :num)))))))))
      (((!) :((form->bool)->bool)->bool)
       (\(d :form->bool).
        (((pholds :(form->bool)->form->bool) (d :form->bool))
         ((((ITLIST :(form->form->form)->(form)list->form->form)
            ((||) :form->form->form))
           (((MAP :((num->term)->form)->(num->term)list->(form)list)
             (\(i :num->term).
              (((formsubst :(num->term)->form->form) (i :num->term))
               (p :form)))) (is :(num->term)list))) (False :form))))))))) [139] by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),4,3,5,138;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPEC
     (parse_term
        "{formsubst i q | q IN {p} /\\\n                                (!x. i x IN terms(FST(language {p})))}")
     COMPACT_DISJ)),4,3,139;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

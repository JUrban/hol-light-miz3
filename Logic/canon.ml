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
forall t. t IN terms (FST L) ==> functions_term t SUBSET FST L
proof
  forall f l.
      f,LENGTH l IN FST L /\ ALL (\t. functions_term t SUBSET FST L) l
      ==> (f,LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
          FST L [sufficient3]
  proof
    let f be num;
    let l be (term)list;
    assume f,LENGTH l IN FST L /\ ALL (\t. functions_term t SUBSET FST L) l [hyp];
    ALL (\x. x SUBSET FST L) (MAP functions_term l) [sufficient6] by ASM_REWRITE_TAC [ALL_MAP; o_DEF], hyp;
    LIST_UNION (MAP functions_term l) SUBSET FST L [sufficient5] by exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"a SUBSET s /\\\\ b SUBSET s ==> (a UNION b) SUBSET s\"),\n      (SET_TAC [])) in\nlet lemma2 =\n  prove\n    ((parse_term \"!l. ALL (\\\\x. x SUBSET s) l ==> LIST_UNION l SUBSET s\"),\n      (then_\n         (then_\n            (then_\n               (then_ LIST_INDUCT_TAC\n                  (REWRITE_TAC [ALL; LIST_UNION; EMPTY_SUBSET]))\n               (REPEAT STRIP_TAC)) (MATCH_MP_TAC lemma0)) (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma2", hyp, sufficient6;
    f,LENGTH l IN FST L /\ LIST_UNION (MAP functions_term l) SUBSET FST L [sufficient4] by ASM_REWRITE_TAC [], hyp, sufficient5;
  qed by exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"a IN s /\\\\ b SUBSET s ==> (a INSERT b) SUBSET s\"),\n      (SET_TAC [])) in\nMATCH_MP_TAC lemma1", hyp, sufficient4;
  (forall x. functions_term (V x) SUBSET FST L) /\
  (forall f l.
       f,LENGTH l IN FST L /\ ALL (\t. functions_term t SUBSET FST L) l
       ==> functions_term (Fn f l) SUBSET FST L) [sufficient2] by REWRITE_TAC [functions_term; EMPTY_SUBSET], sufficient3;
  forall t. terms (FST L) t ==> functions_term t SUBSET FST L [sufficient] by MATCH_MP_TAC terms_INDUCT, sufficient2;
qed by REWRITE_TAC [IN], sufficient;
|miz}));;

let FINITE_SUBSET_INSTANCE = Miz3_inline.prove
 (`!t'. FINITE(t')
        ==> t' SUBSET { formsubst v p | P(v) /\ p IN s}
            ==> ?t. FINITE(t) /\ t SUBSET s /\
                    t' SUBSET {formsubst v p | P(v) /\ p IN t}`,
  ("@binding:Logic/canon.ml:34:4:FINITE_SUBSET_INSTANCE:0", {miz|parameter s be form->bool;
parameter P be (num->term)->bool;
!t'. (FINITE t'
==> t' SUBSET {formsubst v' p | P v' /\ p IN s}
==> (exists t.
         FINITE t /\
         t SUBSET s /\
         t' SUBSET {formsubst v' p | P v' /\ p IN t}))
proof
  ({} SUBSET {formsubst v' p | P v' /\ p IN s}
   ==> (exists t.
            FINITE t /\
            t SUBSET s /\
            {} SUBSET {formsubst v' p | P v' /\ p IN t})) /\
  (forall x s'.
       (s' SUBSET {formsubst v' p | P v' /\ p IN s}
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 s' SUBSET {formsubst v' p | P v' /\ p IN t}))
       ==> x INSERT s' SUBSET {formsubst v' p | P v' /\ p IN s}
       ==> (exists t.
                FINITE t /\
                t SUBSET s /\
                x INSERT s' SUBSET {formsubst v' p | P v' /\ p IN t})) [sufficient]
  proof
    thus {} SUBSET {formsubst v' p | P v' /\ p IN s}
    ==> (exists t.
             FINITE t /\
             t SUBSET s /\
             {} SUBSET {formsubst v' p | P v' /\ p IN t})
    proof
      exists t. FINITE t /\ t SUBSET s [sufficient14]
      proof
        take ({} :form->bool);
      qed by REWRITE_TAC [FINITE_RULES; EMPTY_SUBSET];
    qed by REWRITE_TAC [EMPTY_SUBSET], sufficient14;
    thus forall x s'.
        (s' SUBSET {formsubst v' p | P v' /\ p IN s}
         ==> (exists t.
                  FINITE t /\
                  t SUBSET s /\
                  s' SUBSET {formsubst v' p | P v' /\ p IN t}))
        ==> x INSERT s' SUBSET {formsubst v' p | P v' /\ p IN s}
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 x INSERT s' SUBSET {formsubst v' p | P v' /\ p IN t})
    proof
      let x be form;
      let s' be form->bool;
      assume s' SUBSET {formsubst v' p | P v' /\ p IN s}
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               s' SUBSET {formsubst v' p | P v' /\ p IN t}) [hyp];
      now [sufficient3]
        assume x IN {formsubst v' p | P v' /\ p IN s} [hyp2];
        assume s' SUBSET {formsubst v' p | P v' /\ p IN s} [hyp3];
        thus (exists t.
             FINITE t /\
             t SUBSET s /\
             s' SUBSET {formsubst v' p | P v' /\ p IN t})
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 x IN {formsubst v' p | P v' /\ p IN t} /\
                 s' SUBSET {formsubst v' p | P v' /\ p IN t})
        proof
          now [sufficient4]
            let t0 be form->bool;
            assume FINITE t0 [hyp4];
            assume t0 SUBSET s [hyp5];
            assume s' SUBSET {formsubst v' p | P v' /\ p IN t0} [hyp6];
            thus exists t.
                FINITE t /\
                t SUBSET s /\
                x IN {formsubst v' p | P v' /\ p IN t} /\
                s' SUBSET {formsubst v' p | P v' /\ p IN t}
            proof
              take (@p. exists v. (P v /\ p IN s) /\ x = formsubst v p) INSERT t0;
              now [sufficient10]
                let v be num->term;
                thus ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool) ((P :(num->term)->bool) (v :num->term)))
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
                             (((formsubst :(num->term)->form->form) (v :num->term))
                              (p :form))))))))) (s :form->bool))))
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
                           (((formsubst :(num->term)->form->form) (v :num->term))
                            (p :form))))))))))))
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
                           (((formsubst :(num->term)->form->form) (v :num->term))
                            (p :form))))))))) (s :form->bool)))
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
                                         ((P :(num->term)->bool) (v :num->term)))
                                        ((((IN) :form->(form->bool)->bool) (p :form))
                                         (s :form->bool))))
                                      ((((=) :form->form->bool) (x :form))
                                       (((formsubst :(num->term)->form->form)
                                         (v :num->term)) (p :form)))))))))
                                (t0 :form->bool)))))
                            (((formsubst :(num->term)->form->form) (v' :num->term))
                             (p :form)))))))))))
                   ((((SUBSET) :(form->bool)->(form->bool)->bool) (s' :form->bool))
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
                                        ((P :(num->term)->bool) (v :num->term)))
                                       ((((IN) :form->(form->bool)->bool) (p :form))
                                        (s :form->bool))))
                                     ((((=) :form->form->bool) (x :form))
                                      (((formsubst :(num->term)->form->form)
                                        (v :num->term)) (p :form)))))))))
                               (t0 :form->bool)))))
                           (((formsubst :(num->term)->form->form) (v' :num->term))
                            (p :form)))))))))))))
                proof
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
                            (((formsubst :(num->term)->form->form) (v' :num->term))
                             (p :form)))))))))))
                   ((((==>) :bool->bool->bool)
                     ((((SUBSET) :(form->bool)->(form->bool)->bool) (s' :form->bool))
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
                             (((formsubst :(num->term)->form->form) (v' :num->term))
                              (p :form)))))))))))
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((P :(num->term)->bool) (v :num->term)))
                           ((((IN) :form->(form->bool)->bool) (q :form)) (s :form->bool))))
                         ((((=) :form->form->bool) (x :form))
                          (((formsubst :(num->term)->form->form) (v :num->term))
                           (q :form)))))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :form->(form->bool)->bool) (q :form)) (s :form->bool)))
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
                                       (q :form)) (t0 :form->bool)))))
                                  (((formsubst :(num->term)->form->form) (v' :num->term))
                                   (p :form)))))))))))
                         ((((SUBSET) :(form->bool)->(form->bool)->bool) (s' :form->bool))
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
                                      (q :form)) (t0 :form->bool)))))
                                 (((formsubst :(num->term)->form->form) (v' :num->term))
                                  (p :form))))))))))))))))) [sufficient13] by (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_INSERT] THEN MESON_TAC []), hyp, hyp3, hyp4, hyp5;
                  ((((==>) :bool->bool->bool)
                    ((((SUBSET) :(form->bool)->(form->bool)->bool) (s' :form->bool))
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
                            (((formsubst :(num->term)->form->form) (v' :num->term))
                             (p :form)))))))))))
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((P :(num->term)->bool) (v :num->term)))
                          ((((IN) :form->(form->bool)->bool) (q :form)) (s :form->bool))))
                        ((((=) :form->form->bool) (x :form))
                         (((formsubst :(num->term)->form->form) (v :num->term))
                          (q :form)))))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool) (q :form)) (s :form->bool)))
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
                                      (q :form)) (t0 :form->bool)))))
                                 (((formsubst :(num->term)->form->form) (v' :num->term))
                                  (p :form)))))))))))
                        ((((SUBSET) :(form->bool)->(form->bool)->bool) (s' :form->bool))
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
                                     (q :form)) (t0 :form->bool)))))
                                (((formsubst :(num->term)->form->form) (v' :num->term))
                                 (p :form)))))))))))))))) [sufficient12] by MATCH_MP_TAC, sufficient13, hyp2;
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((P :(num->term)->bool) (v :num->term)))
                         ((((IN) :form->(form->bool)->bool) (q :form)) (s :form->bool))))
                       ((((=) :form->form->bool) (x :form))
                        (((formsubst :(num->term)->form->form) (v :num->term)) (q :form)))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (q :form)) (s :form->bool)))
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
                                     (q :form)) (t0 :form->bool)))))
                                (((formsubst :(num->term)->form->form) (v' :num->term))
                                 (p :form)))))))))))
                       ((((SUBSET) :(form->bool)->(form->bool)->bool) (s' :form->bool))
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
                                  ((((INSERT) :form->(form->bool)->form->bool) (q :form))
                                   (t0 :form->bool)))))
                               (((formsubst :(num->term)->form->form) (v' :num->term))
                                (p :form))))))))))))))) [sufficient11] by MATCH_MP_TAC, sufficient12, hyp6;
                qed by SPEC_TAC
                  (`@p. ?v. (P v /\ p IN s) /\ (x = formsubst v p)`,
                    `q:form`), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient11;
              end;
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
                             (((formsubst :(num->term)->form->form) (v :num->term))
                              (p :form))))))))) (s :form->bool))))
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
                           (((formsubst :(num->term)->form->form) (v :num->term))
                            (p :form))))))))))))))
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
                         (((formsubst :(num->term)->form->form) (v :num->term))
                          (p :form))))))))) (s :form->bool)))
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
                                       ((P :(num->term)->bool) (v :num->term)))
                                      ((((IN) :form->(form->bool)->bool) (p :form))
                                       (s :form->bool))))
                                    ((((=) :form->form->bool) (x :form))
                                     (((formsubst :(num->term)->form->form)
                                       (v :num->term)) (p :form)))))))))
                              (t0 :form->bool)))))
                          (((formsubst :(num->term)->form->form) (v' :num->term))
                           (p :form)))))))))))
                 ((((SUBSET) :(form->bool)->(form->bool)->bool) (s' :form->bool))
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
                                      ((P :(num->term)->bool) (v :num->term)))
                                     ((((IN) :form->(form->bool)->bool) (p :form))
                                      (s :form->bool))))
                                   ((((=) :form->form->bool) (x :form))
                                    (((formsubst :(num->term)->form->form)
                                      (v :num->term)) (p :form)))))))))
                             (t0 :form->bool)))))
                         (((formsubst :(num->term)->form->form) (v' :num->term))
                          (p :form))))))))))))) [sufficient9] by DISCH_THEN (X_CHOOSE_THEN `v:num->term` MP_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
              ((((==>) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  (((?) :((num->term)->bool)->bool)
                   (\(v :num->term).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((P :(num->term)->bool) (v :num->term)))
                       ((((IN) :form->(form->bool)->bool) (p :form)) (s :form->bool))))
                     ((((=) :form->form->bool) (x :form))
                      (((formsubst :(num->term)->form->form) (v :num->term))
                       (p :form)))))))))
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
                         (((formsubst :(num->term)->form->form) (v :num->term))
                          (p :form))))))))) (s :form->bool)))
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
                                       ((P :(num->term)->bool) (v :num->term)))
                                      ((((IN) :form->(form->bool)->bool) (p :form))
                                       (s :form->bool))))
                                    ((((=) :form->form->bool) (x :form))
                                     (((formsubst :(num->term)->form->form)
                                       (v :num->term)) (p :form)))))))))
                              (t0 :form->bool)))))
                          (((formsubst :(num->term)->form->form) (v' :num->term))
                           (p :form)))))))))))
                 ((((SUBSET) :(form->bool)->(form->bool)->bool) (s' :form->bool))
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
                                      ((P :(num->term)->bool) (v :num->term)))
                                     ((((IN) :form->(form->bool)->bool) (p :form))
                                      (s :form->bool))))
                                   ((((=) :form->form->bool) (x :form))
                                    (((formsubst :(num->term)->form->form)
                                      (v :num->term)) (p :form)))))))))
                             (t0 :form->bool)))))
                         (((formsubst :(num->term)->form->form) (v' :num->term))
                          (p :form))))))))))))) [sufficient8] by DISCH_THEN ((o) MP_TAC SELECT_RULE), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient9;
              (exists v p. (P v /\ p IN s) /\ x = formsubst v p)
              ==> (@p. exists v. (P v /\ p IN s) /\ x = formsubst v p) IN s /\
                  x IN
                  {formsubst v' p | P v' /\
                                    p IN
                                    (@p.
                                         exists v.
                                             (P v /\ p IN s) /\ x = formsubst v p) INSERT
                                    t0} /\
                  s' SUBSET
                  {formsubst v' p | P v' /\
                                    p IN
                                    (@p.
                                         exists v.
                                             (P v /\ p IN s) /\ x = formsubst v p) INSERT
                                    t0} [sufficient7] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient8;
              {formsubst v' p | P v' /\ p IN s} x
              ==> (@p. exists v. (P v /\ p IN s) /\ x = formsubst v p) IN s /\
                  x IN
                  {formsubst v' p | P v' /\
                                    p IN
                                    (@p.
                                         exists v.
                                             (P v /\ p IN s) /\ x = formsubst v p) INSERT
                                    t0} /\
                  s' SUBSET
                  {formsubst v' p | P v' /\
                                    p IN
                                    (@p.
                                         exists v.
                                             (P v /\ p IN s) /\ x = formsubst v p) INSERT
                                    t0} [sufficient6] by DISCH_THEN ((o) MP_TAC (REWRITE_RULE [IN_ELIM_THM])), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient7;
              (@p. exists v. (P v /\ p IN s) /\ x = formsubst v p) IN s /\
              x IN
              {formsubst v' p | P v' /\
                                p IN
                                (@p. exists v. (P v /\ p IN s) /\ x = formsubst v p) INSERT
                                t0} /\
              s' SUBSET
              {formsubst v' p | P v' /\
                                p IN
                                (@p. exists v. (P v /\ p IN s) /\ x = formsubst v p) INSERT
                                t0} [sufficient5] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN])), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient6;
            qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(a INSERT s) SUBSET t <=> a IN t /\\\\ s SUBSET t\"),\n      (SET_TAC [])) in\nASM_REWRITE_TAC [FINITE_INSERT; lemma]", hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `t0:form->bool` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, sufficient4;
      end;
      x IN {formsubst v' p | P v' /\ p IN s} /\
      s' SUBSET {formsubst v' p | P v' /\ p IN s}
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               x IN {formsubst v' p | P v' /\ p IN t} /\
               s' SUBSET {formsubst v' p | P v' /\ p IN t}) [sufficient2] by DISCH_THEN
        (fun th ->
           then_ (STRIP_ASSUME_TAC th) (ANTE_RES_THEN MP_TAC (CONJUNCT2 th))), hyp, sufficient3;
    qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(a INSERT s) SUBSET t <=> a IN t /\\\\ s SUBSET t\"),\n      (SET_TAC [])) in\nREWRITE_TAC [lemma]", hyp, sufficient2;
  end;
qed by MATCH_MP_TAC FINITE_INDUCT, sufficient;
|miz}));;

let FINITE_SUBSET_SKOLEM = Miz3_inline.prove
 (`!s u. FINITE(u)
        ==> u SUBSET { SKOLEM p | p IN s}
            ==> ?t. FINITE(t) /\ t SUBSET s /\
                    (u = {SKOLEM p | p IN t})`,
  ("@binding:Logic/canon.ml:61:4:FINITE_SUBSET_SKOLEM:0", {miz|forall s u.
    FINITE u
    ==> u SUBSET {SKOLEM p | p IN s}
    ==> (exists t. FINITE t /\ t SUBSET s /\ u = {SKOLEM p | p IN t})
proof
  let s be form->bool;
  ({} SUBSET {SKOLEM p | p IN s}
   ==> (exists t. FINITE t /\ t SUBSET s /\ {} = {SKOLEM p | p IN t})) /\
  (forall x s'.
       (s' SUBSET {SKOLEM p | p IN s}
        ==> (exists t.
                 FINITE t /\ t SUBSET s /\ s' = {SKOLEM p | p IN t}))
       ==> x INSERT s' SUBSET {SKOLEM p | p IN s}
       ==> (exists t.
                FINITE t /\
                t SUBSET s /\
                x INSERT s' = {SKOLEM p | p IN t})) [sufficient]
  proof
    thus {} SUBSET {SKOLEM p | p IN s}
    ==> (exists t. FINITE t /\ t SUBSET s /\ {} = {SKOLEM p | p IN t})
    proof
      exists t. FINITE t /\ t SUBSET s /\ {} = {SKOLEM p | p IN t} [sufficient11]
      proof
        take ({} :form->bool);
        {} = {SKOLEM p | false} [sufficient12] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY];
      qed by REWRITE_TAC [FINITE_RULES; EMPTY_SUBSET; NOT_IN_EMPTY], sufficient12;
    qed by REWRITE_TAC [EMPTY_SUBSET], sufficient11;
    thus forall x s'.
        (s' SUBSET {SKOLEM p | p IN s}
         ==> (exists t. FINITE t /\ t SUBSET s /\ s' = {SKOLEM p | p IN t}))
        ==> x INSERT s' SUBSET {SKOLEM p | p IN s}
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 x INSERT s' = {SKOLEM p | p IN t})
    proof
      let x be form;
      let s' be form->bool;
      assume s' SUBSET {SKOLEM p | p IN s}
      ==> (exists t. FINITE t /\ t SUBSET s /\ s' = {SKOLEM p | p IN t}) [hyp];
      now [sufficient3]
        assume x IN {SKOLEM p | p IN s} [hyp2];
        assume s' SUBSET {SKOLEM p | p IN s} [hyp3];
        thus (exists t. FINITE t /\ t SUBSET s /\ s' = {SKOLEM p | p IN t})
        ==> (exists t.
                 FINITE t /\ t SUBSET s /\ x INSERT s' = {SKOLEM p | p IN t})
        proof
          now [sufficient4]
            let t0 be form->bool;
            assume FINITE t0 [hyp4];
            assume t0 SUBSET s [hyp5];
            assume s' = {SKOLEM p | p IN t0} [hyp6];
            thus exists t. FINITE t /\ t SUBSET s /\ x INSERT s' = {SKOLEM p | p IN t}
            proof
              take (@p. p IN s /\ x = SKOLEM p) INSERT t0;
              (@p. p IN s /\ x = SKOLEM p) IN s /\
              x = SKOLEM (@p. p IN s /\ x = SKOLEM p)
              ==> (@p. p IN s /\ x = SKOLEM p) IN s /\
                  x INSERT {SKOLEM p | p IN t0} =
                  {SKOLEM p | p IN (@p. p IN s /\ x = SKOLEM p) INSERT t0} [sufficient8]
              proof
                assume (@p. p IN s /\ x = SKOLEM p) IN s /\
                x = SKOLEM (@p. p IN s /\ x = SKOLEM p) [hyp7];
                (@p. p IN s /\ x = SKOLEM p) IN s [part] by MESON_TAC, hyp7;
                x = SKOLEM (@p. p IN s /\ x = SKOLEM p) [part2] by MESON_TAC, hyp7;
                x INSERT s' = x INSERT s' [sufficient10] by REFL_TAC, hyp, hyp2, hyp3, hyp4, hyp5, part;
                x INSERT {SKOLEM p | p IN t0} =
                SKOLEM (@p. p IN s /\ x = SKOLEM p) INSERT {SKOLEM p | p IN t0} [sufficient9] by REPEAT (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, part, part2, sufficient10;
              qed by exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"{SKOLEM p | p IN x INSERT s} =\\n     (SKOLEM x) INSERT {SKOLEM p | p IN s}\"),\n      (then_ (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT]) (SET_TAC []))) in\nASM_REWRITE_TAC [lemma2]", hyp, hyp2, hyp3, hyp4, hyp5, hyp6, part, part2, sufficient9;
              (exists p. p IN s /\ x = SKOLEM p)
              ==> (@p. p IN s /\ x = SKOLEM p) IN s /\
                  x INSERT {SKOLEM p | p IN t0} =
                  {SKOLEM p | p IN (@p. p IN s /\ x = SKOLEM p) INSERT t0} [sufficient7] by DISCH_THEN ((o) MP_TAC SELECT_RULE), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient8;
              {SKOLEM p | p IN s} x
              ==> (@p. p IN s /\ x = SKOLEM p) IN s /\
                  x INSERT {SKOLEM p | p IN t0} =
                  {SKOLEM p | p IN (@p. p IN s /\ x = SKOLEM p) INSERT t0} [sufficient6] by DISCH_THEN ((o) MP_TAC (REWRITE_RULE [IN_ELIM_THM])), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient7;
              (@p. p IN s /\ x = SKOLEM p) IN s /\
              x INSERT {SKOLEM p | p IN t0} =
              {SKOLEM p | p IN (@p. p IN s /\ x = SKOLEM p) INSERT t0} [sufficient5] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN])), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient6;
            qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(a INSERT s) SUBSET t <=> a IN t /\\\\ s SUBSET t\"),\n      (SET_TAC [])) in\nASM_REWRITE_TAC [FINITE_INSERT; lemma]", hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `t0:form->bool` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, sufficient4;
      end;
      x IN {SKOLEM p | p IN s} /\ s' SUBSET {SKOLEM p | p IN s}
      ==> (exists t.
               FINITE t /\ t SUBSET s /\ x INSERT s' = {SKOLEM p | p IN t}) [sufficient2] by DISCH_THEN
        (fun th ->
           then_ (STRIP_ASSUME_TAC th) (ANTE_RES_THEN MP_TAC (CONJUNCT2 th))), hyp, sufficient3;
    qed by exec_tactic "let lemma =\n  prove\n    ((parse_term \"(a INSERT s) SUBSET t <=> a IN t /\\\\ s SUBSET t\"),\n      (SET_TAC [])) in\nREWRITE_TAC [lemma]", hyp, sufficient2;
  end;
qed by MATCH_MP_TAC FINITE_INDUCT, sufficient;
|miz}));;

let VALUATION_EXISTS = Miz3_inline.prove
 (`!M. ~(Dom(M) = EMPTY) ==> ?v:num->A. valuation(M) v`,
  ("@binding:Logic/canon.ml:89:4:VALUATION_EXISTS:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)). (~(Dom M = {}) ==> (exists v. valuation M v))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  (exists x. x IN Dom M) ==> (exists v. valuation M v) [sufficient]
  proof
    assume exists x. x IN Dom M [given];
    consider a such that a IN Dom M [given_fact] by MESON_TAC, given;
    take \(x :num). a;
  qed by ASM_REWRITE_TAC [valuation], given_fact;
qed by REWRITE_TAC [GSYM MEMBER_NOT_EMPTY], sufficient;
|miz}));;

let HOLDS_ITLIST_EXISTS = Miz3_inline.prove
 (`!M xs v. holds M v (ITLIST ?? xs p) <=>
            ?as. (LENGTH as = LENGTH xs) /\
                 ALL (Dom M) as /\
                 holds M
                   (ITLIST valmod (REVERSE (MAP2 (\x a:A. (x,a)) xs as)) v)
                   p`,
  ("@binding:Logic/canon.ml:96:4:HOLDS_ITLIST_EXISTS:0", {miz|parameter p be form;
!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) xs v. (holds M v (ITLIST ?? xs p) <=>
(exists as.
     LENGTH as = LENGTH xs /\
     ALL (Dom M) as /\
     holds M (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v) p))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  forall v.
      holds M v (ITLIST ?? ([] :(num)list) p) <=>
      (exists as.
           LENGTH as = LENGTH ([] :(num)list) /\
           ALL (Dom M) as /\
           holds M
           (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) ([] :(num)list) as))
           v)
           p) [base] by (ASM_REWRITE_TAC [HOLDS; LENGTH; ITLIST; MAP2_DEF; HD; TL; REVERSE; APPEND] THEN MESON_TAC [ALL; LENGTH]);
  now [step]
    let h be num;
    let t be (num)list;
    assume forall v.
        holds M v (ITLIST ?? t p) <=>
        (exists as.
             LENGTH as = LENGTH t /\
             ALL (Dom M) as /\
             holds M (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as)) v) p) [hyp];
    thus forall v.
        holds M v (ITLIST ?? (CONS h t) p) <=>
        (exists as.
             LENGTH as = LENGTH (CONS h t) /\
             ALL (Dom M) as /\
             holds M
             (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) (CONS h t) as)) v)
             p)
    proof
      forall v.
          (exists a.
               Dom M a /\
               (exists as.
                    LENGTH as = LENGTH t /\
                    ALL (Dom M) as /\
                    holds M
                    (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                    (valmod (h,a) v))
                    p)) <=>
          (exists as.
               LENGTH as = SUC (LENGTH t) /\
               ALL (Dom M) as /\
               holds M
               (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL as)))
               (valmod (h,HD as) v))
               p) [sufficient2]
      proof
        let v be num->A;
        (exists a.
             Dom M a /\
             (exists as.
                  LENGTH as = LENGTH t /\
                  ALL (Dom M) as /\
                  holds M
                  (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                  (valmod (h,a) v))
                  p))
        ==> (exists as.
                 LENGTH as = SUC (LENGTH t) /\
                 ALL (Dom M) as /\
                 holds M
                 (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL as)))
                 (valmod (h,HD as) v))
                 p) [forward]
        proof
          now [sufficient3]
            let a be A;
            assume Dom M a [hyp2];
            thus (exists as.
                 LENGTH as = LENGTH t /\
                 ALL (Dom M) as /\
                 holds M
                 (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as)) (valmod (h,a) v))
                 p)
            ==> (exists as.
                     LENGTH as = SUC (LENGTH t) /\
                     ALL (Dom M) as /\
                     holds M
                     (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL as)))
                     (valmod (h,HD as) v))
                     p)
            proof
              now [sufficient4]
                let as be (A)list;
                assume LENGTH as = LENGTH t [hyp3];
                assume ALL (Dom M) as [hyp4];
                assume holds M
                (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as)) (valmod (h,a) v))
                p [hyp5];
                thus exists as.
                    LENGTH as = SUC (LENGTH t) /\
                    ALL (Dom M) as /\
                    holds M
                    (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL as)))
                    (valmod (h,HD as) v))
                    p
                proof
                  take CONS a as;
                qed by ASM_REWRITE_TAC [ALL; TL; HD; LENGTH], hyp2, hyp3, hyp4, hyp5;
              end;
            qed by DISCH_THEN (X_CHOOSE_THEN `as:A list` STRIP_ASSUME_TAC), hyp, hyp2, sufficient4;
          end;
        qed by DISCH_THEN
          (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, sufficient3;
        (exists as.
             LENGTH as = SUC (LENGTH t) /\
             ALL (Dom M) as /\
             holds M
             (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL as)))
             (valmod (h,HD as) v))
             p)
        ==> (exists a.
                 Dom M a /\
                 (exists as.
                      LENGTH as = LENGTH t /\
                      ALL (Dom M) as /\
                      holds M
                      (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                      (valmod (h,a) v))
                      p)) [backward]
        proof
          LENGTH ([] :(A)list) = SUC (LENGTH t) /\
          ALL (Dom M) ([] :(A)list) /\
          holds M
          (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL ([] :(A)list))))
          (valmod (h,HD ([] :(A)list)) v))
          p
          ==> (exists a.
                   Dom M a /\
                   (exists as.
                        LENGTH as = LENGTH t /\
                        ALL (Dom M) as /\
                        holds M
                        (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                        (valmod (h,a) v))
                        p)) [base2] by REWRITE_TAC [LENGTH; NOT_SUC];
          now [step2]
            let h' be A;
            let t' be (A)list;
            assume LENGTH t' = SUC (LENGTH t) /\
            ALL (Dom M) t' /\
            holds M
            (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL t')))
            (valmod (h,HD t') v))
            p
            ==> (exists a.
                     Dom M a /\
                     (exists as.
                          LENGTH as = LENGTH t /\
                          ALL (Dom M) as /\
                          holds M
                          (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                          (valmod (h,a) v))
                          p)) [hyp6];
            thus LENGTH (CONS h' t') = SUC (LENGTH t) /\
            ALL (Dom M) (CONS h' t') /\
            holds M
            (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL (CONS h' t'))))
            (valmod (h,HD (CONS h' t')) v))
            p
            ==> (exists a.
                     Dom M a /\
                     (exists as.
                          LENGTH as = LENGTH t /\
                          ALL (Dom M) as /\
                          holds M
                          (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                          (valmod (h,a) v))
                          p))
            proof
              SUC (LENGTH t') = SUC (LENGTH t) /\
              ALL (Dom M) (CONS h' t') /\
              holds M
              (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL (CONS h' t'))))
              (valmod (h,HD (CONS h' t')) v))
              p
              ==> (exists a.
                       Dom M a /\
                       (exists as.
                            LENGTH as = LENGTH t /\
                            ALL (Dom M) as /\
                            holds M
                            (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                            (valmod (h,a) v))
                            p)) [sufficient6] by (REWRITE_TAC [ALL; SUC_INJ; HD; TL] THEN MESON_TAC []), hyp, hyp6;
            qed by REWRITE_TAC [LENGTH; NOT_SUC], sufficient6;
          end;
          forall as.
              LENGTH as = SUC (LENGTH t) /\
              ALL (Dom M) as /\
              holds M
              (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t (TL as)))
              (valmod (h,HD as) v))
              p
              ==> (exists a.
                       Dom M a /\
                       (exists as.
                            LENGTH as = LENGTH t /\
                            ALL (Dom M) as /\
                            holds M
                            (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                            (valmod (h,a) v))
                            p)) [sufficient5] by LIST_INDUCT_TAC, base2, step2;
        qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient5;
      qed by EQ_TAC, forward, backward;
      forall v.
          (exists a.
               a IN Dom M /\
               (exists as.
                    LENGTH as = LENGTH t /\
                    ALL (Dom M) as /\
                    holds M
                    (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) t as))
                    (valmod (h,a) v))
                    p)) <=>
          (exists as.
               LENGTH as = SUC (LENGTH t) /\
               ALL (Dom M) as /\
               holds M
               (ITLIST valmod
                (APPEND (REVERSE (MAP2 (\x a. x,a) t (TL as))) [h,HD as])
               v)
               p) [sufficient] by REWRITE_TAC [ITLIST_EXTRA; IN], sufficient2;
    qed by ASM_REWRITE_TAC [HOLDS; LENGTH; ITLIST; MAP2_DEF; HD; TL; REVERSE; APPEND], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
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
forall p. qfree p ==> (pholds (prop_of_model M v) p <=> holds M v p)
proof
  (forall a0 a1.
       prop_of_model M v (Atom a0 a1) <=>
       Pred M a0 (MAP (termval M v) a1)) /\
  (forall a0 a1.
       (qfree a0 ==> (pholds (prop_of_model M v) a0 <=> holds M v a0)) /\
       (qfree a1 ==> (pholds (prop_of_model M v) a1 <=> holds M v a1))
       ==> qfree a0 /\ qfree a1
       ==> (pholds (prop_of_model M v) a0
            ==> pholds (prop_of_model M v) a1 <=>
            holds M v a0 ==> holds M v a1)) [sufficient2]
  proof
    thus forall a0 a1.
        prop_of_model M v (Atom a0 a1) <=> Pred M a0 (MAP (termval M v) a1) by REWRITE_TAC [prop_of_model; holds];
    thus forall a0 a1.
        (qfree a0 ==> (pholds (prop_of_model M v) a0 <=> holds M v a0)) /\
        (qfree a1 ==> (pholds (prop_of_model M v) a1 <=> holds M v a1))
        ==> qfree a0 /\ qfree a1
        ==> (pholds (prop_of_model M v) a0
             ==> pholds (prop_of_model M v) a1 <=>
             holds M v a0 ==> holds M v a1)
    proof
      let a0 a1 be form;
      assume (qfree a0 ==> (pholds (prop_of_model M v) a0 <=> holds M v a0)) /\
      (qfree a1 ==> (pholds (prop_of_model M v) a1 <=> holds M v a1)) [hyp];
      qfree a0 ==> (pholds (prop_of_model M v) a0 <=> holds M v a0) [part] by MESON_TAC, hyp;
      qfree a1 ==> (pholds (prop_of_model M v) a1 <=> holds M v a1) [part2] by MESON_TAC, hyp;
    qed by (DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN SUBST1_TAC)) THEN REFL_TAC), part, part2;
  end;
  (qfree False
   ==> (pholds (prop_of_model M v) False <=> holds M v False)) /\
  (forall a0 a1.
       qfree (Atom a0 a1)
       ==> (pholds (prop_of_model M v) (Atom a0 a1) <=>
            holds M v (Atom a0 a1))) /\
  (forall a0 a1.
       (qfree a0 ==> (pholds (prop_of_model M v) a0 <=> holds M v a0)) /\
       (qfree a1 ==> (pholds (prop_of_model M v) a1 <=> holds M v a1))
       ==> qfree (a0 --> a1)
       ==> (pholds (prop_of_model M v) (a0 --> a1) <=>
            holds M v (a0 --> a1))) /\
  (forall a0 a1.
       (qfree a1 ==> (pholds (prop_of_model M v) a1 <=> holds M v a1))
       ==> qfree (!! a0 a1)
       ==> (pholds (prop_of_model M v) (!! a0 a1) <=>
            holds M v (!! a0 a1))) [sufficient] by REWRITE_TAC [qfree; holds; pholds], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let PROP_OF_CANON_OF_PROP = Miz3_inline.prove
 (`!p l. prop_of_model (canon_of_prop L d) V (Atom p l) = d (Atom p l)`,
  ("@binding:Logic/canon.ml:143:4:PROP_OF_CANON_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
forall p l.
    prop_of_model (canon_of_prop L d) V (Atom p l) <=> d (Atom p l)
proof
  forall p l.
      d
      (Atom p
      (MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) V) l)) <=>
      d (Atom p l) [sufficient]
  proof
    let p be num;
    let l be (term)list;
    (ALL (\x. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V x = x) []) [base] by ASM_REWRITE_TAC [ALL];
    now [step]
      let h be term;
      let t be (term)list;
      assume ALL (\x. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V x = x) t [hyp];
      thus ALL (\x. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V x = x)
      (CONS h t)
      proof
        forall s l.
            ALL (\t. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V t = t) l
            ==> Fn s
                (MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) V) l) =
                Fn s l [sufficient8]
        proof
          let s be num;
          let l be (term)list;
          assume ALL (\t. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V t = t) l [hyp2];
          MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) V) l = l [sufficient9] by MATCH_MP_TAC MAP_EQ_DEGEN, hyp2;
        qed by AP_TERM_TAC, sufficient9;
        (forall v.
             termval (terms (FST L),Fn,(\p l. d (Atom p l))) V (V v) = V v) /\
        (forall s l.
             ALL (\t. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V t = t)
             l
             ==> termval (terms (FST L),Fn,(\p l. d (Atom p l))) V (Fn s l) =
                 Fn s l) [sufficient7] by REWRITE_TAC [termval; Fun_DEF], sufficient8;
        forall t. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V t = t [sufficient6] by MATCH_MP_TAC term_INDUCT, sufficient7;
        termval (terms (FST L),Fn,(\p l. d (Atom p l))) V h = h [sufficient5] by SPEC_TAC (`h:term`, `t:term`), hyp, sufficient6;
      qed by ASM_REWRITE_TAC [ALL], hyp, sufficient5;
    end;
    forall l.
        ALL (\x. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V x = x) l [sufficient4] by LIST_INDUCT_TAC, base, step;
    ALL (\x. termval (terms (FST L),Fn,(\p l. d (Atom p l))) V x = x) l [sufficient3] by SPEC_TAC (`l:term list`, `l:term list`), sufficient4;
    MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) V) l = l [sufficient2] by MATCH_MP_TAC MAP_EQ_DEGEN, sufficient3;
  qed by REPEAT AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [prop_of_model; canon_of_prop; holds; Pred_DEF], sufficient;
|miz}));;

let HOLDS_CANON_OF_PROP = Miz3_inline.prove
 (`!p. qfree p ==> (holds (canon_of_prop L d) V p <=> pholds d p)`,
  ("@binding:Logic/canon.ml:156:4:HOLDS_CANON_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
forall p. qfree p ==> (holds (canon_of_prop L d) V p <=> pholds d p)
proof
  let p be form;
  forall a0 a1.
      (qfree a0
       ==> (pholds (prop_of_model (canon_of_prop L d) V) a0 <=>
            pholds d a0)) /\
      (qfree a1
       ==> (pholds (prop_of_model (canon_of_prop L d) V) a1 <=>
            pholds d a1))
      ==> qfree a0 /\ qfree a1
      ==> (pholds (prop_of_model (canon_of_prop L d) V) a0
           ==> pholds (prop_of_model (canon_of_prop L d) V) a1 <=>
           pholds d a0 ==> pholds d a1) [sufficient4]
  proof
    let a0 a1 be form;
    assume (qfree a0
     ==> (pholds (prop_of_model (canon_of_prop L d) V) a0 <=> pholds d a0)) /\
    (qfree a1
     ==> (pholds (prop_of_model (canon_of_prop L d) V) a1 <=> pholds d a1)) [hyp];
    qfree a0
    ==> (pholds (prop_of_model (canon_of_prop L d) V) a0 <=> pholds d a0) [part] by MESON_TAC, hyp;
    qfree a1
    ==> (pholds (prop_of_model (canon_of_prop L d) V) a1 <=> pholds d a1) [part2] by MESON_TAC, hyp;
  qed by (DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN SUBST1_TAC)) THEN REFL_TAC), part, part2;
  (qfree False
   ==> (pholds (prop_of_model (canon_of_prop L d) V) False <=>
        pholds d False)) /\
  (forall a0 a1.
       qfree (Atom a0 a1)
       ==> (pholds (prop_of_model (canon_of_prop L d) V) (Atom a0 a1) <=>
            pholds d (Atom a0 a1))) /\
  (forall a0 a1.
       (qfree a0
        ==> (pholds (prop_of_model (canon_of_prop L d) V) a0 <=>
             pholds d a0)) /\
       (qfree a1
        ==> (pholds (prop_of_model (canon_of_prop L d) V) a1 <=>
             pholds d a1))
       ==> qfree (a0 --> a1)
       ==> (pholds (prop_of_model (canon_of_prop L d) V) (a0 --> a1) <=>
            pholds d (a0 --> a1))) /\
  (forall a0 a1.
       (qfree a1
        ==> (pholds (prop_of_model (canon_of_prop L d) V) a1 <=>
             pholds d a1))
       ==> qfree (!! a0 a1)
       ==> (pholds (prop_of_model (canon_of_prop L d) V) (!! a0 a1) <=>
            pholds d (!! a0 a1))) [sufficient3] by REWRITE_TAC [pholds; qfree; PROP_OF_CANON_OF_PROP], sufficient4;
  forall p.
      qfree p
      ==> (pholds (prop_of_model (canon_of_prop L d) V) p <=> pholds d p) [sufficient2] by MATCH_MP_TAC form_INDUCTION, sufficient3;
  qfree p
  ==> (pholds (prop_of_model (canon_of_prop L d) V) p <=> pholds d p) [sufficient] by SPEC_TAC (`p:form`, `p:form`), sufficient2;
qed by DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (REWRITE_TAC [GSYM (MATCH_MP PHOLDS_PROP_OF_MODEL th)])), sufficient;
|miz}));;

let HOLDS_CANON_OF_PROP_GENERAL = Miz3_inline.prove
 (`qfree p ==> (holds (canon_of_prop L d) v p <=> pholds d (formsubst v p))`,
  ("@binding:Logic/canon.ml:166:4:HOLDS_CANON_OF_PROP_GENERAL:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
parameter v be num->term;
parameter p be form;
qfree p
==> (holds (canon_of_prop L d) v p <=> pholds d (formsubst v p))
proof
  (forall a0 a1.
       prop_of_model (canon_of_prop L d) v (Atom a0 a1) <=>
       d (Atom a0 (MAP (termsubst v) a1))) /\
  (forall a0 a1.
       (qfree a0
        ==> (pholds (prop_of_model (canon_of_prop L d) v) a0 <=>
             pholds d (formsubst v a0))) /\
       (qfree a1
        ==> (pholds (prop_of_model (canon_of_prop L d) v) a1 <=>
             pholds d (formsubst v a1)))
       ==> qfree a0 /\ qfree a1
       ==> (pholds (prop_of_model (canon_of_prop L d) v) a0
            ==> pholds (prop_of_model (canon_of_prop L d) v) a1 <=>
            pholds d (formsubst v a0) ==> pholds d (formsubst v a1))) [sufficient4]
  proof
    thus forall a0 a1.
        prop_of_model (canon_of_prop L d) v (Atom a0 a1) <=>
        d (Atom a0 (MAP (termsubst v) a1))
    proof
      let a0 be num;
      let a1 be (term)list;
      termval (terms (FST L),Fn,(\p l. d (Atom p l))) v = termsubst v [sufficient10] by (REWRITE_TAC [FUN_EQ_THM] THEN SIMP_TAC [GSYM TERMSUBST_TERMVAL; Fun_DEF]);
      MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) v) =
      MAP (termsubst v) [sufficient9] by AP_TERM_TAC, sufficient10;
      MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) v) a1 =
      MAP (termsubst v) a1 [sufficient8] by AP_THM_TAC, sufficient9;
      Atom a0 (MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) v) a1) =
      Atom a0 (MAP (termsubst v) a1) [sufficient7] by AP_TERM_TAC, sufficient8;
      d
      (Atom a0 (MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) v) a1)) <=>
      d (Atom a0 (MAP (termsubst v) a1)) [sufficient6] by AP_TERM_TAC, sufficient7;
      Pred (terms (FST L),Fn,(\p l. d (Atom p l))) a0
      (MAP (termval (terms (FST L),Fn,(\p l. d (Atom p l))) v) a1) <=>
      d (Atom a0 (MAP (termsubst v) a1)) [sufficient5] by REWRITE_TAC [Pred_DEF], sufficient6;
    qed by REWRITE_TAC [prop_of_model; canon_of_prop; holds], sufficient5;
    thus forall a0 a1.
        (qfree a0
         ==> (pholds (prop_of_model (canon_of_prop L d) v) a0 <=>
              pholds d (formsubst v a0))) /\
        (qfree a1
         ==> (pholds (prop_of_model (canon_of_prop L d) v) a1 <=>
              pholds d (formsubst v a1)))
        ==> qfree a0 /\ qfree a1
        ==> (pholds (prop_of_model (canon_of_prop L d) v) a0
             ==> pholds (prop_of_model (canon_of_prop L d) v) a1 <=>
             pholds d (formsubst v a0) ==> pholds d (formsubst v a1))
    proof
      let a0 a1 be form;
      assume (qfree a0
       ==> (pholds (prop_of_model (canon_of_prop L d) v) a0 <=>
            pholds d (formsubst v a0))) /\
      (qfree a1
       ==> (pholds (prop_of_model (canon_of_prop L d) v) a1 <=>
            pholds d (formsubst v a1))) [hyp];
      qfree a0
      ==> (pholds (prop_of_model (canon_of_prop L d) v) a0 <=>
           pholds d (formsubst v a0)) [part] by MESON_TAC, hyp;
      qfree a1
      ==> (pholds (prop_of_model (canon_of_prop L d) v) a1 <=>
           pholds d (formsubst v a1)) [part2] by MESON_TAC, hyp;
    qed by (DISCH_THEN (CONJUNCTS_THEN (ANTE_RES_THEN SUBST1_TAC)) THEN REFL_TAC), part, part2;
  end;
  (qfree False
   ==> (pholds (prop_of_model (canon_of_prop L d) v) False <=>
        pholds d (formsubst v False))) /\
  (forall a0 a1.
       qfree (Atom a0 a1)
       ==> (pholds (prop_of_model (canon_of_prop L d) v) (Atom a0 a1) <=>
            pholds d (formsubst v (Atom a0 a1)))) /\
  (forall a0 a1.
       (qfree a0
        ==> (pholds (prop_of_model (canon_of_prop L d) v) a0 <=>
             pholds d (formsubst v a0))) /\
       (qfree a1
        ==> (pholds (prop_of_model (canon_of_prop L d) v) a1 <=>
             pholds d (formsubst v a1)))
       ==> qfree (a0 --> a1)
       ==> (pholds (prop_of_model (canon_of_prop L d) v) (a0 --> a1) <=>
            pholds d (formsubst v (a0 --> a1)))) /\
  (forall a0 a1.
       (qfree a1
        ==> (pholds (prop_of_model (canon_of_prop L d) v) a1 <=>
             pholds d (formsubst v a1)))
       ==> qfree (!! a0 a1)
       ==> (pholds (prop_of_model (canon_of_prop L d) v) (!! a0 a1) <=>
            pholds d (formsubst v (!! a0 a1)))) [sufficient3] by REWRITE_TAC [formsubst; pholds; qfree; PROP_OF_CANON_OF_PROP], sufficient4;
  forall p.
      qfree p
      ==> (pholds (prop_of_model (canon_of_prop L d) v) p <=>
           pholds d (formsubst v p)) [sufficient2] by MATCH_MP_TAC form_INDUCTION, sufficient3;
  qfree p
  ==> (pholds (prop_of_model (canon_of_prop L d) v) p <=>
       pholds d (formsubst v p)) [sufficient] by SPEC_TAC (`p:form`, `p:form`), sufficient2;
qed by DISCH_THEN
  (fun th ->
     then_ (MP_TAC th)
       (REWRITE_TAC [GSYM (MATCH_MP PHOLDS_PROP_OF_MODEL th)])), sufficient;
|miz}));;

let CANONICAL_CANON_OF_PROP = Miz3_inline.prove
 (`!d. canonical L (canon_of_prop L d)`,
  ("@binding:Logic/canon.ml:183:4:CANONICAL_CANON_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
forall d. canonical L (canon_of_prop L d) by REWRITE_TAC [canonical; canon_of_prop; Dom_DEF; Fun_DEF; FUN_EQ_THM];
|miz}));;

let INTERPRETATION_CANON_OF_PROP = Miz3_inline.prove
 (`!L d. interpretation L (canon_of_prop L d)`,
  ("@binding:Logic/canon.ml:187:4:INTERPRETATION_CANON_OF_PROP:0", {miz|forall L d. interpretation L (canon_of_prop L d)
proof
  forall p1 f l.
      p1 (f,LENGTH l) /\ ALL (terms p1) l ==> terms p1 (Fn f l) [sufficient] by MESON_TAC [terms_RULES; IN];
qed by REWRITE_TAC
  [FORALL_PAIR_THM;
  IN;
  ETA_AX;
  interpretation;
  canon_of_prop;
  Fun_DEF;
  Dom_DEF], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Equivalence theorems for tautologies.                                     *)
(* ------------------------------------------------------------------------- *)

let PROP_VALID_IMP_FOL_VALID = Miz3_inline.prove
 (`!p. qfree(p) /\ (!d. pholds d p) ==> !M v. holds M v p`,
  ("@binding:Logic/canon.ml:197:4:PROP_VALID_IMP_FOL_VALID:0", {miz|!p. (qfree p /\ (forall d. pholds d p)
==> (!(M :(?199976->bool)#(num->(?199976)list->?199976)#(num->(?199976)list->bool)).
     forall v. holds M v p)) by MESON_TAC [PHOLDS_PROP_OF_MODEL];
|miz}));;

let FOL_VALID_IMP_PROP_VALID = Miz3_inline.prove
 (`!p. qfree(p) /\
       (!C (v:num->term). canonical(language {p}) C ==> holds C v p)
       ==> !d. pholds d p`,
  ("@binding:Logic/canon.ml:201:4:FOL_VALID_IMP_PROP_VALID:0", {miz|!p. (qfree p /\ (forall C v. canonical (language {p}) C ==> holds C v p)
==> (forall d. pholds d p)) by MESON_TAC [CANONICAL_CANON_OF_PROP; HOLDS_CANON_OF_PROP];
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
(forall p. p IN s ==> qfree p) /\
d psatisfies
{formsubst v' p | (forall x. v' x IN terms (FST L)) /\ p IN s}
==> canon_of_prop L d satisfies s
proof
  (forall p. p IN s ==> qfree p) /\
  (forall p v p'.
       ((forall x. v x IN terms (FST L)) /\ p' IN s) /\
       p = formsubst v p'
       ==> pholds d p)
  ==> (forall v p.
           valuation (canon_of_prop L d) v /\ p IN s
           ==> holds (canon_of_prop L d) v p) [sufficient]
  proof
    assume (forall p. p IN s ==> qfree p) /\
    (forall p v p'.
         ((forall x. v x IN terms (FST L)) /\ p' IN s) /\
         p = formsubst v p'
         ==> pholds d p) [hyp];
    forall p. p IN s ==> qfree p [part] by MESON_TAC, hyp;
    forall p v p'.
        ((forall x. v x IN terms (FST L)) /\ p' IN s) /\ p = formsubst v p'
        ==> pholds d p [part2] by MESON_TAC, hyp;
    let v be num->term;
    let p be form;
    (forall x. v x IN terms (FST L)) /\ p IN s
    ==> holds (canon_of_prop L d) v p [sufficient2]
    proof
      assume (forall x. v x IN terms (FST L)) /\ p IN s [hyp2];
      forall x. v x IN terms (FST L) [part3] by MESON_TAC, hyp2;
      p IN s [part4] by MESON_TAC, hyp2;
      ((forall x. v x IN terms (FST L)) /\ p IN s) /\
      formsubst v p = formsubst v p
      ==> pholds d (formsubst v p) [fact] by SPECL
        [`formsubst v p`; `v:num->term`; `p:form`], part2;
      pholds d (formsubst v p) ==> holds (canon_of_prop L d) v p [sufficient4]
      proof
        assume pholds d (formsubst v p) [hyp3];
        holds (canon_of_prop L d) V (formsubst v p) [first] by ASM_MESON_TAC [HOLDS_CANON_OF_PROP; QFREE_FORMSUBST], part, part3, part4, hyp3;
        holds (canon_of_prop L d) V (formsubst v p)
        ==> holds (canon_of_prop L d) v p [second]
        proof
          holds (canon_of_prop L d) V (formsubst v p) <=>
          holds (canon_of_prop L d) (termval (canon_of_prop L d) V o v) p [first2] by REWRITE_TAC [HOLDS_FORMSUBST];
          holds (canon_of_prop L d) (termval (canon_of_prop L d) V o v) p
          ==> holds (canon_of_prop L d) v p [second2]
          proof
            forall x. termval (canon_of_prop L d) V (v x) = v x [sufficient8]
            proof
              let x be num;
              Fun (canon_of_prop L d) = Fn [sufficient10] by REWRITE_TAC [canon_of_prop; Fun_DEF];
              forall t. termval (canon_of_prop L d) V t = t [sufficient9] by MATCH_MP_TAC TERMVAL_TRIV, sufficient10;
            qed by SPEC_TAC (`(v:num->term) x`, `t:term`), part, part3, part4, hyp3, sufficient9;
            termval (canon_of_prop L d) V o v = v [sufficient7] by REWRITE_TAC [FUN_EQ_THM; o_THM], sufficient8;
            holds (canon_of_prop L d) (termval (canon_of_prop L d) V o v) =
            holds (canon_of_prop L d) v [sufficient6] by AP_TERM_TAC, sufficient7;
            holds (canon_of_prop L d) (termval (canon_of_prop L d) V o v) p <=>
            holds (canon_of_prop L d) v p [sufficient5] by AP_THM_TAC, part, part3, part4, hyp3, sufficient6;
          qed by MATCH_MP_TAC EQ_IMP, sufficient5;
        qed by SUBGOAL_THEN
          `holds (canon_of_prop L d) V (formsubst v p) <=>
                        holds (canon_of_prop L d) (termval (canon_of_prop L d) V o v)
                              p`
          SUBST1_TAC, part, part3, part4, hyp3, first2, second2;
      qed by SUBGOAL_THEN `holds (canon_of_prop L d) V (formsubst v p)`
        MP_TAC, part, part3, part4, hyp3, first, second;
      (((forall x. v x IN terms (FST L)) /\ p IN s) /\
       formsubst v p = formsubst v p
       ==> pholds d (formsubst v p))
      ==> holds (canon_of_prop L d) v p [sufficient3] by ASM_REWRITE_TAC [], part, part3, part4, sufficient4;
    qed by MATCH_MP_TAC, sufficient3, fact;
  qed by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
    [canon_of_prop; Dom_DEF; valuation], part, part2, sufficient2;
qed by REWRITE_TAC [satisfies; psatisfies; IN_ELIM_THM; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let SATISFIES_INSTANCES = Miz3_inline.prove
 (`!M:(A->bool)#(num->A list->A)#(num->A list->bool) s t.
        interpretation(language t) M
        ==> (M satisfies
             {formsubst i p | p IN s /\
                              (!x. i x IN terms(FST(language t)))} <=>
             M satisfies s)`,
  ("@binding:Logic/canon.ml:240:4:SATISFIES_INSTANCES:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) s t. (interpretation (language t) M
==> (M satisfies
     {formsubst i p | p IN s /\
                      (forall x. i x IN terms (FST (language t)))} <=>
     M satisfies s))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let s t be form->bool;
  assume interpretation (language t) M [hyp];
  now [forward]
    assume forall v p.
        valuation M v /\
        (exists i p'.
             (p' IN s /\ (forall x. i x IN terms (FST (language t)))) /\
             p = formsubst i p')
        ==> holds M v p [hyp2];
    let v be num->A;
    let p be form;
    assume valuation M v /\ p IN s [hyp3];
    thus holds M v p by ASM_MESON_TAC [FORMSUBST_TRIV; terms_RULES; IN], hyp, hyp2, hyp3;
  end;
  (forall v p. valuation M v /\ p IN s ==> holds M v p)
  ==> (forall v p.
           valuation M v /\
           (exists i p'.
                (p' IN s /\ (forall x. i x IN terms (FST (language t)))) /\
                p = formsubst i p')
           ==> holds M v p) [backward]
  proof
    now [sufficient2]
      let i be num->term;
      let p' p be form;
      let v be num->A;
      assume forall v p. valuation M v /\ p IN s ==> holds M v p [hyp4];
      assume valuation M v [hyp5];
      assume p' IN s [hyp6];
      assume forall x. i x IN terms (FST (language t)) [hyp7];
      assume p = formsubst i p' [hyp8];
      thus holds M v p
      proof
        forall x. termval M v (i x) IN Dom M [sufficient6]
        proof
          let x be num;
          exists any.
              interpretation (functions_term (i x),any) M /\ valuation M v [sufficient7]
          proof
            take predicates t;
            functions t = FST (language t) [first] by REWRITE_TAC [language];
            functions_term (i x) SUBSET FST (language t) [second]
            proof
              i x IN terms (FST (language t)) [sufficient12] by ASM_REWRITE_TAC [], hyp7;
            qed by MATCH_MP_TAC STUPID_CANONDOM_LEMMA, sufficient12;
            functions_term (i x) SUBSET functions t [sufficient11] by SUBGOAL_THEN `functions t = FST(language t)` SUBST1_TAC, hyp4, hyp5, hyp6, hyp7, hyp8, first, second;
            interpretation (functions t,predicates t) M
            ==> interpretation (functions_term (i x),predicates t) M [sufficient10] by MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE, sufficient11;
            interpretation (language t) M
            ==> interpretation (functions_term (i x),predicates t) M [sufficient9] by REWRITE_TAC [language], sufficient10;
            interpretation (functions_term (i x),predicates t) M [sufficient8] by MATCH_MP_TAC, sufficient9, hyp;
          qed by ASM_REWRITE_TAC [], hyp, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient8;
        qed by MATCH_MP_TAC INTERPRETATION_TERMVAL, sufficient7;
        valuation M (termval M v o i) [sufficient5] by REWRITE_TAC [valuation; o_THM], sufficient6;
        valuation M (termval M v o i) /\ p' IN s [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient5;
        holds M (termval M v o i) p' [sufficient3] by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient4;
      qed by ASM_REWRITE_TAC [HOLDS_FORMSUBST], hyp, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient3;
    end;
  qed by REPEAT STRIP_TAC, hyp, sufficient2;
  (forall v p.
       valuation M v /\
       (exists i p'.
            (p' IN s /\ (forall x. i x IN terms (FST (language t)))) /\
            p = formsubst i p')
       ==> holds M v p) <=>
  (forall v p. valuation M v /\ p IN s ==> holds M v p) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [satisfies; IN_ELIM_THM], sufficient;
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
(forall p. p IN s ==> qfree p) /\
(forall t.
     FINITE t /\ t SUBSET s
     ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
          interpretation (language ss) M /\
          ~(Dom M = {}) /\
          M satisfies t))
==> (exists C.
         interpretation (language ss) C /\
         canonical (language ss) C /\
         C satisfies s)
proof
  assume (forall p. p IN s ==> qfree p) /\
  (forall t.
       FINITE t /\ t SUBSET s
       ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            interpretation (language ss) M /\
            ~(Dom M = {}) /\
            M satisfies t)) [hyp];
  forall p. p IN s ==> qfree p [part] by MESON_TAC, hyp;
  forall t.
      FINITE t /\ t SUBSET s
      ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language ss) M /\
           ~(Dom M = {}) /\
           M satisfies t) [part2] by MESON_TAC, hyp;
  psatisfiable
  {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                    p IN s} [first]
  proof
    now [sufficient4]
      let u be form->bool;
      thus FINITE u /\
      u SUBSET
      {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                        p IN s}
      ==> psatisfiable u
      proof
        assume FINITE u /\
        u SUBSET
        {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                          p IN s} [hyp2];
        FINITE u [part3] by MESON_TAC, hyp2;
        u SUBSET
        {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                          p IN s} [part4] by MESON_TAC, hyp2;
        exists t.
            FINITE t /\
            t SUBSET s /\
            u SUBSET
            {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                              p IN t} [first2] by MATCH_MP_TAC
          (REWRITE_RULE [TAUT `(a ==> b ==> c) <=> a /\ b ==> c`]
             (GEN_ALL FINITE_SUBSET_INSTANCE)), hyp2;
        now [second]
          let t be form->bool;
          assume FINITE t [hyp3];
          assume t SUBSET s [hyp4];
          assume u SUBSET
          {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                            p IN t} [hyp5];
          thus psatisfiable u
          proof
            exists A. psatisfiable A /\ u SUBSET A [sufficient5]
            proof
              take {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                p IN t};
              FINITE t /\ t SUBSET s
              ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   interpretation (language ss) M /\ ~(Dom M = {}) /\ M satisfies t) [fact] by SPEC `t:form->bool`, part2;
              now [sufficient9]
                let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                assume interpretation (language ss) M [hyp6];
                assume ~(Dom M = {}) [hyp7];
                assume M satisfies t [hyp8];
                thus psatisfiable
                {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                  p IN t}
                proof
                  now [sufficient10]
                    let v be num->A;
                    assume valuation M v [hyp9];
                    thus psatisfiable
                    {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                      p IN t}
                    proof
                      forall p. p IN t ==> qfree p [first3] by ASM_MESON_TAC [SUBSET], part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                      M satisfies
                      {formsubst i p | p IN t /\ (forall x. i x IN terms (FST (language ss)))}
                      ==> psatisfiable
                          {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                            p IN t} [second2]
                      proof
                        assume M satisfies
                        {formsubst i p | p IN t /\ (forall x. i x IN terms (FST (language ss)))} [hyp10];
                        exists v.
                            forall p.
                                p IN
                                {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                                  p IN t}
                                ==> pholds v p [sufficient13]
                        proof
                          take prop_of_model M v;
                          (forall p.
                               p IN
                               {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                                 p IN t}
                               ==> qfree p) /\
                          M satisfies
                          {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                            p IN t} [sufficient16]
                          proof
                            thus forall p.
                                p IN
                                {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                                  p IN t}
                                ==> qfree p
                            proof
                              now [sufficient19]
                                let p' p be form;
                                let v' be num->term;
                                assume forall x. v' x IN terms (FST (language ss)) [hyp12];
                                assume p' IN t [hyp13];
                                assume p = formsubst v' p' [hyp14];
                                thus qfree p by (ASM_REWRITE_TAC [QFREE_FORMSUBST] THEN ASM_MESON_TAC [SUBSET]), part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, hyp12, hyp13, hyp14;
                              end;
                              forall p.
                                  (exists v p'.
                                       ((forall x. v x IN terms (FST (language ss))) /\ p' IN t) /\
                                       p = formsubst v p')
                                  ==> qfree p [sufficient18] by REPEAT STRIP_TAC, part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, sufficient19;
                            qed by REWRITE_TAC [IN_ELIM_THM], sufficient18;
                            thus M satisfies
                            {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                              p IN t}
                            proof
                              now [sufficient17]
                                assume M satisfies
                                {formsubst i p | (forall x. i x IN terms (FST (language ss))) /\ p IN t} [hyp11];
                                thus M satisfies
                                {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                                  p IN t} by ASM_REWRITE_TAC [CONJ_ACI], part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp11;
                              end;
                            qed by RULE_ASSUM_TAC (REWRITE_RULE [CONJ_ACI]), part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, sufficient17;
                          end;
                          (forall p.
                               p IN
                               {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                                 p IN t}
                               ==> qfree p) /\
                          M satisfies
                          {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                            p IN t} /\
                          valuation M v [sufficient15] by ASM_REWRITE_TAC [], part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, hyp10, sufficient16;
                          prop_of_model M v psatisfies
                          {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                            p IN t} [sufficient14] by MATCH_MP_TAC SATISFIES_PSATISFIES, sufficient15;
                        qed by REWRITE_TAC [GSYM psatisfies], sufficient14;
                      qed by REWRITE_TAC [psatisfiable], sufficient13;
                      M satisfies
                      {formsubst i p | p IN t /\ (forall x. i x IN terms (FST (language ss)))}
                      ==> psatisfiable
                          {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                            p IN t} [sufficient12] by SUBGOAL_THEN `!p. p IN t ==> qfree p`
                        (fun th -> REWRITE_TAC [th]), part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, first3, second2;
                      (interpretation (language ss) M
                       ==> (M satisfies
                            {formsubst i p | p IN t /\
                                             (forall x. i x IN terms (FST (language ss)))} <=>
                            M satisfies t))
                      ==> psatisfiable
                          {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                            p IN t} [sufficient11] by ASM_REWRITE_TAC [], part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient12;
                    qed by MP_TAC
                      (SPEC `ss:form->bool`
                         (SPEC `t:form->bool` (snd (SPEC_VAR SATISFIES_INSTANCES)))), part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient11;
                  end;
                qed by FIRST_ASSUM ((o) CHOOSE_TAC (MATCH_MP VALUATION_EXISTS)), part, part3, part4, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient10;
              end;
              (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language ss) M /\ ~(Dom M = {}) /\ M satisfies t)
              ==> psatisfiable
                  {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                    p IN t} [sufficient8] by STRIP_TAC, part, part3, part4, hyp3, hyp4, hyp5, sufficient9;
              (FINITE t /\ t SUBSET s
               ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                    interpretation (language ss) M /\ ~(Dom M = {}) /\ M satisfies t))
              ==> psatisfiable
                  {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                    p IN t} [sufficient7] by ASM_REWRITE_TAC [], part, part3, part4, hyp3, hyp4, hyp5, sufficient8;
              psatisfiable
              {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                                p IN t} [sufficient6] by MATCH_MP_TAC, sufficient7, fact;
            qed by ASM_REWRITE_TAC [], part, part2, part3, part4, hyp3, hyp4, hyp5, sufficient6;
          qed by MATCH_MP_TAC SATISFIABLE_MONO, sufficient5;
        end;
      qed by SUBGOAL_THEN
        `?t. FINITE(t) /\ t SUBSET s /\
                u SUBSET {formsubst v p |
                                    (!x. v x IN terms (FST (language ss))) /\
                                          p IN t}`
        STRIP_ASSUME_TAC, part, part2, part3, part4, first2, second;
    end;
    forall B.
        FINITE B /\
        B SUBSET
        {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                          p IN s}
        ==> psatisfiable B [sufficient3] by X_GEN_TAC `u:form->bool`, part, part2, sufficient4;
    forall B.
        FINITE B /\
        B SUBSET
        {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                          p IN s}
        ==> (exists v. forall p. p IN B ==> pholds v p) [sufficient2] by REWRITE_TAC [GSYM psatisfiable], sufficient3;
    exists v.
        forall p.
            p IN
            {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                              p IN s}
            ==> pholds v p [sufficient] by MATCH_MP_TAC COMPACT_PROP, sufficient2;
  qed by REWRITE_TAC [psatisfiable], sufficient;
  psatisfiable
  {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                    p IN s}
  ==> (exists C.
           interpretation (language ss) C /\
           canonical (language ss) C /\
           C satisfies s) [second3]
  proof
    (exists v.
         v psatisfies
         {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                           p IN s})
    ==> (exists C.
             interpretation (language ss) C /\
             canonical (language ss) C /\
             C satisfies s) [sufficient20]
    proof
      assume exists v.
          v psatisfies
          {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                            p IN s} [given2];
      consider d such that d psatisfies
      {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                        p IN s} [given_fact] by MESON_TAC, given2;
      take canon_of_prop (language ss) d;
      (forall p. p IN s ==> qfree p) /\
      d psatisfies
      {formsubst v' p | (forall x. v' x IN terms (FST (language ss))) /\
                        p IN s} [sufficient22] by ASM_REWRITE_TAC [], part, given_fact;
      canon_of_prop (language ss) d satisfies s [sufficient21] by MATCH_MP_TAC PSATISFIES_INSTANCES, sufficient22;
    qed by REWRITE_TAC [CANONICAL_CANON_OF_PROP; INTERPRETATION_CANON_OF_PROP], sufficient21;
  qed by REWRITE_TAC [psatisfiable; GSYM psatisfies], sufficient20;
qed by SUBGOAL_THEN
  `psatisfiable {formsubst v p | (!x. v x IN terms(FST(language ss))) /\
                                  p IN s}`
  MP_TAC, part, part2, first, second3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Tedious lemma about sublanguage.                                          *)
(* ------------------------------------------------------------------------- *)

let INTERPRETATION_RESTRICTLANGUAGE = Miz3_inline.prove
 (`!M s t. t SUBSET s /\ interpretation(language s) M
         ==> interpretation(language t) M`,
  ("@binding:Logic/canon.ml:324:4:INTERPRETATION_RESTRICTLANGUAGE:0", {miz|!(M:(?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool)) s t. (t SUBSET s /\ interpretation (language s) M
==> interpretation (language t) M)
proof
  let M be (?200475->bool)#(num->(?200475)list->?200475)#(num->(?200475)list->bool);
  let s t be form->bool;
  t SUBSET s
  ==> interpretation (language s) M
  ==> interpretation (language t) M [sufficient]
  proof
    assume t SUBSET s [hyp];
    t SUBSET s
    ==> UNIONS {functions_form f | f IN t} SUBSET
        UNIONS {functions_form f | f IN s} [sufficient5] by (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_UNIONS] THEN MESON_TAC []);
    UNIONS {functions_form f | f IN t} SUBSET
    UNIONS {functions_form f | f IN s} [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
    functions t SUBSET functions s [sufficient3] by REWRITE_TAC [functions], sufficient4;
    interpretation (functions s,predicates s) M
    ==> interpretation (functions t,predicates t) M [sufficient2] by MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE, sufficient3;
  qed by REWRITE_TAC [language], sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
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
  ("@binding:Logic/canon.ml:335:4:INTERPRETATION_EXTENDLANGUAGE:0", {miz|(!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 !s t.
     interpretation (language t) M /\ ~(Dom M = {}) /\ M satisfies t
     ==> (?M'.
              Dom M' = Dom M /\
              Pred M' = Pred M /\
              interpretation (language s) M' /\
              M' satisfies t)) [1]
proof
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   !s t.
       M satisfies t
       ==> ~(Dom M = {})
       ==> interpretation (language t) M
       ==> (?M'.
                Dom M' = Dom M /\
                Pred M' = Pred M /\
                interpretation (language s) M' /\
                M' satisfies t)) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    let s t be form->bool;
    assume M satisfies t [3];
    assume ~(Dom M = {}) [4];
    assume interpretation (language t) M [5];
    !f l.
    ALL (\x. x IN Dom M) l
    ==> f,LENGTH l IN functions s
    ==> (if f,LENGTH l IN functions t then Fun M f l else @a. a IN Dom M) IN
    Dom M [6]
    proof
      let f be num;
      let l be (A)list;
      assume ALL (\x. x IN Dom M) l [7];
      assume f,LENGTH l IN functions s [8];
      f,LENGTH l IN functions t ==> Fun M f l IN Dom M [9]
      proof
        assume f,LENGTH l IN functions t [10];
        f,LENGTH l IN functions t /\ ALL (\x. x IN Dom M) l [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [language; interpretation]))),5,4,3,8,7,10,11;
      ~(f,LENGTH l IN functions t) ==> (@a. a IN Dom M) IN Dom M [12]
      proof
        assume ~(f,LENGTH l IN functions t) [13];
        ?a. a IN Dom M [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),5,4,3,8,7,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,8,7,13,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,8,7,9,12;
    !f l.
    f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
    ==> (if f,LENGTH l IN functions t then Fun M f l else @a. a IN Dom M) IN
    Dom M [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,6;
    !v.
    (!p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
    (!p.
    (!x. v x IN Dom M) /\ p IN t
    ==> holds
       (Dom M,
        (\g zs.
             if g,LENGTH zs IN functions t
             then Fun M g zs
             else @a. a IN Dom M),
        Pred M)
       v
       p) [16]
    proof
      let v be num->A;
      !p.
          ((!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
          ((!x. v x IN Dom M) /\ p IN t
           ==> holds
               (Dom M,
                (\g zs.
                     if g,LENGTH zs IN functions t
                     then Fun M g zs
                     else @a. a IN Dom M),
                Pred M)
               v
               p) [17]
      proof
        let p be form;
        p IN t
        ==> (!x. v x IN Dom M)
        ==> holds M v p =
            holds
            (Dom M,
             (\g zs.
                  if g,LENGTH zs IN functions t
                  then Fun M g zs
                  else @a. a IN Dom M),
             Pred M)
            v
            p [18]
        proof
          assume p IN t [19];
          assume !x. v x IN Dom M [20];
          !f zs.
              f,LENGTH zs IN functions_form p
              ==> Fun M f zs =
                  (if f,LENGTH zs IN functions t
                   then Fun M f zs
                   else @a. a IN Dom M) [21]
          proof
            let f be num;
            let zs be (A)list;
            assume f,LENGTH zs IN functions_form p [22];
            f,LENGTH zs IN functions t ==> Fun M f zs = Fun M f zs [23]
            proof
              assume f,LENGTH zs IN functions t [24];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,20,19,22,24;
            ~(f,LENGTH zs IN functions t)
            ==> Fun M f zs = (@a. a IN Dom M) [25]
            proof
              assume ~(f,LENGTH zs IN functions t) [26];
              ~(?t'.
                    (?f. f IN t /\ t' = functions_form f) /\
                    f,LENGTH zs IN t')
              ==> Fun M f zs = (@a. a IN Dom M) [27]
              proof
                assume ~(?t'.
                             (?f. f IN t /\ t' = functions_form f) /\
                             f,LENGTH zs IN t') [28];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,20,19,22,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [functions; IN_UNIONS; IN_ELIM_THM])),5,4,3,20,19,22,26,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,20,19,22,23,25;
          Dom M =
          Dom
          (Dom M,
           (\g zs.
                if g,LENGTH zs IN functions t
                then Fun M g zs
                else @a. a IN Dom M),
           Pred M) /\
          (!P zs.
               Pred M P zs =
               Pred
               (Dom M,
                (\g zs.
                     if g,LENGTH zs IN functions t
                     then Fun M g zs
                     else @a. a IN Dom M),
                Pred M)
               P
               zs) /\
          (!f zs.
               f,LENGTH zs IN functions_form p
               ==> Fun M f zs =
                   Fun
                   (Dom M,
                    (\g zs.
                         if g,LENGTH zs IN functions t
                         then Fun M g zs
                         else @a. a IN Dom M),
                    Pred M)
                   f
                   zs) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF]),5,4,3,20,19,21;
          !v.
              holds M v p =
              holds
              (Dom M,
               (\g zs.
                    if g,LENGTH zs IN functions t
                    then Fun M g zs
                    else @a. a IN Dom M),
               Pred M)
              v
              p [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_FUNCTIONS),5,4,3,20,19,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),5,4,3,20,19,30;
        (!x. v x IN Dom M) /\ p IN t
        ==> holds M v p =
            holds
            (Dom M,
             (\g zs.
                  if g,LENGTH zs IN functions t
                  then Fun M g zs
                  else @a. a IN Dom M),
             Pred M)
            v
            p [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),5,4,3,31;
      (\p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
      (\p.
           (!x. v x IN Dom M) /\ p IN t
           ==> holds
               (Dom M,
                (\g zs.
                     if g,LENGTH zs IN functions t
                     then Fun M g zs
                     else @a. a IN Dom M),
                Pred M)
               v
               p) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABS_TAC),5,4,3,17;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,4,3,32;
    (\v. !p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
    (\v.
    !p.
    (!x. v x IN Dom M) /\ p IN t
    ==> holds
       (Dom M,
        (\g zs.
             if g,LENGTH zs IN functions t
             then Fun M g zs
             else @a. a IN Dom M),
        Pred M)
       v
       p) [33] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABS_TAC),5,4,3,16;
    (!v p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
    (!v p.
    (!x. v x IN Dom M) /\ p IN t
    ==> holds
    (Dom M,
    (\g zs.
         if g,LENGTH zs IN functions t
         then Fun M g zs
         else @a. a IN Dom M),
    Pred M)
    v
    p) [34] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),5,4,3,33;
    (!v p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p)
    ==> (!v p.
    (!x. v x IN Dom M) /\ p IN t
    ==> holds
       (Dom M,
        (\g zs.
             if g,LENGTH zs IN functions t
             then Fun M g zs
             else @a. a IN Dom M),
        Pred M)
       v
       p) [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),5,4,3,34;
    (!v p. valuation M v /\ p IN t ==> holds M v p)
    ==> (!v p.
    valuation
    (Dom M,
    (\g zs.
         if g,LENGTH zs IN functions t
         then Fun M g zs
         else @a. a IN Dom M),
    Pred M)
    v /\
    p IN t
    ==> holds
       (Dom M,
        (\g zs.
             if g,LENGTH zs IN functions t
             then Fun M g zs
             else @a. a IN Dom M),
        Pred M)
       v
       p) [36]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF]),5,4,3,35;
    (!v p. valuation M v /\ p IN t ==> holds M v p)
    ==> Dom M,
    (\g zs.
    if g,LENGTH zs IN functions t then Fun M g zs else @a. a IN Dom M),
    Pred M satisfies
    t [37]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [satisfies]),5,4,3,36;
    Dom M,
    (\g zs. if g,LENGTH zs IN functions t then Fun M g zs else @a. a IN Dom M),
    Pred M satisfies
    t [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [satisfies]))),5,4,3,37;
    (!f l.
    f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
    ==> (if f,LENGTH l IN functions t then Fun M f l else @a. a IN Dom M) IN
    Dom M) /\
    Dom M,
    (\g zs. if g,LENGTH zs IN functions t then Fun M g zs else @a. a IN Dom M),
    Pred M satisfies
    t [39] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,15,38;
    Dom
    (Dom M,
    (\g zs. if g,LENGTH zs IN functions t then Fun M g zs else @a. a IN Dom M),
    Pred M) =
    Dom M /\
    Pred
    (Dom M,
    (\g zs. if g,LENGTH zs IN functions t then Fun M g zs else @a. a IN Dom M),
    Pred M) =
    Pred M /\
    interpretation (language s)
    (Dom M,
    (\g zs. if g,LENGTH zs IN functions t then Fun M g zs else @a. a IN Dom M),
    Pred M) /\
    Dom M,
    (\g zs. if g,LENGTH zs IN functions t then Fun M g zs else @a. a IN Dom M),
    Pred M satisfies
    t [40]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF; interpretation; language]),5,4,3,39;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "Dom(M):A->bool,\n              (\\g zs. if (g,LENGTH zs) IN functions t then Fun(M) g zs\n                      else @a. a IN Dom(M)),\n              Pred(M)")),5,4,3,40;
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
(!t.
     FINITE t /\ t SUBSET s
     ==> (?M.
              interpretation (language s) M /\
              ~(Dom M = ({} :A->bool)) /\
              M satisfies t))
==> (?C.
         interpretation (language s) C /\
         ~(Dom C = ({} :term->bool)) /\
         C satisfies s) [1]
proof
  assume !t.
             FINITE t /\ t SUBSET s
             ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                  interpretation (language s) M /\
                  ~(Dom M = {}) /\
                  M satisfies t) [2];
  !u.
      u SUBSET {SKOLEM p | p IN s}
      ==> FINITE u
      ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language {SKOLEM p | p IN s}) M /\
           ~(Dom M = {}) /\
           M satisfies u) [3]
  proof
    let u be form->bool;
    assume u SUBSET {SKOLEM p | p IN s} [4];
    assume FINITE u [5];
    (FINITE u
    ==> u SUBSET {SKOLEM p | p IN s}
    ==> (?t. FINITE t /\ t SUBSET s /\ u = {SKOLEM p | p IN t}))
    ==> (?t. u = {SKOLEM p | p IN t} /\ FINITE t /\ t SUBSET s) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [CONJ_ACI]),2,5,4;
    ?t. u = {SKOLEM p | p IN t} /\ FINITE t /\ t SUBSET s [7] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "s:form->bool"; parse_term "u:form->bool"]
     FINITE_SUBSET_SKOLEM)),2,5,4,6;
    !t.
    t SUBSET s
    ==> FINITE t
    ==> {SKOLEM p | p IN t} SUBSET {SKOLEM p | p IN s}
    ==> FINITE {SKOLEM p | p IN t}
    ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    interpretation (language {SKOLEM p | p IN s}) M /\
    ~(Dom M = {}) /\
    M satisfies {SKOLEM p | p IN t}) [8]
    proof
      let t be form->bool;
      assume t SUBSET s [9];
      assume FINITE t [10];
      assume {SKOLEM p | p IN t} SUBSET {SKOLEM p | p IN s} [11];
      assume FINITE {SKOLEM p | p IN t} [12];
      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       M satisfies t
       ==> ~(Dom M = {})
       ==> interpretation (language s) M
       ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            interpretation (language {SKOLEM p | p IN s}) M /\
            ~(Dom M = {}) /\
            M satisfies {SKOLEM p | p IN t})) [13]
      proof
        let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
        assume M satisfies t [14];
        assume ~(Dom M = {}) [15];
        assume interpretation (language s) M [16];
        t SUBSET s /\ interpretation (language s) M [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,16,15,14;
        ?s. t SUBSET s /\ interpretation (language s) M [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:form->bool")),12,11,10,9,16,15,14,17;
        interpretation (language t) M [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_RESTRICTLANGUAGE),12,11,10,9,16,15,14,18;
        ~(Dom M = {}) /\ interpretation (language t) M /\ M satisfies t [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,16,15,14,19;
        (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~(Dom M = {}) /\
         interpretation (language t) M /\
         M satisfies t) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M:(A->bool)#(num->A list->A)#(num->A list->bool)")),12,11,10,9,16,15,14,20;
        (!(M0 :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         M0 satisfies {SKOLEM p | p IN t}
         ==> interpretation (language {SKOLEM p | p IN t}) M0
         ==> ~(Dom M0 = {})
         ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
              interpretation (language {SKOLEM p | p IN s}) M /\
              ~(Dom M = {}) /\
              M satisfies {SKOLEM p | p IN t})) [22]
        proof
          let M0 be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
          assume M0 satisfies {SKOLEM p | p IN t} [23];
          assume interpretation (language {SKOLEM p | p IN t}) M0 [24];
          assume ~(Dom M0 = {}) [25];
          !M1.
              M1 satisfies {SKOLEM p | p IN t}
              ==> interpretation (language {SKOLEM p | p IN s}) M1
              ==> Pred M1 = Pred M0
              ==> Dom M1 = Dom M0
              ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   interpretation (language {SKOLEM p | p IN s}) M /\
                   ~(Dom M = {}) /\
                   M satisfies {SKOLEM p | p IN t}) [26]
          proof
            let M1 be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
            assume M1 satisfies {SKOLEM p | p IN t} [27];
            assume interpretation (language {SKOLEM p | p IN s}) M1 [28];
            assume Pred M1 = Pred M0 [29];
            assume Dom M1 = Dom M0 [30];
            interpretation (language {SKOLEM p | p IN s}) M1 /\
            ~(Dom M1 = {}) /\
            M1 satisfies {SKOLEM p | p IN t} [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,16,15,14,25,24,23,30,29,28,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M1:(A->bool)#(num->A list->A)#(num->A list->bool)")),12,11,10,9,16,15,14,25,24,23,30,29,28,27,31;
          (?M'.
               Dom M' = Dom M0 /\
               Pred M' = Pred M0 /\
               interpretation (language {SKOLEM p | p IN s}) M' /\
               M' satisfies {SKOLEM p | p IN t})
          ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language {SKOLEM p | p IN s}) M /\
               ~(Dom M = {}) /\
               M satisfies {SKOLEM p | p IN t}) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN
     (parse_term "M1:(A->bool)#(num->A list->A)#(num->A list->bool)")
     STRIP_ASSUME_TAC)),12,11,10,9,16,15,14,25,24,23,26;
          (interpretation (language {SKOLEM p | p IN t}) M0 /\
           ~(Dom M0 = {}) /\
           M0 satisfies {SKOLEM p | p IN t}
           ==> (?M'.
                    Dom M' = Dom M0 /\
                    Pred M' = Pred M0 /\
                    interpretation (language {SKOLEM p | p IN s}) M' /\
                    M' satisfies {SKOLEM p | p IN t}))
          ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language {SKOLEM p | p IN s}) M /\
               ~(Dom M = {}) /\
               M satisfies {SKOLEM p | p IN t}) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,16,15,14,25,24,23,32;
          (!s t.
               interpretation (language t) M0 /\
               ~(Dom M0 = {}) /\
               M0 satisfies t
               ==> (?M'.
                        Dom M' = Dom M0 /\
                        Pred M' = Pred M0 /\
                        interpretation (language s) M' /\
                        M' satisfies t))
          ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language {SKOLEM p | p IN s}) M /\
               ~(Dom M = {}) /\
               M satisfies {SKOLEM p | p IN t}) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "{SKOLEM p | p IN s}"; parse_term "{SKOLEM p | p IN t}"]))),12,11,10,9,16,15,14,25,24,23,33;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPEC (parse_term "M0:(A->bool)#(num->A list->A)#(num->A list->bool)")
     INTERPRETATION_EXTENDLANGUAGE)),12,11,10,9,16,15,14,25,24,23,34;
        (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~(Dom M = {}) /\
         interpretation (language {SKOLEM p | p IN t}) M /\
         M satisfies {SKOLEM p | p IN t})
        ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             interpretation (language {SKOLEM p | p IN s}) M /\
             ~(Dom M = {}) /\
             M satisfies {SKOLEM p | p IN t}) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN
     (parse_term "M0:(A->bool)#(num->A list->A)#(num->A list->bool)")
     STRIP_ASSUME_TAC)),12,11,10,9,16,15,14,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(?M. ~(Dom M:A->bool = EMPTY) /\\\n           interpretation(language t) M /\\\n           M satisfies t)")
  ((o) MP_TAC (GEN_REWRITE_RULE I [SKOLEM_SATISFIABLE]))),12,11,10,9,16,15,14,21,35;
      (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       interpretation (language s) M /\ ~(Dom M = {}) /\ M satisfies t)
      ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language {SKOLEM p | p IN s}) M /\
           ~(Dom M = {}) /\
           M satisfies {SKOLEM p | p IN t}) [36] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN
     (parse_term "M:(A->bool)#(num->A list->A)#(num->A list->bool)")
     STRIP_ASSUME_TAC)),12,11,10,9,13;
      (FINITE t /\ t SUBSET s
       ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            interpretation (language s) M /\
            ~(Dom M = {}) /\
            M satisfies t))
      ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language {SKOLEM p | p IN s}) M /\
           ~(Dom M = {}) /\
           M satisfies {SKOLEM p | p IN t}) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,36;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "t:form->bool")))),2,12,11,10,9,37;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?t. (u = {SKOLEM p | p IN t}) /\\\n                      FINITE t /\\ t SUBSET s")
  (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))),2,5,4,7,8;
  !u.
      FINITE u /\ u SUBSET {SKOLEM p | p IN s}
      ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language {SKOLEM p | p IN s}) M /\
           ~(Dom M = {}) /\
           M satisfies u) [38]
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),2,3;
  (!u.
       FINITE u /\ u SUBSET {SKOLEM p | p IN s}
       ==> (?M.
                interpretation (language {SKOLEM p | p IN s}) M /\
                ~(Dom M = ({} :A->bool)) /\
                M satisfies u))
  ==> (?C.
           interpretation (language s) C /\
           ~(Dom C = ({} :term->bool)) /\
           C satisfies s) [39]
  proof
    assume !u.
               FINITE u /\ u SUBSET {SKOLEM p | p IN s}
               ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                    interpretation (language {SKOLEM p | p IN s}) M /\
                    ~(Dom M = {}) /\
                    M satisfies u) [40];
    !p' p. p = SKOLEM p' ==> p' IN s ==> qfree p [41]
    proof
      let p' p be form;
      assume p = SKOLEM p' [42];
      assume p' IN s [43];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SKOLEM_QFREE]),2,40,43,42;
    !p. (?p'. p' IN s /\ p = SKOLEM p') ==> qfree p [44]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),2,40,41;
    !p. p IN {SKOLEM p | p IN s} ==> qfree p [45]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),2,40,44;
    !y.
    (Dom y = terms (FST (language {SKOLEM p | p IN s})) /\
    (!f. Fun y f = Fn f)) /\
    interpretation (language {SKOLEM p | p IN s}) y /\
    y satisfies {SKOLEM p | p IN s}
    ==> ~(Dom y = {}) /\
    interpretation (language {SKOLEM p | p IN s}) y /\
    y satisfies {SKOLEM p | p IN s} [46]
    proof
      let y be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
      y satisfies {SKOLEM p | p IN s}
      ==> interpretation (language {SKOLEM p | p IN s}) y
      ==> (!f. Fun y f = Fn f)
      ==> Dom y = terms (FST (language {SKOLEM p | p IN s}))
      ==> ~(Dom y = {}) /\
          interpretation (language {SKOLEM p | p IN s}) y /\
          y satisfies {SKOLEM p | p IN s} [47]
      proof
        assume y satisfies {SKOLEM p | p IN s} [48];
        assume interpretation (language {SKOLEM p | p IN s}) y [49];
        assume !f. Fun y f = Fn f [50];
        assume Dom y = terms (FST (language {SKOLEM p | p IN s})) [51];
        ~(!x. ~terms (FST (language {SKOLEM p | s p})) x) [52]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [terms_RULES]),2,40,51,50,49,48;
        ~(terms (FST (language {SKOLEM p | p IN s})) = {}) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN]),2,40,51,50,49,48,52;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,40,51,50,49,48,53;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),2,40,47;
    !y.
    canonical (language {SKOLEM p | p IN s}) y /\
    interpretation (language {SKOLEM p | p IN s}) y /\
    y satisfies {SKOLEM p | p IN s}
    ==> ~(Dom y = {}) /\
    interpretation (language {SKOLEM p | p IN s}) y /\
    y satisfies {SKOLEM p | p IN s} [54]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [canonical]),2,40,46;
    (?C.
    canonical (language {SKOLEM p | p IN s}) C /\
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language {SKOLEM p | p IN s})
    C /\
    C satisfies {SKOLEM p | p IN s})
    ==> (?C.
    ~(Dom C = {}) /\
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language {SKOLEM p | p IN s})
    C /\
    C satisfies {SKOLEM p | p IN s}) [55]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(!y. p y ==> p' y)\\n     ==> (?x. p x) ==> (?x. p' x)\"),\n      (MESON_TAC [])) in\nMATCH_MP_TAC lemma"),2,40,54;
    (?C.
    canonical (language {SKOLEM p | p IN s}) C /\
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language {SKOLEM p | p IN s})
    C /\
    C satisfies {SKOLEM p | p IN s})
    ==> (?C.
    ~(Dom C = {}) /\
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language s)
    C /\
    C satisfies s) [56]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [SKOLEM_SATISFIABLE]),2,40,55;
    (?C.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language {SKOLEM p | p IN s})
    C /\
    canonical (language {SKOLEM p | p IN s}) C /\
    C satisfies {SKOLEM p | p IN s})
    ==> (?C.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language s)
    C /\
    ~(Dom C = {}) /\
    C satisfies s) [57]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [AC CONJ_ACI (parse_term "a /\\ b /\\ c <=> b /\\ a /\\ c")]),2,40,56;
    ((!p. p IN {SKOLEM p | p IN s} ==> qfree p)
    ==> (?C.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language {SKOLEM p | p IN s})
    C /\
    canonical (language {SKOLEM p | p IN s}) C /\
    C satisfies {SKOLEM p | p IN s}))
    ==> (?C.
    (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (language s)
    C /\
    ~(Dom C = {}) /\
    C satisfies s) [58] by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),2,40,45,57;
    ((!p. p IN {SKOLEM p | p IN s} ==> qfree p) /\
    (!t.
    FINITE t /\ t SUBSET {SKOLEM p | p IN s}
    ==> (?M.
         interpretation (language {SKOLEM p | p IN s}) M /\
         ~(Dom M = ({} :A->bool)) /\
         M satisfies t))
    ==> (?C.
    interpretation (language {SKOLEM p | p IN s}) C /\
    canonical (language {SKOLEM p | p IN s}) C /\
    C satisfies {SKOLEM p | p IN s}))
    ==> (?C.
    interpretation (language s) C /\
    ~(Dom C = ({} :term->bool)) /\
    C satisfies s) [59]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,40,58;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (INST
     [((parse_term "{SKOLEM p | p IN s}"), (parse_term "s:form->bool"));
     ((parse_term "{SKOLEM p | p IN s}"), (parse_term "ss:form->bool"))]
     COMPACT_CANON_QFREE)),2,40,59;
qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!u. FINITE u /\\ u SUBSET {SKOLEM p | p IN s}\n        ==> ?M. interpretation(language {SKOLEM p | p IN s}) M /\\\n                ~(Dom(M):A->bool = EMPTY) /\\\n                M satisfies u")
  ASSUME_TAC),2,38,39;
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
  ("@binding:Logic/canon.ml:440:4:CANON:0", {miz|forall M s.
    interpretation (language s) M /\
    ~(Dom M = ({} :A->bool)) /\
    (forall p. p IN s ==> qfree p) /\
    M satisfies s
    ==> (exists C.
             interpretation (language s) C /\
             ~(Dom C = ({} :term->bool)) /\
             C satisfies s)
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let s be form->bool;
  assume interpretation (language s) M /\
  ~(Dom M = {}) /\
  (forall p. p IN s ==> qfree p) /\
  M satisfies s [hyp];
  forall t.
      FINITE t /\ t SUBSET s
      ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language s) M /\
           ~(Dom M = {}) /\
           M satisfies t) [sufficient] by ASM_MESON_TAC [satisfies; SUBSET], hyp;
qed by MATCH_MP_TAC COMPACT_LS, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Conventional form of the LS theorem.                                      *)
(* ------------------------------------------------------------------------- *)

let term_of_num = new_definition
  `term_of_num n = (@t. num_of_term t = n)`;;

let TERM_OF_NUM = Miz3_inline.prove
 (`term_of_num(num_of_term t) = t`,
  ("@binding:Logic/canon.ml:458:4:TERM_OF_NUM:0", {miz|parameter t be term;
term_of_num (num_of_term t) = t by REWRITE_TAC [term_of_num; NUM_OF_TERM_INJ];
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
!v. (valuation (LOWMOD M) v
==> (forall t.
         termval (LOWMOD M) v t =
         num_of_term (termval M (term_of_num o v) t)))
proof
  let v be num->num;
  now [sufficient]
    assume forall x. exists t. t IN Dom M /\ v x = num_of_term t [hyp];
    thus forall t.
        termval (LOWMOD M) v t =
        num_of_term (termval M (term_of_num o v) t)
    proof
      (forall v'. v v' = num_of_term (term_of_num (v v'))) /\
      (forall s l.
           ALL
           (\t.
                termval (LOWMOD M) v t =
                num_of_term (termval M (term_of_num o v) t))
           l
           ==> Fun (LOWMOD M) s (MAP (termval (LOWMOD M) v) l) =
               num_of_term (Fun M s (MAP (termval M (term_of_num o v)) l))) [sufficient3]
      proof
        thus forall v'. v v' = num_of_term (term_of_num (v v')) by ASM_MESON_TAC [TERM_OF_NUM], hyp;
        thus forall s l.
            ALL
            (\t.
                 termval (LOWMOD M) v t =
                 num_of_term (termval M (term_of_num o v) t))
            l
            ==> Fun (LOWMOD M) s (MAP (termval (LOWMOD M) v) l) =
                num_of_term (Fun M s (MAP (termval M (term_of_num o v)) l))
        proof
          forall s l.
              ALL
              (\t.
                   termval (LOWMOD M) v t =
                   num_of_term (termval M (term_of_num o v) t))
              l
              ==> num_of_term
                  (Fun M s (MAP term_of_num (MAP (termval (LOWMOD M) v) l))) =
                  num_of_term (Fun M s (MAP (termval M (term_of_num o v)) l)) [sufficient5]
          proof
            let s be num;
            let l be (term)list;
            assume ALL
            (\t.
                 termval (LOWMOD M) v t =
                 num_of_term (termval M (term_of_num o v) t))
            l [hyp2];
            exists P.
                (forall x.
                     MEM x l /\ P x
                     ==> (\x.
                              (term_of_num o termval (LOWMOD M) v) x =
                              termval M (term_of_num o v) x)
                         x) /\
                ALL P l [sufficient10]
            proof
              take \t.
                  termval (LOWMOD M) v t =
                  num_of_term (termval M (term_of_num o v) t);
              forall x.
                  MEM x l /\
                  termval (LOWMOD M) v x =
                  num_of_term (termval M (term_of_num o v) x)
                  ==> (term_of_num o termval (LOWMOD M) v) x =
                      termval M (term_of_num o v) x [sufficient11]
              proof
                let x be term;
                assume MEM x l /\
                termval (LOWMOD M) v x = num_of_term (termval M (term_of_num o v) x) [hyp3];
              qed by ASM_REWRITE_TAC [o_THM; TERM_OF_NUM], hyp3;
            qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient11;
            ALL
            (\x.
                 (term_of_num o termval (LOWMOD M) v) x =
                 termval M (term_of_num o v) x)
            l [sufficient9] by MATCH_MP_TAC ALL_IMP, sufficient10;
            MAP (term_of_num o termval (LOWMOD M) v) l =
            MAP (termval M (term_of_num o v)) l [sufficient8] by MATCH_MP_TAC MAP_EQ, sufficient9;
            MAP term_of_num (MAP (termval (LOWMOD M) v) l) =
            MAP (termval M (term_of_num o v)) l [sufficient7] by REWRITE_TAC [GSYM MAP_o], sufficient8;
            Fun M s (MAP term_of_num (MAP (termval (LOWMOD M) v) l)) =
            Fun M s (MAP (termval M (term_of_num o v)) l) [sufficient6] by AP_TERM_TAC, sufficient7;
          qed by AP_TERM_TAC, sufficient6;
          forall s l.
              ALL
              (\t.
                   termval
                   ({num_of_term t | t IN Dom M},
                    (\g zs. num_of_term (Fun M g (MAP term_of_num zs))),
                    (\p zs. Pred M p (MAP term_of_num zs)))
                   v
                   t =
                   num_of_term (termval M (term_of_num o v) t))
              l
              ==> num_of_term
                  (Fun M s
                  (MAP term_of_num
                  (MAP
                   (termval
                    ({num_of_term t | t IN Dom M},
                     (\g zs. num_of_term (Fun M g (MAP term_of_num zs))),
                     (\p zs. Pred M p (MAP term_of_num zs)))
                   v)
                  l))) =
                  num_of_term (Fun M s (MAP (termval M (term_of_num o v)) l)) [sufficient4] by REWRITE_TAC [GSYM LOWMOD], sufficient5;
        qed by REWRITE_TAC [LOWMOD; Fun_DEF], sufficient4;
      end;
      (forall v'.
           termval (LOWMOD M) v (V v') =
           num_of_term (termval M (term_of_num o v) (V v'))) /\
      (forall s l.
           ALL
           (\t.
                termval (LOWMOD M) v t =
                num_of_term (termval M (term_of_num o v) t))
           l
           ==> termval (LOWMOD M) v (Fn s l) =
               num_of_term (termval M (term_of_num o v) (Fn s l))) [sufficient2] by REWRITE_TAC [termval; o_THM], sufficient3;
    qed by MATCH_MP_TAC term_INDUCT, sufficient2;
  end;
qed by DISCH_THEN
  ((o) ASSUME_TAC (REWRITE_RULE [valuation; LOWMOD; Dom_DEF; IN_ELIM_THM])), sufficient;
|miz}));;

let LOWMOD_HOLDS = Miz3_inline.prove
 (`!p v. valuation (LOWMOD M) v
         ==> (holds (LOWMOD M) v p <=> holds M (term_of_num o v) p)`,
  ("@binding:Logic/canon.ml:488:4:LOWMOD_HOLDS:0", {miz|parameter M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
!p v.
    valuation (LOWMOD M) v
    ==> holds (LOWMOD M) v p = holds M (term_of_num o v) p [1]
proof
  !a0 v a1.
      valuation (LOWMOD M) v
      ==> Pred (LOWMOD M) a0 (MAP (termval (LOWMOD M) v) a1) =
          Pred M a0 (MAP (termval M (term_of_num o v)) a1) [2]
  proof
    let a0 be num;
    let v be num->num;
    let a1 be (term)list;
    assume valuation (LOWMOD M) v [3];
    !x. term_of_num (termval (LOWMOD M) v x) = termval M (term_of_num o v) x [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LOWMOD_TERMVAL; TERM_OF_NUM]),3;
    term_of_num o termval (LOWMOD M) v = termval M (term_of_num o v) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),3,4;
    MAP (term_of_num o termval (LOWMOD M) v) = MAP (termval M (term_of_num o v)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,5;
    MAP (term_of_num o termval (LOWMOD M) v) a1 =
    MAP (termval M (term_of_num o v)) a1 [7]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),3,6;
    MAP term_of_num (MAP (termval (LOWMOD M) v) a1) =
    MAP (termval M (term_of_num o v)) a1 [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM MAP_o]),3,7;
    Pred M a0 (MAP term_of_num (MAP (termval (LOWMOD M) v) a1)) =
    Pred M a0 (MAP (termval M (term_of_num o v)) a1) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),3,8;
    Pred M a0
    (MAP term_of_num
    (MAP
    (termval
    ({num_of_term t | t IN Dom M},
    (\g zs. num_of_term (Fun M g (MAP term_of_num zs))),
    (\p zs. Pred M p (MAP term_of_num zs)))
    v)
    a1)) =
    Pred M a0 (MAP (termval M (term_of_num o v)) a1) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM LOWMOD]),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LOWMOD; Pred_DEF]),3,10;
  !a0 a1 v.
      valuation (LOWMOD M) v
      ==> Pred (LOWMOD M) a0 (MAP (termval (LOWMOD M) v) a1) =
          Pred M a0 (MAP (termval M (term_of_num o v)) a1) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !a0 a1.
      (!v.
           valuation (LOWMOD M) v
           ==> holds (LOWMOD M) v a0 = holds M (term_of_num o v) a0) /\
      (!v.
           valuation (LOWMOD M) v
           ==> holds (LOWMOD M) v a1 = holds M (term_of_num o v) a1)
      ==> (!v.
               valuation (LOWMOD M) v
               ==> (holds (LOWMOD M) v a0 ==> holds (LOWMOD M) v a1) =
                   (holds M (term_of_num o v) a0
                    ==> holds M (term_of_num o v) a1)) [12]
    from MESON_TAC [];
  !a0 v a1.
      valuation (LOWMOD M) v
      ==> (!v.
               valuation (LOWMOD M) v
               ==> holds (LOWMOD M) v a1 = holds M (term_of_num o v) a1)
      ==> (!a.
               a IN Dom (LOWMOD M)
               ==> holds (LOWMOD M) (valmod (a0,a) v) a1) =
          (!a.
               a IN Dom M
               ==> holds M (valmod (a0,a) (term_of_num o v)) a1) [13]
  proof
    let a0 be num;
    let v be num->num;
    let a1 be form;
    assume valuation (LOWMOD M) v [14];
    assume !v.
               valuation (LOWMOD M) v
               ==> holds (LOWMOD M) v a1 = holds M (term_of_num o v) a1 [15];
    !a.
    a IN {num_of_term t | t IN Dom M}
    ==> valuation (LOWMOD M) (valmod (a0,a) v) [16]
    proof
      let a be num;
      (!x. ?t. t IN Dom M /\ v x = num_of_term t)
      ==> (!v.
               (!x. ?t. t IN Dom M /\ v x = num_of_term t)
               ==> holds
                   ({num_of_term t | t IN Dom M},
                    (\g zs. num_of_term (Fun M g (MAP term_of_num zs))),
                    (\p zs. Pred M p (MAP term_of_num zs)))
                   v
                   a1 =
                   holds M (term_of_num o v) a1)
      ==> (?t. t IN Dom M /\ a = num_of_term t)
      ==> (!x.
               (x = a0 ==> (?t. t IN Dom M /\ a = num_of_term t)) /\
               (~(x = a0) ==> (?t. t IN Dom M /\ v x = num_of_term t))) [17]
      proof
        assume !x. ?t. t IN Dom M /\ v x = num_of_term t [18];
        assume !v.
                   (!x. ?t. t IN Dom M /\ v x = num_of_term t)
                   ==> holds
                       ({num_of_term t | t IN Dom M},
                        (\g zs.
                             num_of_term (Fun M g (MAP term_of_num zs))),
                        (\p zs. Pred M p (MAP term_of_num zs)))
                       v
                       a1 =
                       holds M (term_of_num o v) a1 [19];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),19,18;
      (?t. t IN Dom M /\ a = num_of_term t)
      ==> (!x.
               (x = a0 ==> (?t. t IN Dom M /\ a = num_of_term t)) /\
               (~(x = a0) ==> (?t. t IN Dom M /\ v x = num_of_term t))) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation; LOWMOD; Dom_DEF; IN_ELIM_THM])),15,14,17;
      a IN {num_of_term t | t IN Dom M}
      ==> (!x.
               (x = a0 ==> a IN {num_of_term t | t IN Dom M}) /\
               (~(x = a0) ==> v x IN {num_of_term t | t IN Dom M})) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),15,14,20;
      a IN {num_of_term t | t IN Dom M}
      ==> (!x.
               (if x = a0 then a else v x) IN
               {num_of_term t | t IN Dom M}) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV)),15,14,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [valuation; valmod; LOWMOD; Dom_DEF]),15,14,22;
    !P.
    (!a. (?t. t IN Dom M /\ a = num_of_term t) ==> P a) =
    (!a. a IN Dom M ==> P (num_of_term a)) [23]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),15,14;
    !P.
    (!a. a IN {num_of_term t | t IN Dom M} ==> P a) =
    (!a. a IN Dom M ==> P (num_of_term a)) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),15,14,23;
    !a.
    (a IN Dom M ==> holds M (term_of_num o valmod (a0,num_of_term a) v) a1) =
    (a IN Dom M ==> holds M (valmod (a0,a) (term_of_num o v)) a1) [25]
    proof
      let a be term;
      a IN Dom M
      ==> holds M (term_of_num o valmod (a0,num_of_term a) v) a1 =
          holds M (valmod (a0,a) (term_of_num o v)) a1 [26]
      proof
        assume a IN Dom M [27];
        !x.
            term_of_num (if x = a0 then num_of_term a else v x) =
            (if x = a0 then a else term_of_num (v x)) [28]
        proof
          let x be num;
          x = a0
          ==> term_of_num (num_of_term a) =
              (if T then a else term_of_num (v x)) [29]
          proof
            assume x = a0 [30];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [TERM_OF_NUM]),15,14,27,30;
          ~(x = a0)
          ==> term_of_num (v x) = (if F then a else term_of_num (v x)) [31]
          proof
            assume ~(x = a0) [32];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [TERM_OF_NUM]),15,14,27,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),15,14,27,29,31;
        term_of_num o valmod (a0,num_of_term a) v =
        valmod (a0,a) (term_of_num o v) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod; FUN_EQ_THM; o_THM]),15,14,27,28;
        holds M (term_of_num o valmod (a0,num_of_term a) v) =
        holds M (valmod (a0,a) (term_of_num o v)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),15,14,27,33;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_THM_TAC),15,14,27,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),15,14,26;
    (\a. a IN Dom M ==> holds M (term_of_num o valmod (a0,num_of_term a) v) a1) =
    (\a. a IN Dom M ==> holds M (valmod (a0,a) (term_of_num o v)) a1) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),15,14,25;
    (!a. a IN Dom M ==> holds M (term_of_num o valmod (a0,num_of_term a) v) a1) =
    (!a. a IN Dom M ==> holds M (valmod (a0,a) (term_of_num o v)) a1) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),15,14,35;
    (!a.
    a IN {num_of_term t | t IN Dom M}
    ==> holds M (term_of_num o valmod (a0,a) v) a1) =
    (!a. a IN Dom M ==> holds M (valmod (a0,a) (term_of_num o v)) a1) [37] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!P. (!a. a IN {num_of_term t | t IN Dom(M)} ==> P(a)) <=>\n                      (!a. a IN Dom(M) ==> P(num_of_term a))")
  (fun th -> REWRITE_TAC [th])),15,14,24,36;
    (!a.
    a IN {num_of_term t | t IN Dom M}
    ==> valuation (LOWMOD M) (valmod (a0,a) v))
    ==> (!a.
    a IN {num_of_term t | t IN Dom M}
    ==> holds (LOWMOD M) (valmod (a0,a) v) a1) =
    (!a. a IN Dom M ==> holds M (valmod (a0,a) (term_of_num o v)) a1) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> ASM_SIMP_TAC [th])),15,14,37;
    (!a.
    a IN {num_of_term t | t IN Dom M}
    ==> holds (LOWMOD M) (valmod (a0,a) v) a1) =
    (!a. a IN Dom M ==> holds M (valmod (a0,a) (term_of_num o v)) a1) [39] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a. a IN {num_of_term t | t IN Dom M}\n                      ==> valuation (LOWMOD M) (valmod (a0:num,a) v)")
  MP_TAC),15,14,16,38;
    (!a.
    a IN {num_of_term t | t IN Dom M}
    ==> holds
    ({num_of_term t | t IN Dom M},
    (\g zs. num_of_term (Fun M g (MAP term_of_num zs))),
    (\p zs. Pred M p (MAP term_of_num zs)))
    (valmod (a0,a) v)
    a1) =
    (!a. a IN Dom M ==> holds M (valmod (a0,a) (term_of_num o v)) a1) [40]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM LOWMOD]),15,14,39;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Dom_DEF; LOWMOD]),15,14,40;
  !a0 a1.
      (!v.
           valuation (LOWMOD M) v
           ==> holds (LOWMOD M) v a1 = holds M (term_of_num o v) a1)
      ==> (!v.
               valuation (LOWMOD M) v
               ==> (!a.
                        a IN Dom (LOWMOD M)
                        ==> holds (LOWMOD M) (valmod (a0,a) v) a1) =
                   (!a.
                        a IN Dom M
                        ==> holds M (valmod (a0,a) (term_of_num o v))
                            a1)) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),13;
  (!a0 a1 v.
       valuation (LOWMOD M) v
       ==> Pred (LOWMOD M) a0 (MAP (termval (LOWMOD M) v) a1) =
           Pred M a0 (MAP (termval M (term_of_num o v)) a1)) /\
  (!a0 a1.
       (!v.
            valuation (LOWMOD M) v
            ==> holds (LOWMOD M) v a0 = holds M (term_of_num o v) a0) /\
       (!v.
            valuation (LOWMOD M) v
            ==> holds (LOWMOD M) v a1 = holds M (term_of_num o v) a1)
       ==> (!v.
                valuation (LOWMOD M) v
                ==> (holds (LOWMOD M) v a0 ==> holds (LOWMOD M) v a1) =
                    (holds M (term_of_num o v) a0
                     ==> holds M (term_of_num o v) a1))) /\
  (!a0 a1.
       (!v.
            valuation (LOWMOD M) v
            ==> holds (LOWMOD M) v a1 = holds M (term_of_num o v) a1)
       ==> (!v.
                valuation (LOWMOD M) v
                ==> (!a.
                         a IN Dom (LOWMOD M)
                         ==> holds (LOWMOD M) (valmod (a0,a) v) a1) =
                    (!a.
                         a IN Dom M
                         ==> holds M (valmod (a0,a) (term_of_num o v))
                             a1))) [42]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),11,12,41;
  (!v.
       valuation (LOWMOD M) v
       ==> holds (LOWMOD M) v False = holds M (term_of_num o v) False) /\
  (!a0 a1 v.
       valuation (LOWMOD M) v
       ==> holds (LOWMOD M) v (Atom a0 a1) =
           holds M (term_of_num o v) (Atom a0 a1)) /\
  (!a0 a1.
       (!v.
            valuation (LOWMOD M) v
            ==> holds (LOWMOD M) v a0 = holds M (term_of_num o v) a0) /\
       (!v.
            valuation (LOWMOD M) v
            ==> holds (LOWMOD M) v a1 = holds M (term_of_num o v) a1)
       ==> (!v.
                valuation (LOWMOD M) v
                ==> holds (LOWMOD M) v (a0 --> a1) =
                    holds M (term_of_num o v) (a0 --> a1))) /\
  (!a0 a1.
       (!v.
            valuation (LOWMOD M) v
            ==> holds (LOWMOD M) v a1 = holds M (term_of_num o v) a1)
       ==> (!v.
                valuation (LOWMOD M) v
                ==> holds (LOWMOD M) v (!! a0 a1) =
                    holds M (term_of_num o v) (!! a0 a1))) [43]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),42;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),43;
|miz}));;

let LOWMOD_INTERPRETATION = Miz3_inline.prove
 (`!L M. interpretation L (LOWMOD M) = interpretation L M`,
  ("@binding:Logic/canon.ml:521:4:LOWMOD_INTERPRETATION:0", {miz|!L M. interpretation L (LOWMOD M) = interpretation L M [1]
proof
  !P (x :term). (?y. P y /\ (x :term) = y) = P (x :term) [2]
    by MESON_TAC [];
  !P x. (num_of_term x IN {num_of_term y | P y}) = (x IN P) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; IN; NUM_OF_TERM_INJ]),2;
  !p1 p1'' p1'.
      (!(f :num) l.
           (f :num),LENGTH l IN p1 /\
           ALL (\x. x IN {num_of_term t | t IN p1'}) l
           ==> p1'' (f :num) (MAP term_of_num l) IN (\t. t IN p1')) =
      (!(f :num) l.
           (f :num),LENGTH l IN p1 /\ ALL (\x. x IN p1') l
           ==> p1'' (f :num) l IN p1') [4]
  proof
    let p1 be num#num->bool;
    let p1'' be num->(term)list->term;
    let p1' be term->bool;
    !f.
    (!l.
    f,LENGTH l IN p1 /\ ALL (\x. x IN {num_of_term t | t IN p1'}) l
    ==> p1'' f (MAP term_of_num l) IN (\t. t IN p1')) =
    (!l. f,LENGTH l IN p1 /\ ALL (\x. x IN p1') l ==> p1'' f l IN p1') [5]
    proof
      let f be num;
      (!l.
           f,LENGTH l IN p1 /\
           ALL (\x. x IN {num_of_term t | t IN p1'}) l
           ==> p1'' f (MAP term_of_num l) IN (\t. t IN p1'))
      ==> (!l.
               f,LENGTH l IN p1 /\ ALL (\x. x IN p1') l
               ==> p1'' f l IN p1') [6]
      proof
        assume !l.
                   f,LENGTH l IN p1 /\
                   ALL (\x. x IN {num_of_term t | t IN p1'}) l
                   ==> p1'' f (MAP term_of_num l) IN (\t. t IN p1') [7];
        f,0 IN p1 ==> p1'' f [] IN p1' [8]
        proof
          assume f,0 IN p1 [9];
          p1'' f [] IN (\t. t IN p1') ==> p1'' f [] IN p1' [10]
            by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [IN]),9;
          (f,LENGTH ([] :(num)list) IN p1 /\
           ALL (\x. x IN {num_of_term t | t IN p1'}) ([] :(num)list)
           ==> p1'' f (MAP term_of_num ([] :(num)list)) IN
               (\t. t IN p1'))
          ==> p1'' f [] IN p1' [11]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL; MAP; LENGTH]),9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "[] :num list")))),7,9,11;
        f,LENGTH ([] :(term)list) IN p1 /\
        ALL (\x. x IN p1') ([] :(term)list)
        ==> p1'' f ([] :(term)list) IN p1' [12]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP; LENGTH]),7,8;
        !h t.
            (f,LENGTH t IN p1 /\ ALL (\x. x IN p1') t
             ==> p1'' f t IN p1')
            ==> f,LENGTH (CONS h t) IN p1 /\
                ALL (\x. x IN p1') (CONS h t)
            ==> p1'' f (CONS h t) IN p1' [13]
        proof
          let h be term;
          let t be (term)list;
          assume f,LENGTH t IN p1 /\ ALL (\x. x IN p1') t
                 ==> p1'' f t IN p1' [14];
          ALL (\x. x IN p1') t
          ==> h IN p1'
          ==> f,SUC (LENGTH t) IN p1
          ==> p1'' f (CONS h t) IN p1' [15]
          proof
            assume ALL (\x. x IN p1') t [16];
            assume h IN p1' [17];
            assume f,SUC (LENGTH t) IN p1 [18];
            ?t. t IN p1' /\ num_of_term h = num_of_term t [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),14,18,17,16;
            !x. MEM x t /\ x IN p1' ==> (?t. t IN p1' /\ x = t) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),14,18,17,16;
            !x.
                MEM x t /\ x IN p1'
                ==> ((\x. ?t. t IN p1' /\ x = num_of_term t) o
                     num_of_term)
                    x [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; NUM_OF_TERM_INJ]),14,18,17,16,20;
            (!x.
                 MEM x t /\ (\x. x IN p1') x
                 ==> ((\x. ?t. t IN p1' /\ x = num_of_term t) o
                      num_of_term)
                     x) /\
            ALL (\x. x IN p1') t [22]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),14,18,17,16,21;
            ?P.
                (!x.
                     MEM x t /\ P x
                     ==> ((\x. ?t. t IN p1' /\ x = num_of_term t) o
                          num_of_term)
                         x) /\
                ALL P t [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) EXISTS_TAC lhand) concl)),14,18,17,16,22;
            ALL ((\x. ?t. t IN p1' /\ x = num_of_term t) o num_of_term)
            t [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),14,18,17,16,23;
            (?t. t IN p1' /\ num_of_term h = num_of_term t) /\
            ALL ((\x. ?t. t IN p1' /\ x = num_of_term t) o num_of_term)
            t [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),14,18,17,16,19,24;
            p1'' f (CONS h (MAP (\x. x) t)) IN p1'
            ==> p1'' f (CONS h t) IN p1' [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [MAP_EQ_DEGEN; ALL_T]),14,18,17,16;
            p1'' f
            (CONS (term_of_num (num_of_term h))
            (MAP term_of_num (MAP num_of_term t))) IN
            p1'
            ==> p1'' f (CONS h t) IN p1' [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TERM_OF_NUM; GSYM MAP_o; o_DEF]),14,18,17,16,26;
            ((?t. t IN p1' /\ num_of_term h = num_of_term t) /\
             ALL
             ((\x. ?t. t IN p1' /\ x = num_of_term t) o num_of_term)
             t
             ==> p1'' f
                 (CONS (term_of_num (num_of_term h))
                 (MAP term_of_num (MAP num_of_term t))) IN
                 p1')
            ==> p1'' f (CONS h t) IN p1' [28] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),14,18,17,16,25,27;
            (num_of_term h IN {num_of_term t | t IN p1'} /\
             ALL (\x. x IN {num_of_term t | t IN p1'})
             (MAP num_of_term t)
             ==> p1'' f
                 (CONS (term_of_num (num_of_term h))
                 (MAP term_of_num (MAP num_of_term t))) IN
                 (\t. t IN p1'))
            ==> p1'' f (CONS h t) IN p1' [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP; IN_ELIM_THM]),14,18,17,16,28;
            (f,LENGTH (CONS (num_of_term h) (MAP num_of_term t)) IN p1 /\
             ALL (\x. x IN {num_of_term t | t IN p1'})
             (CONS (num_of_term h) (MAP num_of_term t))
             ==> p1'' f
                 (MAP term_of_num
                 (CONS (num_of_term h) (MAP num_of_term t))) IN
                 (\t. t IN p1'))
            ==> p1'' f (CONS h t) IN p1' [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL; MAP; LENGTH; LENGTH_MAP]),14,18,17,16,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "CONS (num_of_term h) (MAP num_of_term t)")))),7,14,18,17,16,30;
          f,SUC (LENGTH t) IN p1 /\ h IN p1' /\ ALL (\x. x IN p1') t
          ==> p1'' f (CONS h t) IN p1' [31]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),7,14,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; MAP; LENGTH]),7,14,31;
      qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,12,13;
      (!l.
           f,LENGTH l IN p1 /\ ALL (\x. x IN p1') l ==> p1'' f l IN p1')
      ==> (!l.
               f,LENGTH l IN p1 /\
               ALL (\x. x IN {num_of_term t | t IN p1'}) l
               ==> p1'' f (MAP term_of_num l) IN (\t. t IN p1')) [32]
      proof
        assume !l.
                   f,LENGTH l IN p1 /\ ALL (\x. x IN p1') l
                   ==> p1'' f l IN p1' [33];
        f,0 IN p1 ==> p1'' f [] IN (\t. t IN p1') [34]
        proof
          assume f,0 IN p1 [35];
          p1'' f [] IN p1' ==> p1'' f [] IN (\t. t IN p1') [36]
            by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [IN]),35;
          (f,LENGTH ([] :(term)list) IN p1 /\
           ALL (\x. x IN p1') ([] :(term)list)
           ==> p1'' f ([] :(term)list) IN p1')
          ==> p1'' f ([] :(term)list) IN (\t. t IN p1') [37]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ALL; MAP; LENGTH]),35,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "[] :term list")))),33,35,37;
        f,LENGTH ([] :(num)list) IN p1 /\
        ALL (\x. x IN {num_of_term t | t IN p1'}) ([] :(num)list)
        ==> p1'' f (MAP term_of_num ([] :(num)list)) IN (\t. t IN p1') [38]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP; LENGTH]),33,34;
        !h t.
            (f,LENGTH t IN p1 /\
             ALL (\x. x IN {num_of_term t | t IN p1'}) t
             ==> p1'' f (MAP term_of_num t) IN (\t. t IN p1'))
            ==> f,LENGTH (CONS h t) IN p1 /\
                ALL (\x. x IN {num_of_term t | t IN p1'}) (CONS h t)
            ==> p1'' f (MAP term_of_num (CONS h t)) IN (\t. t IN p1') [39]
        proof
          let h be num;
          let t be (num)list;
          assume f,LENGTH t IN p1 /\
                 ALL (\x. x IN {num_of_term t | t IN p1'}) t
                 ==> p1'' f (MAP term_of_num t) IN (\t. t IN p1') [40];
          ALL (\x. x IN {num_of_term t | t IN p1'}) t
          ==> h IN {num_of_term t | t IN p1'}
          ==> f,SUC (LENGTH t) IN p1
          ==> p1'' f (CONS (term_of_num h) (MAP term_of_num t)) IN
              (\t. t IN p1') [41]
          proof
            assume ALL (\x. x IN {num_of_term t | t IN p1'}) t [42];
            assume h IN {num_of_term t | t IN p1'} [43];
            assume f,SUC (LENGTH t) IN p1 [44];
            ALL (\x. ?t. t IN p1' /\ x = num_of_term t) t
            ==> (?t. t IN p1' /\ h = num_of_term t)
            ==> f,SUC (LENGTH t) IN p1
            ==> (f,LENGTH t IN p1 /\
                 ALL (\x. ?t. t IN p1' /\ x = num_of_term t) t
                 ==> p1'' f (MAP term_of_num t) IN p1')
            ==> term_of_num h IN p1' [45]
            proof
              assume ALL (\x. ?t. t IN p1' /\ x = num_of_term t) t [46];
              assume ?t. t IN p1' /\ h = num_of_term t [47];
              assume f,SUC (LENGTH t) IN p1 [48];
              assume f,LENGTH t IN p1 /\
                     ALL (\x. ?t. t IN p1' /\ x = num_of_term t) t
                     ==> p1'' f (MAP term_of_num t) IN p1' [49];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [TERM_OF_NUM]),49,48,47,46;
            term_of_num h IN p1' [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_ELIM_THM])),40,44,43,42,45;
            !x.
                MEM x t /\ (?t. t IN p1' /\ x = num_of_term t)
                ==> term_of_num x IN p1' [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [TERM_OF_NUM]),40,44,43,42;
            !x.
                MEM x t /\ x IN {num_of_term t | t IN p1'}
                ==> ((\x. x IN p1') o term_of_num) x [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; o_THM]),40,44,43,42,51;
            (!x.
                 MEM x t /\ (\x. x IN {num_of_term t | t IN p1'}) x
                 ==> ((\x. x IN p1') o term_of_num) x) /\
            ALL (\x. x IN {num_of_term t | t IN p1'}) t [53]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),40,44,43,42,52;
            ?P.
                (!x.
                     MEM x t /\ P x
                     ==> ((\x. x IN p1') o term_of_num) x) /\
                ALL P t [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) EXISTS_TAC lhand) concl)),40,44,43,42,53;
            ALL ((\x. x IN p1') o term_of_num) t [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),40,44,43,42,54;
            ALL (\x. x IN p1') (MAP term_of_num t) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),40,44,43,42,55;
            term_of_num h IN p1' /\
            ALL (\x. x IN p1') (MAP term_of_num t) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),40,44,43,42,50,56;
            p1'' f (CONS (term_of_num h) (MAP term_of_num t)) IN p1'
            ==> p1'' f (CONS (term_of_num h) (MAP term_of_num t)) IN
                (\t. t IN p1') [58]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [IN]),40,44,43,42;
            (term_of_num h IN p1' /\
             ALL (\x. x IN p1') (MAP term_of_num t)
             ==> p1'' f (CONS (term_of_num h) (MAP term_of_num t)) IN
                 p1')
            ==> p1'' f (CONS (term_of_num h) (MAP term_of_num t)) IN
                (\t. t IN p1') [59] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),40,44,43,42,57,58;
            (f,LENGTH (CONS (term_of_num h) (MAP term_of_num t)) IN p1 /\
             ALL (\x. x IN p1')
             (CONS (term_of_num h) (MAP term_of_num t))
             ==> p1'' f (CONS (term_of_num h) (MAP term_of_num t)) IN
                 p1')
            ==> p1'' f (CONS (term_of_num h) (MAP term_of_num t)) IN
                (\t. t IN p1') [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL; MAP; LENGTH; LENGTH_MAP]),40,44,43,42,59;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "CONS (term_of_num h) (MAP term_of_num t)")))),33,40,44,43,42,60;
          f,SUC (LENGTH t) IN p1 /\
          h IN {num_of_term t | t IN p1'} /\
          ALL (\x. x IN {num_of_term t | t IN p1'}) t
          ==> p1'' f (CONS (term_of_num h) (MAP term_of_num t)) IN
              (\t. t IN p1') [61]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),33,40,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL; MAP; LENGTH]),33,40,61;
      qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),33,38,39;
    qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),6,32;
    (\f.
    !l.
    f,LENGTH l IN p1 /\ ALL (\x. x IN {num_of_term t | t IN p1'}) l
    ==> p1'' f (MAP term_of_num l) IN (\t. t IN p1')) =
    (\f. !l. f,LENGTH l IN p1 /\ ALL (\x. x IN p1') l ==> p1'' f l IN p1') [62]
      by MIZ3_HOL_BRANCHES [] 1 (ABS_TAC),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),62;
  !p1 p1' p1''.
      (!(f :num) l.
           (f :num),LENGTH l IN p1 /\
           ALL (\x. x IN {num_of_term t | t IN p1'}) l
           ==> p1'' (f :num) (MAP term_of_num l) IN (\t. t IN p1')) =
      (!(f :num) l.
           (f :num),LENGTH l IN p1 /\ ALL (\x. x IN p1') l
           ==> p1'' (f :num) l IN p1') [63]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),4;
  !p1 p1' p1''.
      (!(f :num) l.
           (f :num),LENGTH l IN p1 /\
           ALL (\x. x IN {num_of_term t | t IN p1'}) l
           ==> num_of_term (p1'' (f :num) (MAP term_of_num l)) IN
               {num_of_term t | t IN p1'}) =
      (!(f :num) l.
           (f :num),LENGTH l IN p1 /\ ALL (\x. x IN p1') l
           ==> p1'' (f :num) l IN p1') [64] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term "!P x. num_of_term x IN {num_of_term y | P y} <=> x IN P")
  (fun th -> REWRITE_TAC [th])),3,63;
  !p1 p1' p1'' p2.
      (!f l.
           f,LENGTH l IN p1 /\
           ALL (\x. x IN Dom (LOWMOD (p1',p1'',p2))) l
           ==> Fun (LOWMOD (p1',p1'',p2)) f l IN
               Dom (LOWMOD (p1',p1'',p2))) =
      (!f l.
           f,LENGTH l IN p1 /\ ALL (\x. x IN Dom (p1',p1'',p2)) l
           ==> Fun (p1',p1'',p2) f l IN Dom (p1',p1'',p2)) [65]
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
  ("@binding:Logic/canon.ml:562:4:LS:0", {miz|forall M s.
    interpretation (language s) M /\
    ~(Dom M = ({} :A->bool)) /\
    (forall p. p IN s ==> qfree p) /\
    M satisfies s
    ==> (exists N.
             interpretation (language s) N /\
             ~(Dom N = ({} :num->bool)) /\
             N satisfies s)
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let s be form->bool;
  now [sufficient]
    let C be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
    assume interpretation (language s) C [hyp];
    assume ~(Dom C = {}) [hyp2];
    assume C satisfies s [hyp3];
    thus exists N.
        (interpretation :(num#num->bool)#(num#num->bool)->(num->bool)#(num->(num)list->num)#(num->(num)list->bool)->bool)
        (language s)
        N /\
        ~(Dom N = {}) /\
        N satisfies s
    proof
      take LOWMOD C;
      (forall v p. valuation C v /\ p IN s ==> holds C v p)
      ==> (forall v p.
               valuation (LOWMOD C) v /\ p IN s
               ==> holds C (term_of_num o v) p) [sufficient5]
      proof
        assume forall v p. valuation C v /\ p IN s ==> holds C v p [hyp4];
        let v be num->num;
        let p be form;
        assume valuation (LOWMOD C) v /\ p IN s [hyp5];
        valuation (LOWMOD C) v [part] by MESON_TAC, hyp5;
        p IN s [part2] by MESON_TAC, hyp5;
        (forall x. v x IN {num_of_term t | t IN Dom C})
        ==> (forall x. (term_of_num o v) x IN Dom C) [sufficient9] by (REWRITE_TAC [IN_ELIM_THM; o_THM] THEN MESON_TAC [TERM_OF_NUM]), hyp, hyp2, hyp4, part2;
        (forall x. v x IN Dom (LOWMOD C))
        ==> (forall x. (term_of_num o v) x IN Dom C) [sufficient8] by REWRITE_TAC [LOWMOD; Dom_DEF], sufficient9;
        (forall x. v x IN Dom (LOWMOD C))
        ==> valuation C (term_of_num o v) /\ p IN s [sufficient7] by ASM_REWRITE_TAC [valuation], hyp, hyp2, hyp4, part2, sufficient8;
        valuation C (term_of_num o v) /\ p IN s [sufficient6] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [valuation])), hyp, hyp2, hyp4, part, part2, sufficient7;
      qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp4, part, part2, sufficient6;
      (forall v p. valuation C v /\ p IN s ==> holds C v p)
      ==> (forall v p.
               valuation (LOWMOD C) v /\ p IN s ==> holds (LOWMOD C) v p) [sufficient4] by SIMP_TAC [LOWMOD_HOLDS], hyp, hyp2, sufficient5;
      (forall v p. valuation C v /\ p IN s ==> holds C v p)
      ==> LOWMOD C satisfies s [sufficient3] by REWRITE_TAC [satisfies], sufficient4;
      LOWMOD C satisfies s [sufficient2] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [satisfies])), hyp, hyp2, hyp3, sufficient3;
    qed by ASM_REWRITE_TAC [LOWMOD_DOM_EMPTY; LOWMOD_INTERPRETATION], hyp, hyp2, hyp3, sufficient2;
  end;
qed by DISCH_THEN ((o) STRIP_ASSUME_TAC (MATCH_MP CANON)), sufficient;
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
qfree p /\
(!C (v :num->term).
     ~(Dom C = {}) /\ valuation C (v :num->term)
     ==> holds C (v :num->term) (ITLIST ?? xs p))
==> (?is.
         (!i x. MEM i is ==> terms (FST (language {p})) (i x)) /\
         (!d.
              pholds d (ITLIST (||) (MAP (\i. formsubst i p) is) False))) [1]
proof
  (!C (v :num->term).
       ~(Dom C = {}) /\ valuation C (v :num->term)
       ==> holds C (v :num->term) (ITLIST ?? xs p))
  ==> qfree p
  ==> (?is.
           (!i x. MEM i is ==> terms (FST (language {p})) (i x)) /\
           (!d.
                pholds d
                (ITLIST (||) (MAP (\i. formsubst i p) is) False))) [2]
  proof
    assume !C v.
               ~((Dom :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 C =
                 {}) /\
               valuation C v
               ==> holds C v (ITLIST ?? xs p) [3];
    assume qfree p [4];
    !d.
    ?p'.
    p' IN
    {formsubst i q | q IN {p} /\ (!x. i x IN terms (FST (language {p})))} /\
    pholds d p' [5]
    proof
      let d be form->bool;
      (!v p'.
           valuation (canon_of_prop (language {p}) d) v /\ p' = Not p
           ==> holds (canon_of_prop (language {p}) d) v p')
      ==> F [6]
      proof
        assume !v p'.
                   valuation (canon_of_prop (language {p}) d) v /\
                   p' = Not p
                   ==> holds (canon_of_prop (language {p}) d) v p' [7];
        ?x. terms (FST (language {p})) x [8]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [terms_RULES]),4,7;
        ?x. x IN Dom (canon_of_prop (language {p}) d) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Dom_DEF; canon_of_prop; IN]),4,7,8;
        ~(Dom (canon_of_prop (language {p}) d) = {}) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY]),4,7,9;
        ?v. valuation (canon_of_prop (language {p}) d) v [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC VALUATION_EXISTS),4,7,10;
        !v.
            valuation (canon_of_prop (language {p}) d) v
            ==> (?v.
                     (~(Dom (canon_of_prop (language {p}) d) = {}) /\
                      valuation (canon_of_prop (language {p}) d) v) /\
                     ~(?as.
                           LENGTH as = LENGTH xs /\
                           ALL (Dom (canon_of_prop (language {p}) d))
                           as /\
                           holds (canon_of_prop (language {p}) d)
                           (ITLIST valmod
                            (REVERSE (MAP2 (\x a. x,a) xs as))
                           v)
                           p)) [12]
        proof
          let v be num->term;
          assume valuation (canon_of_prop (language {p}) d) v [13];
          !as.
              ALL (Dom (canon_of_prop (language {p}) d)) as
              ==> LENGTH as = LENGTH xs
              ==> holds (canon_of_prop (language {p}) d)
                  (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v)
                  (Not p) [14]
          proof
            let as be (term)list;
            assume ALL (Dom (canon_of_prop (language {p}) d)) as [15];
            assume LENGTH as = LENGTH xs [16];
            !x.
                Dom (canon_of_prop (language {p}) d)
                (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v x) [17]
            proof
              let x be num;
              !v.
                  (!x. Dom (canon_of_prop (language {p}) d) (v x))
                  ==> Dom (canon_of_prop (language {p}) d) (v x) [18]
                by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,7;
              !v.
                  valuation (canon_of_prop (language {p}) d) v
                  ==> Dom (canon_of_prop (language {p}) d) (v x) [19]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [valuation; IN]),4,7,18;
              LENGTH ([] :(term)list) = LENGTH ([] :(num)list)
              ==> ALL (Dom (canon_of_prop (language {p}) d))
                  ([] :(term)list)
              ==> (!v.
                       valuation (canon_of_prop (language {p}) d) v
                       ==> Dom (canon_of_prop (language {p}) d)
                           (ITLIST valmod
                            (REVERSE
                            (MAP2 (\x a. x,a) ([] :(num)list)
                            ([] :(term)list)))
                            v
                           x)) [20]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH; NOT_SUC; MAP2; REVERSE; ITLIST; ALL]),4,7,19;
              !h t.
                  (LENGTH t = LENGTH ([] :(num)list)
                   ==> ALL (Dom (canon_of_prop (language {p}) d)) t
                   ==> (!v.
                            valuation (canon_of_prop (language {p}) d)
                            v
                            ==> Dom (canon_of_prop (language {p}) d)
                                (ITLIST valmod
                                 (REVERSE
                                 (MAP2 (\x a. x,a) ([] :(num)list) t))
                                 v
                                x)))
                  ==> LENGTH (CONS h t) = LENGTH ([] :(num)list)
                  ==> ALL (Dom (canon_of_prop (language {p}) d))
                      (CONS h t)
                  ==> (!v.
                           valuation (canon_of_prop (language {p}) d) v
                           ==> Dom (canon_of_prop (language {p}) d)
                               (ITLIST valmod
                                (REVERSE
                                (MAP2 (\x a. x,a) ([] :(num)list)
                                (CONS h t)))
                                v
                               x)) [21]
              proof
                let h be term;
                let t be (term)list;
                assume LENGTH t = LENGTH ([] :(num)list)
                       ==> ALL (Dom (canon_of_prop (language {p}) d)) t
                       ==> (!v.
                                valuation
                                (canon_of_prop (language {p}) d)
                                v
                                ==> Dom
                                    (canon_of_prop (language {p}) d)
                                    (ITLIST valmod
                                     (REVERSE
                                     (MAP2 (\x a. x,a) ([] :(num)list)
                                     t))
                                     v
                                    x)) [22];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH; NOT_SUC; MAP2; REVERSE; ITLIST; ALL]),4,7,22;
              !as.
                  LENGTH as = LENGTH ([] :(num)list)
                  ==> ALL (Dom (canon_of_prop (language {p}) d)) as
                  ==> (!v.
                           valuation (canon_of_prop (language {p}) d) v
                           ==> Dom (canon_of_prop (language {p}) d)
                               (ITLIST valmod
                                (REVERSE
                                (MAP2 (\x a. x,a) ([] :(num)list) as))
                                v
                               x)) [23]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,7,20,21;
              !h t.
                  (!as.
                       LENGTH as = LENGTH t
                       ==> ALL (Dom (canon_of_prop (language {p}) d))
                           as
                       ==> (!v.
                                valuation
                                (canon_of_prop (language {p}) d)
                                v
                                ==> Dom
                                    (canon_of_prop (language {p}) d)
                                    (ITLIST valmod
                                     (REVERSE (MAP2 (\x a. x,a) t as))
                                     v
                                    x)))
                  ==> (!as.
                           LENGTH as = LENGTH (CONS h t)
                           ==> ALL
                               (Dom (canon_of_prop (language {p}) d))
                               as
                           ==> (!v.
                                    valuation
                                    (canon_of_prop (language {p}) d)
                                    v
                                    ==> Dom
                                        (canon_of_prop (language {p})
                                        d)
                                        (ITLIST valmod
                                         (REVERSE
                                         (MAP2 (\x a. x,a) (CONS h t)
                                         as))
                                         v
                                        x))) [24]
              proof
                let h be num;
                let t be (num)list;
                assume !as.
                           LENGTH as = LENGTH t
                           ==> ALL
                               (Dom (canon_of_prop (language {p}) d))
                               as
                           ==> (!v.
                                    valuation
                                    (canon_of_prop (language {p}) d)
                                    v
                                    ==> Dom
                                        (canon_of_prop (language {p})
                                        d)
                                        (ITLIST valmod
                                         (REVERSE
                                         (MAP2 (\x a. x,a) t as))
                                         v
                                        x)) [25];
                LENGTH ([] :(term)list) = LENGTH (CONS h t)
                ==> ALL (Dom (canon_of_prop (language {p}) d))
                    ([] :(term)list)
                ==> (!v.
                         valuation (canon_of_prop (language {p}) d) v
                         ==> Dom (canon_of_prop (language {p}) d)
                             (ITLIST valmod
                              (REVERSE
                              (MAP2 (\x a. x,a) (CONS h t)
                              ([] :(term)list)))
                              v
                             x)) [26]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH; NOT_SUC; MAP2; REVERSE; ITLIST; ALL]),4,7,25;
                !h' t'.
                    (LENGTH t' = LENGTH (CONS h t)
                     ==> ALL (Dom (canon_of_prop (language {p}) d)) t'
                     ==> (!v.
                              valuation
                              (canon_of_prop (language {p}) d)
                              v
                              ==> Dom (canon_of_prop (language {p}) d)
                                  (ITLIST valmod
                                   (REVERSE
                                   (MAP2 (\x a. x,a) (CONS h t) t'))
                                   v
                                  x)))
                    ==> LENGTH (CONS h' t') = LENGTH (CONS h t)
                    ==> ALL (Dom (canon_of_prop (language {p}) d))
                        (CONS h' t')
                    ==> (!v.
                             valuation (canon_of_prop (language {p}) d)
                             v
                             ==> Dom (canon_of_prop (language {p}) d)
                                 (ITLIST valmod
                                  (REVERSE
                                  (MAP2 (\x a. x,a) (CONS h t)
                                  (CONS h' t')))
                                  v
                                 x)) [27]
                proof
                  let h' be term;
                  let t' be (term)list;
                  assume LENGTH t' = LENGTH (CONS h t)
                         ==> ALL (Dom (canon_of_prop (language {p}) d))
                             t'
                         ==> (!v.
                                  valuation
                                  (canon_of_prop (language {p}) d)
                                  v
                                  ==> Dom
                                      (canon_of_prop (language {p}) d)
                                      (ITLIST valmod
                                       (REVERSE
                                       (MAP2 (\x a. x,a) (CONS h t) t'))
                                       v
                                      x)) [28];
                  (ALL (Dom (canon_of_prop (language {p}) d)) t'
                   ==> (!v.
                            valuation (canon_of_prop (language {p}) d)
                            v
                            ==> Dom (canon_of_prop (language {p}) d)
                                (ITLIST valmod
                                 (REVERSE (MAP2 (\x a. x,a) t t'))
                                 v
                                x)))
                  ==> Dom (canon_of_prop (language {p}) d) h' /\
                      ALL (Dom (canon_of_prop (language {p}) d)) t'
                  ==> (!v.
                           valuation (canon_of_prop (language {p}) d) v
                           ==> Dom (canon_of_prop (language {p}) d)
                               (ITLIST valmod
                                (REVERSE (MAP2 (\x a. x,a) t t'))
                                (valmod (h,h') v)
                               x)) [29]
                  proof
                    assume ALL (Dom (canon_of_prop (language {p}) d))
                           t'
                           ==> (!v.
                                    valuation
                                    (canon_of_prop (language {p}) d)
                                    v
                                    ==> Dom
                                        (canon_of_prop (language {p})
                                        d)
                                        (ITLIST valmod
                                         (REVERSE
                                         (MAP2 (\x a. x,a) t t'))
                                         v
                                        x)) [30];
                    Dom (canon_of_prop (language {p}) d) h'
                    ==> ALL (Dom (canon_of_prop (language {p}) d)) t'
                    ==> (!v.
                             valuation (canon_of_prop (language {p}) d)
                             v
                             ==> Dom (canon_of_prop (language {p}) d)
                                 (ITLIST valmod
                                  (REVERSE (MAP2 (\x a. x,a) t t'))
                                  (valmod (h,h') v)
                                 x)) [31]
                    proof
                      assume Dom (canon_of_prop (language {p}) d) h' [32];
                      (!v.
                           valuation (canon_of_prop (language {p}) d) v
                           ==> Dom (canon_of_prop (language {p}) d)
                               (ITLIST valmod
                                (REVERSE (MAP2 (\x a. x,a) t t'))
                                v
                               x))
                      ==> (!v.
                               valuation
                               (canon_of_prop (language {p}) d)
                               v
                               ==> Dom (canon_of_prop (language {p}) d)
                                   (ITLIST valmod
                                    (REVERSE (MAP2 (\x a. x,a) t t'))
                                    (valmod (h,h') v)
                                   x)) [33]
                      proof
                        assume !v.
                                   valuation
                                   (canon_of_prop (language {p}) d)
                                   v
                                   ==> Dom
                                       (canon_of_prop (language {p}) d)
                                       (ITLIST valmod
                                        (REVERSE
                                        (MAP2 (\x a. x,a) t t'))
                                        v
                                       x) [34];
                        !v.
                            valuation (canon_of_prop (language {p}) d)
                            v
                            ==> Dom (canon_of_prop (language {p}) d)
                                (ITLIST valmod
                                 (REVERSE (MAP2 (\x a. x,a) t t'))
                                 (valmod (h,h') v)
                                x) [35]
                        proof
                          let v be num->term;
                          assume valuation
                                 (canon_of_prop (language {p}) d)
                                 v [36];
                          (!x.
                               v x IN
                               Dom (canon_of_prop (language {p}) d))
                          ==> (!v.
                                   (!x.
                                        v x IN
                                        Dom
                                        (canon_of_prop (language {p})
                                        d))
                                   ==> Dom
                                       (canon_of_prop (language {p}) d)
                                       (ITLIST valmod
                                        (REVERSE
                                        (MAP2 (\x a. x,a) t t'))
                                        v
                                       x))
                          ==> Dom (canon_of_prop (language {p}) d) h'
                          ==> (ALL
                               (Dom (canon_of_prop (language {p}) d))
                               t'
                               ==> (!v.
                                        (!x.
                                             v x IN
                                             Dom
                                             (canon_of_prop
                                              (language {p})
                                             d))
                                        ==> Dom
                                            (canon_of_prop
                                             (language {p})
                                            d)
                                            (ITLIST valmod
                                             (REVERSE
                                             (MAP2 (\x a. x,a) t t'))
                                             v
                                            x)))
                          ==> (LENGTH t' = LENGTH (CONS h t)
                               ==> ALL
                                   (Dom
                                   (canon_of_prop (language {p}) d))
                                   t'
                               ==> (!v.
                                        (!x.
                                             v x IN
                                             Dom
                                             (canon_of_prop
                                              (language {p})
                                             d))
                                        ==> Dom
                                            (canon_of_prop
                                             (language {p})
                                            d)
                                            (ITLIST valmod
                                             (REVERSE
                                             (MAP2 (\x a. x,a)
                                              (CONS h t)
                                             t'))
                                             v
                                            x)))
                          ==> (!as.
                                   LENGTH as = LENGTH t
                                   ==> ALL
                                       (Dom
                                       (canon_of_prop (language {p}) d))
                                       as
                                   ==> (!v.
                                            (!x.
                                                 v x IN
                                                 Dom
                                                 (canon_of_prop
                                                  (language {p})
                                                 d))
                                            ==> Dom
                                                (canon_of_prop
                                                 (language {p})
                                                d)
                                                (ITLIST valmod
                                                 (REVERSE
                                                 (MAP2 (\x a. x,a) t
                                                 as))
                                                 v
                                                x)))
                          ==> (!v p'.
                                   (!x.
                                        v x IN
                                        Dom
                                        (canon_of_prop (language {p})
                                        d)) /\
                                   p' = Not p
                                   ==> holds
                                       (canon_of_prop (language {p}) d)
                                       v
                                       p')
                          ==> (!x.
                                   (if x = h then h' else v x) IN
                                   Dom (canon_of_prop (language {p}) d)) [37]
                          proof
                            assume !x.
                                       v x IN
                                       Dom
                                       (canon_of_prop (language {p}) d) [38];
                            assume !v.
                                       (!x.
                                            v x IN
                                            Dom
                                            (canon_of_prop
                                             (language {p})
                                            d))
                                       ==> Dom
                                           (canon_of_prop
                                            (language {p})
                                           d)
                                           (ITLIST valmod
                                            (REVERSE
                                            (MAP2 (\x a. x,a) t t'))
                                            v
                                           x) [39];
                            assume Dom (canon_of_prop (language {p}) d)
                                   h' [40];
                            assume ALL
                                   (Dom
                                   (canon_of_prop (language {p}) d))
                                   t'
                                   ==> (!v.
                                            (!x.
                                                 v x IN
                                                 Dom
                                                 (canon_of_prop
                                                  (language {p})
                                                 d))
                                            ==> Dom
                                                (canon_of_prop
                                                 (language {p})
                                                d)
                                                (ITLIST valmod
                                                 (REVERSE
                                                 (MAP2 (\x a. x,a) t
                                                 t'))
                                                 v
                                                x)) [41];
                            assume LENGTH t' = LENGTH (CONS h t)
                                   ==> ALL
                                       (Dom
                                       (canon_of_prop (language {p}) d))
                                       t'
                                   ==> (!v.
                                            (!x.
                                                 v x IN
                                                 Dom
                                                 (canon_of_prop
                                                  (language {p})
                                                 d))
                                            ==> Dom
                                                (canon_of_prop
                                                 (language {p})
                                                d)
                                                (ITLIST valmod
                                                 (REVERSE
                                                 (MAP2 (\x a. x,a)
                                                  (CONS h t)
                                                 t'))
                                                 v
                                                x)) [42];
                            assume !as.
                                       LENGTH as = LENGTH t
                                       ==> ALL
                                           (Dom
                                           (canon_of_prop
                                            (language {p})
                                           d))
                                           as
                                       ==> (!v.
                                                (!x.
                                                     v x IN
                                                     Dom
                                                     (canon_of_prop
                                                      (language {p})
                                                     d))
                                                ==> Dom
                                                    (canon_of_prop
                                                     (language {p})
                                                    d)
                                                    (ITLIST valmod
                                                     (REVERSE
                                                     (MAP2 (\x a. x,a)
                                                      t
                                                     as))
                                                     v
                                                    x)) [43];
                            assume !v p'.
                                       (!x.
                                            v x IN
                                            Dom
                                            (canon_of_prop
                                             (language {p})
                                            d)) /\
                                       p' = Not p
                                       ==> holds
                                           (canon_of_prop
                                            (language {p})
                                           d)
                                           v
                                           p' [44];
                            !x'.
                                (if x' = h then h' else v x') IN
                                Dom (canon_of_prop (language {p}) d) [45]
                            proof
                              let x' be num;
                              x' = h
                              ==> h' IN
                                  Dom (canon_of_prop (language {p}) d) [46]
                              proof
                                assume x' = h [47];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN]),4,44,43,42,41,40,39,38,47;
                              ~(x' = h)
                              ==> v x' IN
                                  Dom (canon_of_prop (language {p}) d) [48]
                              proof
                                assume ~(x' = h) [49];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,44,43,42,41,40,39,38,49;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,44,43,42,41,40,39,38,46,48;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,44,43,42,41,40,39,38,45;
                          !x.
                              (if x = h then h' else v x) IN
                              Dom (canon_of_prop (language {p}) d) [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation])),4,7,25,28,30,32,34,36,37;
                          valuation (canon_of_prop (language {p}) d)
                          (valmod (h,h') v) [51]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; valmod]),4,7,25,28,30,32,34,36,50;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,7,25,28,30,32,34,36,51;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,7,25,28,30,32,34,35;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),4,7,25,28,30,32,33;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,7,25,28,30,31;
                  LENGTH t' = LENGTH t
                  ==> Dom (canon_of_prop (language {p}) d) h' /\
                      ALL (Dom (canon_of_prop (language {p}) d)) t'
                  ==> (!v.
                           valuation (canon_of_prop (language {p}) d) v
                           ==> Dom (canon_of_prop (language {p}) d)
                               (ITLIST valmod
                                (REVERSE (MAP2 (\x a. x,a) t t'))
                                (valmod (h,h') v)
                               x)) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),4,7,25,28,29;
                  SUC (LENGTH t') = SUC (LENGTH t)
                  ==> Dom (canon_of_prop (language {p}) d) h' /\
                      ALL (Dom (canon_of_prop (language {p}) d)) t'
                  ==> (!v.
                           valuation (canon_of_prop (language {p}) d) v
                           ==> Dom (canon_of_prop (language {p}) d)
                               (ITLIST valmod
                                (APPEND
                                 (REVERSE (MAP2 (\x a. x,a) t t'))
                                [h,h'])
                                v
                               x)) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUC_INJ; ITLIST_EXTRA]),4,7,25,28,52;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH; NOT_SUC; MAP2; REVERSE; ITLIST; ALL]),4,7,25,28,53;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),4,7,25,26,27;
              !xs as.
                  LENGTH as = LENGTH xs
                  ==> ALL (Dom (canon_of_prop (language {p}) d)) as
                  ==> (!v.
                           valuation (canon_of_prop (language {p}) d) v
                           ==> Dom (canon_of_prop (language {p}) d)
                               (ITLIST valmod
                                (REVERSE (MAP2 (\x a. x,a) xs as))
                                v
                               x)) [54]
                by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,7,23,24;
              !as.
                  LENGTH as = LENGTH xs
                  ==> ALL (Dom (canon_of_prop (language {p}) d)) as
                  ==> (!v.
                           valuation (canon_of_prop (language {p}) d) v
                           ==> Dom (canon_of_prop (language {p}) d)
                               (ITLIST valmod
                                (REVERSE (MAP2 (\x a. x,a) xs as))
                                v
                               x)) [55]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "xs:num list"), (parse_term "xs:num list"))),4,7,54;
              LENGTH as = LENGTH xs
              ==> ALL (Dom (canon_of_prop (language {p}) d)) as
              ==> (!v.
                       valuation (canon_of_prop (language {p}) d) v
                       ==> Dom (canon_of_prop (language {p}) d)
                           (ITLIST valmod
                            (REVERSE (MAP2 (\x a. x,a) xs as))
                            v
                           x)) [56]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "as:term list"), (parse_term "as:term list"))),4,7,55;
              ALL (Dom (canon_of_prop (language {p}) d)) as
              ==> (!v.
                       valuation (canon_of_prop (language {p}) d) v
                       ==> Dom (canon_of_prop (language {p}) d)
                           (ITLIST valmod
                            (REVERSE (MAP2 (\x a. x,a) xs as))
                            v
                           x)) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "LENGTH (as:term list) = LENGTH (xs:num list)")),4,7,16,56;
              !v.
                  valuation (canon_of_prop (language {p}) d) v
                  ==> Dom (canon_of_prop (language {p}) d)
                      (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as))
                       v
                      x) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL (Dom (canon_of_prop (language {p}) d)) as")),4,7,16,15,57;
              valuation (canon_of_prop (language {p}) d) v
              ==> Dom (canon_of_prop (language {p}) d)
                  (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v
                  x) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->term"), (parse_term "v:num->term"))),4,7,16,15,58;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "valuation (canon_of_prop (language {p}) d) (v:num->term)")),4,7,13,16,15,59;
            valuation (canon_of_prop (language {p}) d)
            (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v) /\
            Not p = Not p [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; IN]),4,7,13,16,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,7,13,16,15,60;
          !as.
              LENGTH as = LENGTH xs /\
              ALL (Dom (canon_of_prop (language {p}) d)) as
              ==> holds (canon_of_prop (language {p}) d)
                  (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v)
                  (Not p) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,7,13,14;
          !as.
              LENGTH as = LENGTH xs /\
              ALL (Dom (canon_of_prop (language {p}) d)) as
              ==> ~holds (canon_of_prop (language {p}) d)
                   (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v)
                   p [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM HOLDS]),4,7,13,61;
          !as.
              ~(LENGTH as = LENGTH xs /\
                ALL (Dom (canon_of_prop (language {p}) d)) as /\
                holds (canon_of_prop (language {p}) d)
                (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v)
                p) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b /\\ c) <=> a /\\ b ==> ~c")]),4,7,13,62;
          ~(?as.
                LENGTH as = LENGTH xs /\
                ALL (Dom (canon_of_prop (language {p}) d)) as /\
                holds (canon_of_prop (language {p}) d)
                (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v)
                p) [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),4,7,13,63;
          ~(Dom (canon_of_prop (language {p}) d) = {}) /\
          ~(?as.
                LENGTH as = LENGTH xs /\
                ALL (Dom (canon_of_prop (language {p}) d)) as /\
                holds (canon_of_prop (language {p}) d)
                (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v)
                p) [65]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,7,13,10,64;
          (~(Dom (canon_of_prop (language {p}) d) = {}) /\
           valuation (canon_of_prop (language {p}) d) v) /\
          ~(?as.
                LENGTH as = LENGTH xs /\
                ALL (Dom (canon_of_prop (language {p}) d)) as /\
                holds (canon_of_prop (language {p}) d)
                (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v)
                p) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,13,65;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "v:num->term")),4,7,13,66;
        ?v.
            (~(Dom (canon_of_prop (language {p}) d) = {}) /\
             valuation (canon_of_prop (language {p}) d) v) /\
            ~(?as.
                  LENGTH as = LENGTH xs /\
                  ALL (Dom (canon_of_prop (language {p}) d)) as /\
                  holds (canon_of_prop (language {p}) d)
                  (ITLIST valmod (REVERSE (MAP2 (\x a. x,a) xs as)) v)
                  p) [67] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "?v:num->term. valuation (canon_of_prop (language {p}) d) v")
  CHOOSE_TAC),4,7,11,12;
        (!v.
             ~(Dom (canon_of_prop (language {p}) d) = {}) /\
             valuation (canon_of_prop (language {p}) d) v
             ==> holds (canon_of_prop (language {p}) d) v
                 (ITLIST ?? xs p))
        ==> F [68]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_EXISTS; NOT_FORALL_THM; NOT_IMP]),4,7,67;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "canon_of_prop (language {p}) d")))),4,3,7,68;
      ~(!v p'.
            valuation (canon_of_prop (language {p}) d) v /\ p' = Not p
            ==> holds (canon_of_prop (language {p}) d) v p') [69]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
      ~(canon_of_prop (language {p}) d satisfies {Not p}) [70]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),4,3,69;
      ~(canon_of_prop (language {p}) d satisfies {Not p})
      ==> (?p'.
               p' IN
               {formsubst i q | q IN {p} /\
                                (!x. i x IN terms (FST (language {p})))} /\
               pholds d p') [71]
      proof
        assume ~(canon_of_prop (language {p}) d satisfies {Not p}) [72];
        !q. q = Not p ==> qfree q [73]
        proof
          let q be form;
          assume q = Not p [74];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [QFREE]),4,3,72,74;
        !q. q IN {Not p} ==> qfree q [75]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),4,3,72,73;
        (!q. q IN {Not p} ==> qfree q)
        ==> (?p'.
                 p' IN
                 {formsubst i q | q IN {p} /\
                                  (!x.
                                       i x IN
                                       terms (FST (language {p})))} /\
                 pholds d p') [76]
        proof
          assume !q. q IN {Not p} ==> qfree q [77];
          ~(!p'.
                (?v.
                     (!x. v x IN terms (FST (language {p}))) /\
                     p' = Not (formsubst v p))
                ==> pholds d p')
          ==> (?p'.
                   (?i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        p' = formsubst i p) /\
                   pholds d p') [78]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [el 3 (CONJUNCTS PHOLDS)]),4,3,72,77;
          ~(!p'.
                (?v.
                     (!x. v x IN terms (FST (language {p}))) /\
                     p' = formsubst v p --> False)
                ==> pholds d p')
          ==> (?p'.
                   (?i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        p' = formsubst i p) /\
                   pholds d p') [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM Not_DEF]),4,3,72,77,78;
          ~(!p'.
                (?v.
                     (!x. v x IN terms (FST (language {p}))) /\
                     p' = formsubst v (Not p))
                ==> pholds d p')
          ==> (?p'.
                   (?i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        p' = formsubst i p) /\
                   pholds d p') [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Not_DEF; formsubst]),4,3,72,77,79;
          ~(!p'.
                (?v.
                     (!x. v x IN terms (FST (language {p}))) /\
                     (?p''. p'' = Not p /\ p' = formsubst v p''))
                ==> pholds d p')
          ==> (?p'.
                   (?i q.
                        q = p /\
                        (!x. i x IN terms (FST (language {p}))) /\
                        p' = formsubst i q) /\
                   pholds d p') [81]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),4,3,72,77,80;
          ~(!p'.
                (?v p''.
                     ((!x. v x IN terms (FST (language {p}))) /\
                      p'' = Not p) /\
                     p' = formsubst v p'')
                ==> pholds d p')
          ==> (?p'.
                   (?i q.
                        (q = p /\
                         (!x. i x IN terms (FST (language {p})))) /\
                        p' = formsubst i q) /\
                   pholds d p') [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; GSYM CONJ_ASSOC]),4,3,72,77,81;
          ~(d psatisfies
            {formsubst v' p' | (!x. v' x IN terms (FST (language {p}))) /\
                               p' IN {Not p}})
          ==> (?p'.
                   p' IN
                   {formsubst i q | q IN {p} /\
                                    (!x.
                                         i x IN
                                         terms (FST (language {p})))} /\
                   pholds d p') [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [psatisfies; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),4,3,72,77,82;
          ~((!p'. p' IN {Not p} ==> qfree p') /\
            d psatisfies
            {formsubst v' p' | (!x. v' x IN terms (FST (language {p}))) /\
                               p' IN {Not p}})
          ==> (?p'.
                   p' IN
                   {formsubst i q | q IN {p} /\
                                    (!x.
                                         i x IN
                                         terms (FST (language {p})))} /\
                   pholds d p') [84]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,72,77,83;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP (GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM] PSATISFIES_INSTANCES)))),4,3,72,77,84;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!q. q IN {(Not p)} ==> qfree q") ASSUME_TAC),4,3,72,75,76;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "~((canon_of_prop (language {p}) d) satisfies {(Not p)})")
  ASSUME_TAC),4,3,70,71;
    !ps.
    (!d. pholds d (ITLIST (||) ps False))
    ==> ALL
    (\p'.
       ?i.
           (!x. i x IN terms (FST (language {p}))) /\
           p' = formsubst i p)
    ps
    ==> (?is.
       (!i x. MEM i is ==> terms (FST (language {p})) (i x)) /\
       (!d. pholds d (ITLIST (||) (MAP (\i. formsubst i p) is) False))) [85]
    proof
      let ps be (form)list;
      assume !d. pholds d (ITLIST (||) ps False) [86];
      assume ALL
             (\p'.
                  ?i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      p' = formsubst i p)
             ps [87];
      !i x.
          MEM i
          (MAP
           (\q.
                @i.
                    (!x. i x IN terms (FST (language {p}))) /\
                    q = formsubst i p)
          ps)
          ==> terms (FST (language {p})) (i x) [88]
      proof
        let i be num->term;
        let x be num;
        ALL
        (\p'.
             ?i.
                 (!x. i x IN terms (FST (language {p}))) /\
                 p' = formsubst i p)
        []
        ==> MEM i
            (MAP
             (\q.
                  @i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      q = formsubst i p)
            [])
        ==> terms (FST (language {p})) (i x) [89]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ALL; MAP; MEM]),4,3,86;
        !h t.
            (ALL
             (\p'.
                  ?i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      p' = formsubst i p)
             t
             ==> MEM i
                 (MAP
                  (\q.
                       @i.
                           (!x. i x IN terms (FST (language {p}))) /\
                           q = formsubst i p)
                 t)
             ==> terms (FST (language {p})) (i x))
            ==> ALL
                (\p'.
                     ?i.
                         (!x. i x IN terms (FST (language {p}))) /\
                         p' = formsubst i p)
                (CONS h t)
            ==> MEM i
                (MAP
                 (\q.
                      @i.
                          (!x. i x IN terms (FST (language {p}))) /\
                          q = formsubst i p)
                (CONS h t))
            ==> terms (FST (language {p})) (i x) [90]
        proof
          let h be form;
          let t be (form)list;
          assume ALL
                 (\p'.
                      ?i.
                          (!x. i x IN terms (FST (language {p}))) /\
                          p' = formsubst i p)
                 t
                 ==> MEM i
                     (MAP
                      (\q.
                           @i.
                               (!x. i x IN terms (FST (language {p}))) /\
                               q = formsubst i p)
                     t)
                 ==> terms (FST (language {p})) (i x) [91];
          (?i.
               (!x. i x IN terms (FST (language {p}))) /\
               h = formsubst i p) /\
          ALL
          (\p'.
               ?i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   p' = formsubst i p)
          t
          ==> i =
              (@i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   h = formsubst i p) \/
              MEM i
              (MAP
               (\q.
                    @i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        q = formsubst i p)
              t)
          ==> terms (FST (language {p})) (i x) [92]
          proof
            assume (?i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        h = formsubst i p) /\
                   ALL
                   (\p'.
                        ?i.
                            (!x. i x IN terms (FST (language {p}))) /\
                            p' = formsubst i p)
                   t [93];
            (!x.
                 (@i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      h = formsubst i p)
                 x IN
                 terms (FST (language {p}))) /\
            h =
            formsubst
            (@i.
                 (!x. i x IN terms (FST (language {p}))) /\
                 h = formsubst i p)
            p
            ==> i =
                (@i.
                     (!x. i x IN terms (FST (language {p}))) /\
                     h = formsubst i p)
            ==> terms (FST (language {p})) (i x) [94]
            proof
              assume (!x.
                          (@i.
                               (!x. i x IN terms (FST (language {p}))) /\
                               h = formsubst i p)
                          x IN
                          terms (FST (language {p}))) /\
                     h =
                     formsubst
                     (@i.
                          (!x. i x IN terms (FST (language {p}))) /\
                          h = formsubst i p)
                     p [95];
              (!x.
                   terms (FST (language {p}))
                   ((@i.
                         (!x. terms (FST (language {p})) (i x)) /\
                         h = formsubst i p)
                   x)) /\
              h =
              formsubst
              (@i.
                   (!x. terms (FST (language {p})) (i x)) /\
                   h = formsubst i p)
              p
              ==> (?i.
                       (!x. terms (FST (language {p})) (i x)) /\
                       h = formsubst i p) /\
                  ALL
                  (\p'.
                       ?i.
                           (!x. terms (FST (language {p})) (i x)) /\
                           p' = formsubst i p)
                  t
              ==> (ALL
                   (\p'.
                        ?i.
                            (!x. terms (FST (language {p})) (i x)) /\
                            p' = formsubst i p)
                   t
                   ==> MEM i
                       (MAP
                        (\q.
                             @i.
                                 (!x. terms (FST (language {p})) (i x)) /\
                                 q = formsubst i p)
                       t)
                   ==> terms (FST (language {p})) (i x))
              ==> terms (FST (language {p}))
                  ((@i.
                        (!x. terms (FST (language {p})) (i x)) /\
                        h = formsubst i p)
                  x) [96]
              proof
                assume (!x.
                            terms (FST (language {p}))
                            ((@i.
                                  (!x.
                                       terms (FST (language {p})) (i x)) /\
                                  h = formsubst i p)
                            x)) /\
                       h =
                       formsubst
                       (@i.
                            (!x. terms (FST (language {p})) (i x)) /\
                            h = formsubst i p)
                       p [97];
                assume (?i.
                            (!x. terms (FST (language {p})) (i x)) /\
                            h = formsubst i p) /\
                       ALL
                       (\p'.
                            ?i.
                                (!x. terms (FST (language {p})) (i x)) /\
                                p' = formsubst i p)
                       t [98];
                assume ALL
                       (\p'.
                            ?i.
                                (!x. terms (FST (language {p})) (i x)) /\
                                p' = formsubst i p)
                       t
                       ==> MEM i
                           (MAP
                            (\q.
                                 @i.
                                     (!x.
                                          terms (FST (language {p}))
                                          (i x)) /\
                                     q = formsubst i p)
                           t)
                       ==> terms (FST (language {p})) (i x) [99];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM ((o) ((o) MATCH_ACCEPT_TAC CONJUNCT1) SPEC_ALL)),4,3,86,99,98,97;
              terms (FST (language {p}))
              ((@i.
                    (!x. terms (FST (language {p})) (i x)) /\
                    h = formsubst i p)
              x) [100]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),4,3,86,91,93,95,96;
              terms (FST (language {p}))
              ((@i.
                    (!x. i x IN terms (FST (language {p}))) /\
                    h = formsubst i p)
              x) [101]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),4,3,86,91,93,95,100;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,86,91,93,95,101;
            i =
            (@i.
                 (!x. i x IN terms (FST (language {p}))) /\
                 h = formsubst i p)
            ==> terms (FST (language {p})) (i x) [102]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) ASSUME_TAC SELECT_RULE) CONJUNCT1)),4,3,86,91,93,94;
            ALL
            (\p'.
                 ?i.
                     (!x. i x IN terms (FST (language {p}))) /\
                     p' = formsubst i p)
            t [103]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,86,91,93;
            MEM i
            (MAP
             (\q.
                  @i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      q = formsubst i p)
            t)
            ==> terms (FST (language {p})) (i x) [104]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,86,91,93,103;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),4,3,86,91,93,102,104;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL; MAP; MEM]),4,3,86,91,92;
        !ps.
            ALL
            (\p'.
                 ?i.
                     (!x. i x IN terms (FST (language {p}))) /\
                     p' = formsubst i p)
            ps
            ==> MEM i
                (MAP
                 (\q.
                      @i.
                          (!x. i x IN terms (FST (language {p}))) /\
                          q = formsubst i p)
                ps)
            ==> terms (FST (language {p})) (i x) [105]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),4,3,86,89,90;
        ALL
        (\p'.
             ?i.
                 (!x. i x IN terms (FST (language {p}))) /\
                 p' = formsubst i p)
        ps
        ==> MEM i
            (MAP
             (\q.
                  @i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      q = formsubst i p)
            ps)
        ==> terms (FST (language {p})) (i x) [106]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "ps:form list"), (parse_term "ps:form list"))),4,3,86,105;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) UNDISCH_TAC (check ((o) ((=) (parse_term "ps:form list")) rand)))
     concl)),4,3,87,86,106;
      !d.
          pholds d
          (ITLIST (||)
           (MAP
            (\x.
                 formsubst
                 (@i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      x = formsubst i p)
                 p)
           ps)
          False) [107]
      proof
        let d be form->bool;
        (ALL
        (\p'.
             ?i.
                 (!x. i x IN terms (FST (language {p}))) /\
                 p' = formsubst i p)
        []
        ==> ALL
            (\x.
                 x =
                 (\x.
                      formsubst
                      (@i.
                           (!x. i x IN terms (FST (language {p}))) /\
                           x = formsubst i p)
                      p)
                 x)
            []) [108]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ALL; MAP; MEM])),4,3,86;
        !h t.
            (ALL
             (\p'.
                  ?i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      p' = formsubst i p)
             t
             ==> ALL
                 (\x.
                      x =
                      (\x.
                           formsubst
                           (@i.
                                (!x. i x IN terms (FST (language {p}))) /\
                                x = formsubst i p)
                           p)
                      x)
                 t)
            ==> ALL
                (\p'.
                     ?i.
                         (!x. i x IN terms (FST (language {p}))) /\
                         p' = formsubst i p)
                (CONS h t)
            ==> ALL
                (\x.
                     x =
                     (\x.
                          formsubst
                          (@i.
                               (!x. i x IN terms (FST (language {p}))) /\
                               x = formsubst i p)
                          p)
                     x)
                (CONS h t) [109]
        proof
          let h be form;
          let t be (form)list;
          assume ALL
                 (\p'.
                      ?i.
                          (!x. i x IN terms (FST (language {p}))) /\
                          p' = formsubst i p)
                 t
                 ==> ALL
                     (\x.
                          x =
                          (\x.
                               formsubst
                               (@i.
                                    (!x.
                                         i x IN
                                         terms (FST (language {p}))) /\
                                    x = formsubst i p)
                               p)
                          x)
                     t [110];
          ALL
          (\p'.
               ?i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   p' = formsubst i p)
          t
          ==> (!x.
                   (@i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        h = formsubst i p)
                   x IN
                   terms (FST (language {p}))) /\
              h =
              formsubst
              (@i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   h = formsubst i p)
              p
          ==> h =
              formsubst
              (@i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   h = formsubst i p)
              p /\
              ALL
              (\x.
                   x =
                   formsubst
                   (@i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        x = formsubst i p)
                   p)
              t [111]
          proof
            assume ALL
                   (\p'.
                        ?i.
                            (!x. i x IN terms (FST (language {p}))) /\
                            p' = formsubst i p)
                   t [112];
            assume (!x.
                        (@i.
                             (!x. i x IN terms (FST (language {p}))) /\
                             h = formsubst i p)
                        x IN
                        terms (FST (language {p}))) /\
                   h =
                   formsubst
                   (@i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        h = formsubst i p)
                   p [113];
            h =
            formsubst
            (@i.
                 (!x. i x IN terms (FST (language {p}))) /\
                 h = formsubst i p)
            p [114]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM ((o) MATCH_ACCEPT_TAC CONJUNCT2))),4,3,86,110,113,112;
            !r.
                MEM r t /\
                (\p'.
                     ?i.
                         (!x. i x IN terms (FST (language {p}))) /\
                         p' = formsubst i p)
                r
                ==> (\x.
                         x =
                         formsubst
                         (@i.
                              (!x. i x IN terms (FST (language {p}))) /\
                              x = formsubst i p)
                         p)
                    r [115]
            proof
              let r be form;
              (!x.
                   (@i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        r = formsubst i p)
                   x IN
                   terms (FST (language {p}))) /\
              r =
              formsubst
              (@i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   r = formsubst i p)
              p
              ==> r =
                  formsubst
                  (@i.
                       (!x. i x IN terms (FST (language {p}))) /\
                       r = formsubst i p)
                  p [116]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (DISCH_THEN ((o) ACCEPT_TAC CONJUNCT2))),4,3,86,110,113,112;
              MEM r t /\
              (?i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   r = formsubst i p)
              ==> r =
                  formsubst
                  (@i.
                       (!x. i x IN terms (FST (language {p}))) /\
                       r = formsubst i p)
                  p [117]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC SELECT_RULE) CONJUNCT2))),4,3,86,110,113,112,116;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,3,86,110,113,112,117;
            !x.
                MEM x t /\
                (\p'.
                     ?i.
                         (!x. i x IN terms (FST (language {p}))) /\
                         p' = formsubst i p)
                x
                ==> (\x.
                         x =
                         formsubst
                         (@i.
                              (!x. i x IN terms (FST (language {p}))) /\
                              x = formsubst i p)
                         p)
                    x [118]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:form"))),4,3,86,110,113,112,115;
            ?P.
                (!x.
                     MEM x t /\ P x
                     ==> (\x.
                              x =
                              formsubst
                              (@i.
                                   (!x.
                                        i x IN
                                        terms (FST (language {p}))) /\
                                   x = formsubst i p)
                              p)
                         x) /\
                ALL P t [119] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     thenl_ (then_ (EXISTS_TAC (lhand (concl th))) CONJ_TAC)
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]))),4,3,86,110,113,112,118;
            ALL
            (\x.
                 x =
                 formsubst
                 (@i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      x = formsubst i p)
                 p)
            t [120]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP)),4,3,86,110,113,112,119;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),4,3,86,110,113,112,114,120;
          (?i.
               (!x. i x IN terms (FST (language {p}))) /\
               h = formsubst i p) /\
          ALL
          (\p'.
               ?i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   p' = formsubst i p)
          t
          ==> h =
              formsubst
              (@i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   h = formsubst i p)
              p /\
              ALL
              (\x.
                   x =
                   formsubst
                   (@i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        x = formsubst i p)
                   p)
              t [121]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) ASSUME_TAC SELECT_RULE) ASSUME_TAC))),4,3,86,110,111;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ALL; MAP; MEM])),4,3,86,110,121;
        !ps.
            ALL
            (\p'.
                 ?i.
                     (!x. i x IN terms (FST (language {p}))) /\
                     p' = formsubst i p)
            ps
            ==> ALL
                (\x.
                     x =
                     (\x.
                          formsubst
                          (@i.
                               (!x. i x IN terms (FST (language {p}))) /\
                               x = formsubst i p)
                          p)
                     x)
                ps [122]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC)),4,3,86,108,109;
        ALL
        (\p'.
             ?i.
                 (!x. i x IN terms (FST (language {p}))) /\
                 p' = formsubst i p)
        ps
        ==> ALL
            (\x.
                 x =
                 (\x.
                      formsubst
                      (@i.
                           (!x. i x IN terms (FST (language {p}))) /\
                           x = formsubst i p)
                      p)
                 x)
            ps [123]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "ps:form list"), (parse_term "ps:form list")))),4,3,86,122;
        ALL
        (\x.
             x =
             (\x.
                  formsubst
                  (@i.
                       (!x. i x IN terms (FST (language {p}))) /\
                       x = formsubst i p)
                  p)
             x)
        ps [124] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) UNDISCH_TAC (check ((o) ((=) (parse_term "ps:form list")) rand)))
     concl))),4,3,87,86,123;
        ps =
        MAP
        (\x.
             formsubst
             (@i.
                  (!x. i x IN terms (FST (language {p}))) /\
                  x = formsubst i p)
             p)
        ps [125]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (GSYM MAP_EQ_DEGEN)),4,3,87,86,124;
        ITLIST (||) ps =
        ITLIST (||)
        (MAP
         (\x.
              formsubst
              (@i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   x = formsubst i p)
              p)
        ps) [126]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,87,86,125;
        ITLIST (||) ps False =
        ITLIST (||)
        (MAP
         (\x.
              formsubst
              (@i.
                   (!x. i x IN terms (FST (language {p}))) /\
                   x = formsubst i p)
              p)
        ps)
        False [127]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),4,3,87,86,126;
        pholds d (ITLIST (||) ps False) =
        pholds d
        (ITLIST (||)
         (MAP
          (\x.
               formsubst
               (@i.
                    (!x. i x IN terms (FST (language {p}))) /\
                    x = formsubst i p)
               p)
         ps)
        False) [128]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,87,86,127;
        pholds d (ITLIST (||) ps False)
        ==> pholds d
            (ITLIST (||)
             (MAP
              (\x.
                   formsubst
                   (@i.
                        (!x. i x IN terms (FST (language {p}))) /\
                        x = formsubst i p)
                   p)
             ps)
            False) [129]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,87,86,128;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "d:form->bool")))),4,3,87,86,129;
      (!i x.
           MEM i
           (MAP
            (\q.
                 @i.
                     (!x. i x IN terms (FST (language {p}))) /\
                     q = formsubst i p)
           ps)
           ==> terms (FST (language {p})) (i x)) /\
      (!d.
           pholds d
           (ITLIST (||)
            (MAP
             (\x.
                  formsubst
                  (@i.
                       (!x. i x IN terms (FST (language {p}))) /\
                       x = formsubst i p)
                  p)
            ps)
           False)) [130]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,87,86,88,107;
      (!i x.
           MEM i
           (MAP
            (\q.
                 @i.
                     (!x. i x IN terms (FST (language {p}))) /\
                     q = formsubst i p)
           ps)
           ==> terms (FST (language {p})) (i x)) /\
      (!d.
           pholds d
           (ITLIST (||)
            (MAP (\i. formsubst i p)
            (MAP
             (\q.
                  @i.
                      (!x. i x IN terms (FST (language {p}))) /\
                      q = formsubst i p)
            ps))
           False)) [131]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o; o_DEF]),4,3,87,86,130;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "MAP (\\q. @i. (!x. i x IN terms (FST (language {p}))) /\\\n                             (q = formsubst i p)) ps")),4,3,87,86,131;
    (?ps.
    ALL
    (\p'. ?i. (!x. i x IN terms (FST (language {p}))) /\ p' = formsubst i p)
    ps /\
    (!d. pholds d (ITLIST (||) ps False)))
    ==> (?is.
    (!i x. MEM i is ==> terms (FST (language {p})) (i x)) /\
    (!d. pholds d (ITLIST (||) (MAP (\i. formsubst i p) is) False))) [132]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "ps:form list") STRIP_ASSUME_TAC)),4,3,85;
    (?ps.
    ALL
    (\p'.
    ?i q.
        q = p /\
        (!x. i x IN terms (FST (language {p}))) /\
        p' = formsubst i q)
    ps /\
    (!d. pholds d (ITLIST (||) ps False)))
    ==> (?is.
    (!i x. MEM i is ==> terms (FST (language {p})) (i x)) /\
    (!d. pholds d (ITLIST (||) (MAP (\i. formsubst i p) is) False))) [133]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),4,3,132;
    (?ps.
    ALL
    (\p'.
    p' IN
    {formsubst i q | q IN {p} /\
                     (!x. i x IN terms (FST (language {p})))})
    ps /\
    (!d. pholds d (ITLIST (||) ps False)))
    ==> (?is.
    (!i x. MEM i is ==> terms (FST (language {p})) (i x)) /\
    (!d. pholds d (ITLIST (||) (MAP (\i. formsubst i p) is) False))) [134]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM; GSYM CONJ_ASSOC]),4,3,133;
    ((!d.
    ?p'.
    p' IN
    {formsubst i q | q IN {p} /\
                     (!x. i x IN terms (FST (language {p})))} /\
    pholds d p')
    ==> (?ps.
    ALL
    (\p'.
         p' IN
         {formsubst i q | q IN {p} /\
                          (!x. i x IN terms (FST (language {p})))})
    ps /\
    (!d. pholds d (ITLIST (||) ps False))))
    ==> (?is.
    (!i x. MEM i is ==> terms (FST (language {p})) (i x)) /\
    (!d. pholds d (ITLIST (||) (MAP (\i. formsubst i p) is) False))) [135] by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),4,3,5,134;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPEC
     (parse_term
        "{formsubst i q | q IN {p} /\\\n                                (!x. i x IN terms(FST(language {p})))}")
     COMPACT_DISJ)),4,3,135;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;
